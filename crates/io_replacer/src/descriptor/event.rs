//! Recover a variable-length inotify record. Keep the polling, refill,
//! growth and cursor updates, including EINTR and short-buffer handling.
use rustc_hir::{self as hir, Expr, ExprKind as E, HirId};
use rustc_middle::ty::{Ty, TyCtxt, TyKind};
use utils::{
    bytemuck::BytemuckRequirement,
    expr,
    hir::{
        allocator_failure, block_result, called_function, foreign_c_symbol, is_null_pointer,
        local_id, parent_expr, reallocator_failure, unwrap_drop_temps,
    },
    ty,
};

use super::{Calls, TransformVisitor};

fn strip<'a>(mut e: &'a Expr<'a>) -> &'a Expr<'a> {
    while let E::Cast(inner, _) = e.kind {
        e = inner;
    }
    e
}

fn null_init(tcx: TyCtxt<'_>, local: HirId) -> Option<HirId> {
    let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(local) else { return None };
    let init = stmt.init?;
    is_null_pointer(tcx, strip(init)).then_some(init.hir_id)
}

fn destination(tcx: TyCtxt<'_>, e: &Expr<'_>) -> Option<HirId> {
    let E::Assign(lhs, rhs, _) = parent_expr(tcx, e.hir_id)?.kind else { return None };
    (rhs.hir_id == e.hir_id).then(|| local_id(lhs))?
}

fn raw_buffer(tcx: TyCtxt<'_>, view: &Expr<'_>) -> Option<HirId> {
    let E::If(test, empty, Some(data)) = view.kind else { return None };
    let E::MethodCall(m, ptr, [], _) = unwrap_drop_temps(test).kind else { return None };
    let ([], empty) = block_result(empty)? else { return None };
    let E::AddrOf(_, _, empty) = empty.kind else { return None };
    let E::Array([]) = empty.kind else { return None };
    let ([], slice) = block_result(data)? else { return None };
    let E::Call(_, [source, length]) = slice.kind else { return None };
    let id = called_function(slice)?;
    let local = local_id(ptr)?;
    (m.ident.as_str() == "is_null"
        && local_id(source)? == local
        && utils::hir::eval_to_int(length, tcx)? > 0
        && tcx.crate_name(id.krate).as_str() == "core"
        && tcx.item_name(id).as_str() == "from_raw_parts_mut")
        .then_some(local)
}

// The fourth u32-sized word gives the length of the trailing name, including
// its terminating NUL and padding. The translated zero-length array itself
// contains no name bytes.
fn layout<'tcx>(tcx: TyCtxt<'tcx>, record: Ty<'tcx>) -> Option<(String, String, String)> {
    let TyKind::Adt(adt, args) = record.kind() else { return None };
    if !adt.is_struct()
        || !adt.repr().c()
        || !adt.did().is_local()
        || !args.is_empty()
        || tcx.def_kind(tcx.parent(adt.did())) != hir::def::DefKind::Mod
    {
        return None;
    }
    let [watch, mask, cookie, len, name] = adt.non_enum_variant().fields.raw.as_slice() else {
        return None;
    };
    let TyKind::Array(byte, zero) = name.ty(tcx, args).kind() else { return None };
    if watch.ty(tcx, args) != tcx.types.i32
        || [mask, cookie, len]
            .iter()
            .any(|f| f.ty(tcx, args) != tcx.types.u32)
        || *byte != tcx.types.i8
        || zero.try_to_target_usize(tcx) != Some(0)
    {
        return None;
    }
    Some((
        format!("crate::{}", tcx.def_path_str(adt.did())),
        len.name.to_string(),
        name.name.to_string(),
    ))
}

impl<'tcx> TransformVisitor<'tcx> {
    // Keep the helper itself so retries and size/errno conventions are unchanged.
    // Require that the slice only supplies the destination of read(fd, buf, n).
    fn reads_into_slice(&self, call: &Expr<'_>) -> Option<()> {
        let tcx = self.tcx;
        let wrapper = called_function(call)?.as_local()?;
        let [fd, buf, count] = tcx.hir_maybe_body_owned_by(wrapper)?.params else { return None };
        let [site] = self.uses.locals.get(&buf.pat.hir_id)?.as_slice() else { return None };
        let ptr = parent_expr(tcx, *site)?;
        let E::MethodCall(m, _, [], _) = ptr.kind else { return None };
        let mut read = parent_expr(tcx, ptr.hir_id)?;
        while matches!(read.kind, E::Cast(..)) {
            read = parent_expr(tcx, read.hir_id)?
        }
        let E::Call(_, [source, data, n]) = read.kind else { return None };
        (foreign_c_symbol(tcx, called_function(read)?)?.as_str() == "read"
            && local_id(source)? == fd.pat.hir_id
            && local_id(n)? == count.pat.hir_id
            && strip(data).hir_id == ptr.hir_id
            && m.ident.as_str() == "as_mut_ptr")
            .then_some(())
    }

    // Reading event records is independent of whether every user of the
    // descriptor can migrate to Rust I/O. A native descriptor must still
    // identify the same watch when the buffer is filled.
    fn watch_descriptor(&self, source: &Expr<'_>) -> bool {
        let Some(fd) = local_id(source) else { return false };
        self.uses.locals.get(&fd).is_some_and(|uses| {
            if !self.numbers.contains(&source.hir_id)
                && uses
                    .iter()
                    .any(|&id| match parent_expr(self.tcx, id).map(|e| e.kind) {
                        Some(E::Assign(lhs, ..) | E::AssignOp(_, lhs, _)) => lhs.hir_id == id,
                        Some(E::AddrOf(..)) => true,
                        _ => false,
                    })
            {
                return false;
            }
            uses.iter().any(|&id| {
                let Some(call) = parent_expr(self.tcx, id) else { return false };
                matches!(call.kind, E::Call(_, [first, ..]) if first.hir_id == id)
                    && self.watch_symbol(call).is_some()
            })
        })
    }

    pub(super) fn collect_events(&mut self, calls: &Calls<'_>) {
        for &id in calls.args.keys() {
            let call = self.tcx.hir_expect_expr(id);
            let E::Call(_, [fd, view, cap]) = call.kind else { continue };
            if let Some(buffer) = raw_buffer(self.tcx, view)
                && let Some(cap) = local_id(cap)
                && let Some(count) = destination(self.tcx, call)
                && self.watch_descriptor(fd)
                && self.reads_into_slice(call).is_some()
            {
                self.event_buffer(buffer, view, cap, count);
            }
        }
    }

    // Every access must read an ordinary header field or take the byte
    // pointer of its flexible array. Do not split an escaping record.
    fn event_names(&self, event: HirId, borrow: HirId, tail: &str) -> Option<Vec<HirId>> {
        let tcx = self.tcx;
        let mut names = Vec::new();
        for &id in self.uses.locals.get(&event)? {
            let read = parent_expr(tcx, id)?;
            if matches!(read.kind, E::Assign(_, rhs, _) if rhs.hir_id == borrow) {
                continue;
            }
            let E::MethodCall(m, _, [], _) = read.kind else { return None };
            let unwrapped = parent_expr(tcx, read.hir_id)?;
            let E::MethodCall(method, _, [], _) = unwrapped.kind else { return None };
            let deref = parent_expr(tcx, unwrapped.hir_id)?;
            let E::Unary(hir::UnOp::Deref, _) = deref.kind else { return None };
            let field = parent_expr(tcx, deref.hir_id)?;
            let E::Field(_, f) = field.kind else { return None };
            if m.ident.as_str() != "as_deref" || method.ident.as_str() != "unwrap" {
                return None;
            }
            if f.as_str() == tail {
                let E::MethodCall(m, _, [], _) = parent_expr(tcx, field.hir_id)?.kind else {
                    return None;
                };
                if m.ident.as_str() != "as_ptr" {
                    return None;
                }
                names.push(field.hir_id);
            }
        }
        Some(names)
    }

    fn event_buffer(
        &mut self,
        buf: HirId,
        view: &Expr<'_>,
        cap: HirId,
        count: HirId,
    ) -> Option<()> {
        let tcx = self.tcx;
        let types = tcx.typeck(buf.owner);
        let TyKind::RawPtr(byte, _) = types.node_type(buf).kind() else { return None };
        if *byte != tcx.types.i8
            || !types.node_type(count).is_usize()
            || !types.node_type(cap).is_usize()
        {
            return None;
        }
        let init = null_init(tcx, buf)?;
        // Audit the whole allocation, including cleanup on early exits.
        let mut alloc = None;
        let mut resize = None;
        let mut offset = None;
        let mut forwarded = None;
        let mut releases = vec![];
        for &site in self.uses.locals.get(&buf)? {
            if view.span.contains(tcx.hir_span(site)) {
                continue;
            }
            let parent = parent_expr(tcx, site)?;
            match parent.kind {
                E::Assign(lhs, rhs, _) if lhs.hir_id == site => {
                    let E::Call(_, args) = rhs.kind else { return None };
                    let id = called_function(rhs)?.as_local()?;
                    let (target, fail) = match args {
                        [n] if local_id(n)? == cap => (&mut alloc, allocator_failure(tcx, id)?),
                        [base, n] if local_id(base)? == buf && local_id(n)? == cap => {
                            (&mut resize, reallocator_failure(tcx, id)?)
                        }
                        _ => return None,
                    };
                    if !fail.is_local()
                        || !tcx
                            .visibility(fail)
                            .is_accessible_from(buf.owner.def_id.to_def_id(), tcx)
                        || target
                            .replace((rhs.hir_id, tcx.def_path_str(fail)))
                            .is_some()
                    {
                        return None;
                    }
                }
                E::Call(_, [base, _]) if base.hir_id == site && forwarded.is_none() => {
                    forwarded = Some(parent.hir_id)
                }
                E::MethodCall(m, _, [n], _) if m.ident.as_str() == "offset" && offset.is_none() => {
                    let cast = parent_expr(tcx, parent.hir_id)?;
                    let E::Cast(..) = cast.kind else { return None };
                    offset = Some((cast, local_id(strip(n))?));
                }
                _ => {
                    let release = if matches!(parent.kind, E::Cast(..))
                        && types.expr_ty(parent).is_raw_ptr()
                    {
                        parent_expr(tcx, parent.hir_id)?
                    } else {
                        parent
                    };
                    let E::Call(_, [arg]) = release.kind else { return None };
                    if strip(arg).hir_id != site
                        || foreign_c_symbol(tcx, called_function(release)?)?.as_str() != "free"
                        || !types.expr_ty(release).is_unit()
                    {
                        return None;
                    }
                    releases.push(release.hir_id);
                }
            }
        }
        let (alloc, fail) = alloc?;
        let (resize, fail_resize) = resize?;
        let (cursor, index) = offset?;
        if forwarded? != resize || !types.node_type(index).is_usize() {
            return None;
        }
        // The untyped cursor is a temporary between the byte offset and a
        // typed record borrow. Reuse that slot for an owned header and view.
        let slot = destination(tcx, cursor)?;
        let slot_init = null_init(tcx, slot)?;
        let [_, use_slot] = self.uses.locals.get(&slot)?.as_slice() else { return None };
        let cast = parent_expr(tcx, *use_slot)?;
        let E::Cast(..) = cast.kind else { return None };
        let TyKind::RawPtr(record, _) = types.expr_ty(cast).kind() else { return None };
        let (path, len, tail) = layout(tcx, *record)?;
        let borrow = parent_expr(tcx, cast.hir_id)?;
        let E::MethodCall(m, _, [], _) = borrow.kind else { return None };
        if m.ident.as_str() != "as_mut" {
            return None;
        }
        let event = destination(tcx, borrow)?;
        let names = self.event_names(event, borrow.hir_id, &tail)?;
        if !self.bytemuck_derives.require_type(
            tcx,
            &mut self.bytemuck_classifier,
            *record,
            BytemuckRequirement::AnyBitPattern,
        ) {
            return None;
        }
        self.bytemuck = true;
        let buf_name = tcx.hir_name(buf);
        let n = tcx.hir_name(cap);
        let len_read = tcx.hir_name(count);
        let off = tcx.hir_name(index);
        let slot_name = tcx.hir_name(slot);
        self.file_types.insert(buf, ty!("Box<[i8]>"));
        self.file_types.insert(slot, ty!("(Option<{path}>, &[i8])"));
        self.replacements.insert(init, expr!("Box::default()"));
        for release in releases {
            self.replacements
                .insert(release, expr!("{buf_name} = Box::default()"));
        }
        self.replacements.insert(slot_init, expr!("(None, &[])"));
        for (call, fresh, handler) in [
            (alloc, "Vec::new()".to_owned(), fail),
            (resize, format!("{buf_name}.into_vec()"), fail_resize),
        ] {
            self.replacements.insert(
                call,
                expr!(
                    "{{
                        let mut ___data = {fresh};
                        if ___data.try_reserve_exact({n}.saturating_sub(___data.len())).is_err() {{
                            crate::{handler}();
                            unreachable!();
                        }}
                        ___data.resize({n}, 0i8);
                        ___data.into_boxed_slice()
                    }}"
                ),
            );
        }
        self.replacements
            .insert(view.hir_id, expr!("&mut {buf_name}[..]"));
        // Linux returns whole events. Limit decoding to this read rather
        // than exposing the rest of the allocation to string operations.
        self.replacements.insert(
            cursor.hir_id,
            expr!(
                "{{
                    let (___header, ___tail) = {buf_name}[{off}..{len_read}]
                        .split_at(::std::mem::size_of::<{path}>());
                    let ___event = ::bytemuck::pod_read_unaligned::<{path}>(
                        ::bytemuck::cast_slice(___header));
                    let ___name: &[i8] = if ___event.{len} == 0 {{
                        &[0]
                    }} else {{
                        &___tail[..___event.{len} as usize]
                    }};
                    (Some(___event), ___name)
                }}"
            ),
        );
        self.replacements
            .insert(borrow.hir_id, expr!("{slot_name}.0.as_mut()"));
        for field in names {
            self.replacements.insert(field, expr!("{slot_name}.1"));
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::run_test;

    const RECORDS: &str = r#"
extern "C" {
    fn inotify_init() -> i32;
    fn inotify_rm_watch(fd:i32, id:i32) -> i32;
    fn read(fd:i32, p:*mut i8, n:usize) -> isize;
    fn close(fd:i32) -> i32;
    fn malloc(size:usize) -> *mut i8;
    fn realloc(old:*mut i8,size:usize) -> *mut i8;
    fn strcmp(a:*const i8,b:*const i8) -> i32;
    fn wait_for(fd:i32);
    fn reject() -> !;
}
#[repr(C)]
struct Record { watch:i32, mask:u32, cookie:u32, size:u32, bytes:[i8;0] }
impl Copy for Record {}
impl Clone for Record { fn clone(&self)->Self { *self } }
unsafe fn fail() { reject() }
unsafe fn checked(p:*mut i8) -> *mut i8 {
    if p.is_null() { fail(); }
    p
}
unsafe fn new_buffer(n:usize) -> *mut i8 { checked(malloc(n)) }
unsafe fn grow(p:*mut i8,n:usize)->*mut i8 {
    let r=realloc(p,n);
    if r.is_null() && (p.is_null() || n!=0) { fail(); }
    r
}
unsafe fn load(fd:i32, buf:&mut [i8], n:usize)->usize {
    read(fd,buf.as_mut_ptr(),n) as usize
}
unsafe fn compare(name:&[i8])->i32 {
    let fd=inotify_init();
    let mut bytes:*mut i8=std::ptr::null_mut();
    let mut capacity=64usize;
    let mut used=0usize;
    let mut start=0usize;
    bytes=new_buffer(capacity);
    loop {
        let mut item:Option<&mut Record>=None;
        let mut raw:*mut std::ffi::c_void=std::ptr::null_mut();
        if used <= start {
            wait_for(fd);
            used=load(fd,if bytes.is_null() {&mut []} else {std::slice::from_raw_parts_mut(bytes,2_000_000)},capacity);
            start=0;
            if used==0 {capacity*=2;bytes=grow(bytes,capacity);continue;}
            if used==usize::MAX {return -1;}
        }
        raw=bytes.offset(start as isize) as *mut std::ffi::c_void;
        item=(raw as *mut Record).as_mut();
        start+=std::mem::size_of::<Record>()+(*item.as_deref().unwrap()).size as usize;
        if (*item.as_deref().unwrap()).size>0
            && strcmp((*item.as_deref().unwrap()).bytes.as_ptr(),name.as_ptr())==0 {
            inotify_rm_watch(fd,(*item.as_deref().unwrap()).watch);
            break;
        }
    }
    close(fd)
}
"#;

    #[test]
    fn checked_read_recovers_the_header_and_padded_name() {
        run_test(
            RECORDS,
            &[
                "::bytemuck::pod_read_unaligned",
                "try_reserve_exact",
                "wait_for(fd)",
                "raw.1",
                "&[0]",
                "bytes[start..used]",
                "___event.size as usize",
                "crate::fail()",
            ],
            &[
                "bytes.offset(",
                "from_raw_parts_mut(bytes",
                "bytes = grow(",
                "bytes = new_buffer(",
            ],
        );
    }

    #[test]
    fn event_buffer_cleanup_releases_the_allocation_at_each_exit() {
        let code = RECORDS
            .replace(
                "fn reject()",
                "fn free(p:*mut std::ffi::c_void); fn reject()",
            )
            .replace("return -1;", "free(bytes as *mut _); return -1;")
            .replace("close(fd)", "free(bytes as *mut _); close(fd)");
        let direct = code
            .replace("fn free(p:*mut std::ffi::c_void)", "fn free(p:*mut i8)")
            .replace("free(bytes as *mut _)", "free(bytes)");
        for input in [&code, &direct] {
            let result = run_test(
                input,
                &["::bytemuck::pod_read_unaligned", "raw.1"],
                &["bytes.offset(", "free(bytes"],
            );
            assert_eq!(result.code.matches("bytes = Box::default()").count(), 2);
        }
        run_test(
            &code.replace("fn free(", r#"#[link_name="other"] fn free("#),
            &["bytes.offset("],
            &["::bytemuck::pod_read_unaligned"],
        );
        run_test(
            &code.replace("bytes.offset(", "(bytes as *mut i64).offset("),
            &["(bytes as *mut i64).offset("],
            &["::bytemuck::pod_read_unaligned"],
        );
    }

    #[test]
    fn unchanged_native_watch_descriptor_still_proves_the_record_layout() {
        let code = RECORDS.replace("let fd=inotify_init();", "let mut fd=33i32;");
        run_test(
            &code,
            &[
                "inotify_rm_watch(fd,",
                "::bytemuck::pod_read_unaligned",
                "raw.1",
            ],
            &["bytes.offset(", "::inotify::remove_watch("],
        );
        for input in [
            code.replace("wait_for(fd);", "fd=42; wait_for(fd);"),
            code.replace("wait_for(fd);", "let _other=&mut fd; wait_for(fd);"),
        ] {
            run_test(
                &input,
                &["bytes.offset("],
                &["::bytemuck::pod_read_unaligned"],
            );
        }
    }

    #[test]
    fn escaping_storage_or_non_event_layout_stays_native() {
        for code in [
            RECORDS.replace(
                "bytes=new_buffer(capacity);",
                "bytes=new_buffer(capacity); let _other=bytes;",
            ),
            RECORDS.replace("item=(raw", "let _other=raw; item=(raw"),
            RECORDS.replace("bytes:[i8;0]", "bytes:[i8;8]"),
            RECORDS.replace("mask:u32", "mask:u16"),
            RECORDS.replace("#[repr(C)]", ""),
            RECORDS.replace("inotify_rm_watch(fd,", "inotify_rm_watch(1,"),
            RECORDS.replace(
                "read(fd,buf.as_mut_ptr(),n)",
                "read(fd,buf.as_mut_ptr(),n/2)",
            ),
            RECORDS.replace("fn fail() { reject() }", "fn fail() {}"),
            RECORDS.replace(
                "item=(raw as *mut Record).as_mut();",
                "item=(raw as *mut Record).as_mut(); let _other = item.as_deref();",
            ),
        ] {
            run_test(
                &code,
                &["bytes.offset("],
                &["::bytemuck::pod_read_unaligned"],
            );
        }
    }
}
