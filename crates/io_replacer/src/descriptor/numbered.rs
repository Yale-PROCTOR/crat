//! Some programs retain the OS descriptor number in several places, including
//! records with different negative sentinels for first open and reopen. When
//! an owner crosses a helper boundary, follow those copies without making
//! each integer another owner. Use ordinary File slots whenever possible.

use rustc_hir::{ExprKind as E, intravisit};
use utils::hir::{called_function, foreign_c_symbol};

use super::*;

// Values flow through ordinary copies, fields, indexed pipe ends, direct calls
// and returns. Arithmetic and tests on descriptor numbers do not carry ownership.
struct Flow<'tcx> {
    tcx: TyCtxt<'tcx>,
    edges: FxHashMap<HirId, Vec<HirId>>,
    opaque: Vec<HirId>,
    callees: FxHashSet<LocalDefId>,
}

impl Flow<'_> {
    fn link(&mut self, from: HirId, to: HirId) {
        self.edges.entry(from).or_default().push(to);
    }

    fn reachable(&self, roots: impl Iterator<Item = HirId>) -> FxHashSet<HirId> {
        let mut visited = FxHashSet::default();
        let mut pending: Vec<_> = roots.collect();
        while let Some(id) = pending.pop() {
            if visited.insert(id)
                && let Some(next) = self.edges.get(&id)
            {
                pending.extend(next);
            }
        }
        visited
    }
}

impl<'tcx> intravisit::Visitor<'tcx> for Flow<'tcx> {
    fn visit_local(&mut self, l: &'tcx hir::LetStmt<'tcx>) {
        if let Some(init) = l.init {
            self.link(init.hir_id, l.pat.hir_id);
        }
        intravisit::walk_local(self, l);
    }

    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        let tcx = self.tcx;
        let id = e.hir_id;
        match e.kind {
            E::Assign(dst, src, _) => {
                if let Some(place) = fields::binding(tcx, dst) {
                    self.link(src.hir_id, place);
                }
            }
            E::Call(_, args) => {
                if let Some(func) = called_function(e).and_then(|d| d.as_local())
                    && let Some(body) = tcx.hir_maybe_body_owned_by(func)
                    && !control::fcntl(tcx, e)
                {
                    self.callees.insert(func);
                    for (arg, param) in args.iter().zip(body.params) {
                        self.link(arg.hir_id, param.pat.hir_id);
                    }
                    self.link(body.value.hir_id, id);
                } else if tcx.typeck(id.owner).expr_ty(e) == tcx.types.i32
                    && !called_function(e).is_some_and(|d| {
                        tcx.crate_name(d.krate).as_str() == "core"
                            && tcx.item_name(d).as_str() == "default"
                    })
                {
                    self.opaque.push(id);
                }
            }
            E::Lit(_)
            | E::Path(hir::QPath::Resolved(
                _,
                hir::Path {
                    res: Res::Def(DefKind::Const, _),
                    ..
                },
            )) if utils::hir::eval_to_int(e, tcx).is_some_and(|n| n > 2) => self.opaque.push(id),
            E::Ret(Some(x)) => self.link(
                x.hir_id,
                tcx.hir_body_owned_by(id.owner.def_id).value.hir_id,
            ),
            E::If(_, yes, Some(no)) => {
                self.link(yes.hir_id, id);
                self.link(no.hir_id, id);
            }
            E::Block(block, _) => {
                if let Some(tail) = block.expr {
                    self.link(tail.hir_id, id);
                }
            }
            E::Struct(_, fields, _) => {
                let types = tcx.typeck(id.owner);
                if let TyKind::Adt(adt, _) = types.expr_ty(e).kind()
                    && adt.is_struct()
                {
                    for field in fields {
                        let def = &adt.non_enum_variant().fields[types.field_index(field.hir_id)];
                        if let Some(def) = def.did.as_local() {
                            self.link(field.expr.hir_id, tcx.local_def_id_to_hir_id(def));
                        }
                    }
                }
            }
            E::Index(base, ..) | E::Cast(base, _) | E::DropTemps(base) => {
                self.link(base.hir_id, id)
            }
            E::Path(_) | E::Field(..) => {
                if let Some(place) = fields::binding(tcx, e) {
                    self.link(place, id);
                }
            }
            _ => {}
        }
        intravisit::walk_expr(self, e);
    }
}

// No new file descriptors are created when copying IDs. In particular a
// rotation under a low fd limit must make progress after a single close.
// All users of these process descriptors run on the same thread.
pub(super) fn owners(buffered: bool, polls_registered: bool) -> Item {
    let poll = if polls_registered {
        poll::registry(buffered)
    } else {
        String::new()
    };
    let (writers, missing) = if buffered {
        (
            WRITERS,
            "WRITERS.with_borrow(|m| m.get(&id).map(|w| op(w.get_ref().as_fd())))",
        )
    } else {
        ("", "None")
    };
    utils::item!(
        r#"
    mod __crat_files {{
        use ::std::os::fd::{{AsFd, AsRawFd, BorrowedFd}};
        use ::std::fs::File;
        use ::std::collections::BTreeMap;
        ::std::thread_local! {{
            static FILES: ::std::cell::RefCell<BTreeMap<i32, File>> =
                const {{ ::std::cell::RefCell::new(BTreeMap::new()) }};
        }}

        pub fn store(file: File) -> i32 {{
            let id = file.as_raw_fd();
            FILES.with_borrow_mut(|m| m.insert(id, file));
            id
        }}

        pub fn take(id: i32) -> Option<File> {{
            FILES.with_borrow_mut(|m| m.remove(&id))
        }}

        pub fn with<R>(id: i32, op: impl FnOnce(BorrowedFd<'_>) -> R) -> Option<R> {{
            match id {{
                0 => Some(op(std::io::stdin().as_fd())),
                1 => Some(op(std::io::stdout().as_fd())),
                2 => Some(op(std::io::stderr().as_fd())),
                _ => FILES.with_borrow(|m| match m.get(&id) {{
                    Some(f) => Some(op(f.as_fd())),
                    None => {missing},
                }}),
            }}
        }}

        pub fn close(id: i32) -> i32 {{
            match take(id) {{
                Some(f) => ::nix::unistd::close(f),
                None => ::nix::unistd::close(id),
            }}.map_or(-1, |_| 0)
        }}
        {writers}
        {poll}
    }}"#
    )
}

// A checked close consumes its writer even on failure. Other records may
// still have pending output when an exit handler terminates the program.
// Keep that output accessible until the corresponding owner is dropped.
const WRITERS: &str = r#"
    use ::std::io::{self, BufWriter, Write};
    ::std::thread_local! {
        static WRITERS: ::std::cell::RefCell<BTreeMap<i32, BufWriter<File>>> =
            const { ::std::cell::RefCell::new(BTreeMap::new()) };
    }
    pub struct Writer(i32);
    impl Writer {
        pub fn new(file: File) -> Self {
            let id = file.as_raw_fd();
            WRITERS.with_borrow_mut(|m| m.insert(id, BufWriter::new(file)));
            Self(id)
        }

        pub fn into_file(mut self) -> File {
            let id = std::mem::replace(&mut self.0, -1);
            WRITERS.with_borrow_mut(|m| m.remove(&id)).unwrap().into_parts().0
        }
    }
    impl Write for Writer {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            WRITERS.with_borrow_mut(|m| m.get_mut(&self.0).unwrap().write(buf))
        }
        fn flush(&mut self) -> io::Result<()> {
            WRITERS.with_borrow_mut(|m| m.get_mut(&self.0).unwrap().flush())
        }
    }
    impl Drop for Writer {
        fn drop(&mut self) {
            if self.0 >= 0 {
                WRITERS.with_borrow_mut(|m| m.remove(&self.0));
            }
        }
    }
    pub fn flush_all() {
        WRITERS.with_borrow_mut(|m| {
            for writer in m.values_mut().rev() {
                let _ = writer.flush();
            }
        });
    }
"#;

impl TransformVisitor<'_> {
    pub(super) fn collect_numbers(&mut self, calls: &Calls<'_>) {
        let tcx = self.tcx;
        let mut opens = Vec::new();
        let mut notifications = Vec::new();
        for (&id, &args) in &calls.args {
            if self.replacements.contains_key(&id) {
                continue;
            }
            let call = tcx.hir_expect_expr(id);
            if args.is_empty()
                && called_function(call)
                    .and_then(|id| foreign_c_symbol(tcx, id))
                    .is_some_and(|name| name.as_str() == "inotify_init")
                && tcx.typeck(id.owner).expr_ty(call) == tcx.types.i32
            {
                notifications.push(id);
                continue;
            }
            if let Some(kind) = open::classify(tcx, call) {
                if kind == open::Open::Direct {
                    // Only adopt a directly returned open here. In particular
                    // the nested open inside an already recognized wrapper
                    // must not flow into other calls to its inner helper.
                    let owner = id.owner.def_id;
                    if tcx.def_kind(owner) != DefKind::Fn
                        || tcx.visibility(owner).is_public()
                        || tcx.codegen_fn_attrs(owner).contains_extern_indicator()
                        || !utils::hir::return_parts(tcx.hir_body_owned_by(owner))
                            .is_some_and(|(_, result)| result.hir_id == id)
                        || direct_calls(tcx, owner, None).is_none_or(|v| v.is_empty())
                    {
                        continue;
                    }
                }
                opens.push((id, kind, args));
            }
        }
        if opens.is_empty() && notifications.is_empty() {
            return;
        }
        let mut flow = Flow {
            tcx,
            edges: FxHashMap::default(),
            opaque: Vec::new(),
            callees: FxHashSet::default(),
        };
        for owner in tcx.hir_body_owners() {
            if tcx.def_kind(owner) == DefKind::Fn {
                intravisit::Visitor::visit_body(&mut flow, tcx.hir_body_owned_by(owner));
            }
        }

        for owner in tcx.hir_body_owners() {
            if tcx.def_kind(owner) == DefKind::Fn
                && (!flow.callees.contains(&owner)
                    || tcx.visibility(owner).is_public()
                    || tcx.codegen_fn_attrs(owner).contains_extern_indicator())
            {
                flow.opaque.extend(
                    tcx.hir_body_owned_by(owner)
                        .params
                        .iter()
                        .map(|p| p.pat.hir_id),
                );
            }
        }

        let original_flags = (self.nix_fs, self.bytemuck, self.rustix_features.clone());
        let mut sources = FxHashMap::default();
        for id in notifications {
            self.rustix_features.insert("fs");
            sources.insert(
                id,
                expr!(
                    "::rustix::fs::inotify::init(::rustix::fs::inotify::CreateFlags::empty())
                .map_or_else(|e| {{ ::nix::errno::Errno::set_raw(e.raw_os_error()); -1 }},
                    |fd| crate::__crat_files::store(fd.into()))"
                ),
            );
        }
        for (id, kind, args) in opens {
            let flags = (self.nix_fs, self.bytemuck, self.rustix_features.clone());
            if let Some(file) = self.open_file(kind, args) {
                sources.insert(id, expr!("{file}.map_or(-1, crate::__crat_files::store)"));
            } else {
                (self.nix_fs, self.bytemuck, self.rustix_features) = flags;
            }
        }
        if sources.is_empty() {
            return;
        }
        // A helper can also return the write end of a pipe, or read file
        // data and notification bytes through the very same parameter.
        let mut roots: Vec<_> = sources.keys().copied().collect();
        let ids = flow.reachable(roots.iter().copied());
        for (&id, &args) in &calls.args {
            if self.replacements.contains_key(&id) {
                continue;
            }
            let call = tcx.hir_expect_expr(id);
            let Some(name) = foreign_name(tcx, call) else { continue };
            if matches!(name.as_str(), "pipe" | "pipe2") {
                let E::Call(_, [dst, ..]) = call.kind else { continue };
                let E::MethodCall(method, array, [], _) = dst.kind else { continue };
                if method.ident.as_str() != "as_mut_ptr" {
                    continue;
                }
                let Some(slot) = local_id(array) else { continue };
                if !flow
                    .reachable(std::iter::once(slot))
                    .iter()
                    .any(|x| ids.contains(x))
                {
                    continue;
                }
                let pair = tcx.hir_name(slot);
                let op = match args {
                    [_] => "pipe()".to_string(),
                    [_, flags] => format!(
                        "pipe2(::nix::fcntl::OFlag::from_bits_retain({}))",
                        pprust::expr_to_string(flags)
                    ),
                    _ => continue,
                };
                sources.insert(
                    id,
                    expr!(
                        "match ::nix::unistd::{op} {{
                        Ok((___read, ___write)) => {{
                            {pair}[0] = crate::__crat_files::store(___read.into());
                            {pair}[1] = crate::__crat_files::store(___write.into());
                            0i32
                        }},
                        Err(_) => -1i32
                    }}"
                    ),
                );
                roots.push(slot);
            }
        }

        let ids = flow.reachable(roots.iter().copied());
        // A private read helper may also serve an externally supplied
        // descriptor. Do not reinterpret such a join as a table lookup.
        // A known producer starts a new value even inside a wrapper.
        let roots: FxHashSet<_> = roots.into_iter().collect();
        for destinations in flow.edges.values_mut() {
            destinations.retain(|dst| !roots.contains(dst));
        }
        let unknown = flow.reachable(flow.opaque.iter().copied().filter(|id| !roots.contains(id)));
        for &id in calls.args.keys() {
            let call = tcx.hir_expect_expr(id);
            if let E::Call(_, [fd, ..]) = call.kind
                && ids.contains(&fd.hir_id)
                && unknown.contains(&fd.hir_id)
                && operation(tcx, call).is_some()
            {
                (self.nix_fs, self.bytemuck, self.rustix_features) = original_flags;
                return;
            }
        }
        // A descriptor embedded in a record (such as a poll entry) need
        // not appear as the first argument of any call. Only expose known
        // descriptors to rewrites that inspect the contents of records.
        self.numbers = ids.difference(&unknown).copied().collect();
        self.replacements.extend(sources);
        self.nix = true;
        for &id in &calls.transfers {
            let E::Call(_, [fd, _]) = tcx.hir_expect_expr(id).kind else { continue };
            if self.numbers.contains(&fd.hir_id) {
                self.transfers.insert(id, files::Transfer::Number);
            }
        }
    }

    pub(super) fn numbered_call(
        &mut self,
        call: &hir::Expr<'_>,
        name: &str,
        args: &[P<Expr>],
    ) -> Option<Expr> {
        let E::Call(_, [fd, ..]) = call.kind else { return None };
        let [source, rest @ ..] = args else { return None };
        if !self.numbers.contains(&fd.hir_id) {
            return None;
        }
        let number = pprust::expr_to_string(source);
        if name == "close" {
            return Some(expr!("crate::__crat_files::close({number})"));
        }
        let ty = self.tcx.typeck(call.hir_id.owner).expr_ty(call);
        let op = self.descriptor_operation("&___fd", name, rest, ty, false)?;
        let invalid = match name {
            "isatty" => "0",
            "posix_fadvise" => "::nix::errno::Errno::EBADF as i32",
            _ => "-1",
        };
        Some(borrow(&number, &op, invalid))
    }
}

pub(super) fn borrow(number: &str, op: &Expr, invalid: &str) -> Expr {
    let op = pprust::expr_to_string(op);
    expr!(
        "crate::__crat_files::with({number}, |___fd| {op})
            .unwrap_or_else(|| {{ ::nix::errno::Errno::EBADF.set(); {invalid} }})"
    )
}

#[cfg(test)]
mod tests {
    use super::super::tests::run_test;

    const OPEN: &str = r#"
extern "C" {
    fn open(path: *const i8, flags: i32, ...) -> i32;
    fn close(id: i32) -> i32;
    fn isatty(id: i32) -> i32;
}
unsafe fn create(name: &[i8]) -> i32 { open(name.as_ptr(), 0) }
unsafe fn probe(id: i32) -> i32 { isatty(id) }
"#;

    #[test]
    fn numbered_files_flow_through_record_construction_and_replacement() {
        let code = format!(
            r#"{OPEN}
struct Entry {{ count: usize, id: i32 }}
unsafe fn run(name: &[i8]) -> i32 {{
    let mut slot = Box::new(Entry {{ count: 0, id: create(name) }});
    if slot.id < 0 {{ return -1; }}
    let id = slot.id;
    if probe(id) == 0 {{
        if close(id) != 0 {{ return -1; }}
        slot.id = create(name);
    }}
    close(slot.id)
}}
"#
        );
        let res = run_test(
            &code,
            &[
                "crate::__crat_files::store",
                "crate::__crat_files::with(id",
                "crate::__crat_files::close(slot.id)",
                "crate::__crat_files::close(id)",
                "IsTerminal::is_terminal(&___fd)",
            ],
            &["from_raw_fd"],
        );
        assert!(res.dependencies.nix_fs);
    }

    #[test]
    fn opaque_descriptor_argument_keeps_shared_consumers_native() {
        let code = format!(
            r#"{OPEN}
unsafe fn use_file(name: &[i8]) -> i32 {{
    let id = create(name);
    let result = probe(id);
    close(id);
    result
}}
"#
        );
        for other in [
            "unsafe fn other(fd:i32) { probe(fd); }",
            "unsafe fn other() { probe(9); }",
            "extern \"C\" {fn external()->i32;} unsafe fn other() { probe(external()); }",
        ] {
            run_test(
                &format!("{code}{other}"),
                &["isatty(id)", "close(id)"],
                &["__crat_files"],
            );
        }
    }

    #[test]
    fn notification_owner_does_not_depend_on_opening_another_file() {
        let code = r#"
extern "C" {
    fn inotify_init() -> i32;
    fn close(id: i32) -> i32;
}
unsafe fn finish(id: i32) -> i32 { close(id) }
unsafe fn run() -> i32 {
    let id = inotify_init();
    if id < 0 { return -1; }
    finish(id)
}
"#;
        let result = run_test(
            code,
            &[
                "::rustix::fs::inotify::init",
                "crate::__crat_files::close(id)",
            ],
            &["let id = inotify_init()"],
        );
        assert!(result.dependencies.rustix_features.contains(&"fs"));
        run_test(
            &code.replace(
                "fn inotify_init",
                r#"#[link_name = "custom"] fn inotify_init"#,
            ),
            &["let id = inotify_init()"],
            &["__crat_files"],
        );
        run_test(
            &format!("{code} unsafe fn other(input: i32) -> i32 {{ finish(input) }}"),
            &["let id = inotify_init()", "close(id)"],
            &["__crat_files"],
        );
    }

    #[test]
    fn pipe_and_file_share_a_returned_id() {
        let code = format!(
            r#"{OPEN}
extern "C" {{ fn pipe(p: *mut i32) -> i32; }}
unsafe fn produce(name: &[i8]) -> i32 {{
    if !name.is_empty() {{ return create(name); }}
    let mut ends = [0i32; 3];
    if pipe(ends.as_mut_ptr()) < 0 {{ return -1; }}
    close(ends[0]);
    ends[1]
}}
unsafe fn run(name: &[i8]) -> i32 {{
    let id = produce(name);
    if id < 0 {{ return -1; }}
    let r = probe(id);
    if close(id) != 0 {{ return -1; }}
    r
}}"#
        );
        run_test(
            &code,
            &[
                "::nix::unistd::pipe()",
                "ends[1] = crate::__crat_files::store",
                "crate::__crat_files::close(ends[0])",
                "crate::__crat_files::close(id)",
                "crate::__crat_files::with(id",
            ],
            &["from_raw_fd"],
        );
    }

    #[test]
    fn stream_consumes_the_descriptor_returned_by_a_call() {
        crate::tests::run_test(
            r#"
unsafe fn create(p: &[i8]) -> i32 { open(p.as_ptr(), 1) }
unsafe fn run(p: &[i8]) -> i32 {
    let f = fdopen(create(p), b"w\0".as_ptr() as *const i8);
    if f.is_null() { return -1; }
    fputc(42, f);
    fclose(f)
}"#,
            &["crate::__crat_files::take(create(p))"],
            &["from_raw_fd"],
        );
    }
}
