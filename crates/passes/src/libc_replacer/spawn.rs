//! Recover the argument and environment vectors borrowed by posix_spawn.
use rustc_hir::ExprKind as E;
use utils::hir::{foreign_name, is_null_pointer, local_id};

use super::*;
mod child_env;
mod search;
pub(super) use search::table_size;

pub(super) fn inherited_environment() -> &'static str {
    r#"::std::env::vars_os().map(|(key, value)| {
        let mut bytes = ::std::os::unix::ffi::OsStringExt::into_vec(key);
        bytes.push(b'=');
        bytes.extend(::std::os::unix::ffi::OsStrExt::as_bytes(value.as_os_str()));
        ::std::ffi::CString::new(bytes).unwrap()
    }).collect::<Vec<_>>()"#
}

pub(super) fn is_vector<'tcx>(tcx: TyCtxt<'tcx>, ty: rustc_middle::ty::Ty<'tcx>) -> bool {
    let pointee = match ty.kind() {
        TyKind::RawPtr(inner, _) => inner,
        TyKind::Ref(_, inner, _) => {
            let TyKind::Slice(elem) = inner.kind() else { return false };
            elem
        }
        _ => return false,
    };
    matches!(pointee.kind(), TyKind::RawPtr(b, _) if *b == tcx.types.i8)
}

fn vector_parameter(tcx: TyCtxt<'_>, def: LocalDefId) -> Option<usize> {
    if tcx.def_kind(def) != DefKind::Fn || tcx.is_foreign_item(def) {
        return None;
    }
    let sig = tcx.fn_sig(def).instantiate_identity().skip_binder();
    sig.inputs().iter().position(|&ty| is_vector(tcx, ty))
}

pub(super) fn null_fill(tcx: TyCtxt<'_>, table: HirId) -> Option<HirId> {
    let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(table) else { return None };
    let E::Call(f, [init, _]) = stmt.init?.kind else { return None };
    let TyKind::FnDef(def, _) = tcx.typeck(table.owner).expr_ty(f).kind() else { return None };
    (tcx.crate_name(def.krate).as_str() == "alloc"
        && tcx.item_name(*def).as_str() == "from_elem"
        && is_null_pointer(tcx, init))
    .then_some(init.hir_id)
}

pub(super) fn local_callee(tcx: TyCtxt<'_>, call: &hir::Expr<'_>) -> Option<LocalDefId> {
    let E::Call(f, _) = call.kind else { return None };
    let E::Path(hir::QPath::Resolved(_, p)) = f.kind else { return None };
    let Res::Def(DefKind::Fn, def) = p.res else { return None };
    def.as_local().filter(|&id| !tcx.is_foreign_item(id))
}

fn uncast<'a>(mut e: &'a hir::Expr<'a>) -> &'a hir::Expr<'a> {
    while let E::Cast(arg, _) = e.kind {
        e = arg;
    }
    e
}

pub(super) fn table_id(e: &hir::Expr<'_>) -> Option<LocalDefId> {
    let E::Path(hir::QPath::Resolved(_, p)) = uncast(e).kind else { return None };
    let Res::Def(DefKind::Static { .. }, d) = p.res else { return None };
    d.as_local()
}

fn table_entry<'a>(e: &'a hir::Expr<'a>) -> Option<(LocalDefId, &'a hir::Expr<'a>)> {
    let E::Unary(hir::UnOp::Deref, ptr) = e.kind else { return None };
    let E::MethodCall(m, table, [idx], _) = ptr.kind else { return None };
    matches!(m.ident.as_str(), "offset" | "add").then_some((table_id(table)?, idx))
}

pub(super) fn inherited(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> bool {
    matches!(uncast(e).kind, E::Path(hir::QPath::Resolved(_, p))
        if matches!(p.res, Res::Def(DefKind::Static { .. }, d)
            if tcx.is_foreign_item(d)
                && tcx.codegen_fn_attrs(d).link_name.unwrap_or_else(|| tcx.item_name(d)).as_str() == "environ"))
}

#[derive(Default)]
struct Calls<'tcx>(Vec<&'tcx hir::Expr<'tcx>>);
impl<'tcx> hir::intravisit::Visitor<'tcx> for Calls<'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        if matches!(e.kind, E::Call(..)) {
            self.0.push(e);
        }
        hir::intravisit::walk_expr(self, e)
    }
}

pub(super) fn calls(tcx: TyCtxt<'_>, f: LocalDefId) -> Vec<&hir::Expr<'_>> {
    let mut calls = Calls::default();
    hir::intravisit::Visitor::visit_body(&mut calls, tcx.hir_body_owned_by(f));
    calls.0
}

// Peel the optional-borrow and slice views introduced by the pointer pass.
pub(super) fn base(mut e: &hir::Expr<'_>) -> Option<HirId> {
    loop {
        e = match e.kind {
            E::AddrOf(_, _, a)
            | E::Cast(a, _)
            | E::Unary(_, a)
            | E::Index(a, ..)
            | E::MethodCall(_, a, ..)
            | E::Call(_, [a]) => a,
            _ => return local_id(e),
        }
    }
}

fn param(tcx: TyCtxt<'_>, id: HirId) -> Option<usize> {
    tcx.hir_body_owned_by(id.owner.def_id)
        .params
        .iter()
        .position(|p| p.pat.hir_id == id)
}

// Accept the pointer pass's null-checked view only when it borrows the
// pointer that was tested and neither branch has other effects.
pub(super) fn null_checked_slice(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> Option<(HirId, i32)> {
    let (ptr, source, bound, mutable) = checked_view(tcx, e)?;
    let id = local_id(ptr)?;
    (!mutable && local_id(source) == Some(id)).then_some((id, bound))
}

pub(super) fn checked_view<'a>(
    tcx: TyCtxt<'_>,
    e: &'a hir::Expr<'a>,
) -> Option<(&'a hir::Expr<'a>, &'a hir::Expr<'a>, i32, bool)> {
    let E::If(test, yes, Some(no)) = e.kind else { return None };
    let E::MethodCall(m, ptr, [], _) = utils::hir::unwrap_drop_temps(test).kind else {
        return None;
    };
    let E::Block(empty, _) = yes.kind else { return None };
    let E::Block(view, _) = no.kind else { return None };
    let (source, len, mutable) = slice_view(tcx, view.expr?)?;
    (m.ident.as_str() == "is_null"
        && empty.stmts.is_empty()
        && matches!(empty.expr?.kind, E::AddrOf(_, _, a) if matches!(a.kind, E::Array([])))
        && view.stmts.is_empty())
    .then_some((ptr, source, len, mutable))
}

pub(super) fn slice_view<'a>(
    tcx: TyCtxt<'_>,
    e: &'a hir::Expr<'a>,
) -> Option<(&'a hir::Expr<'a>, i32, bool)> {
    let E::Call(f, [source, len]) = e.kind else { return None };
    let TyKind::FnDef(def, _) = tcx.typeck(f.hir_id.owner).expr_ty(f).kind() else { return None };
    let name = tcx.item_name(*def);
    (tcx.crate_name(def.krate).as_str() == "core"
        && matches!(name.as_str(), "from_raw_parts" | "from_raw_parts_mut"))
    .then_some((
        source,
        errno::eval_to_int(len, tcx)?,
        name.as_str() == "from_raw_parts_mut",
    ))
}

pub(super) fn command_view(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> Option<(LocalDefId, i32)> {
    let (ptr, source, 2_000_000, _) = checked_view(tcx, e)? else { return None };
    let (table, index) = table_entry(ptr)?;
    let (other, position) = table_entry(source)?;
    let n = errno::eval_to_int(index, tcx)?;
    (table == other && errno::eval_to_int(position, tcx)? == n).then_some((table, n))
}

fn core_receiver<'a>(
    tcx: TyCtxt<'_>,
    ptr: &'a hir::Expr<'a>,
    names: &[&str],
) -> Option<&'a hir::Expr<'a>> {
    let E::MethodCall(_, receiver, [], _) = ptr.kind else { return None };
    let method = tcx
        .typeck(ptr.hir_id.owner)
        .type_dependent_def_id(ptr.hir_id)?;
    (tcx.crate_name(method.krate).as_str() == "core"
        && names.contains(&tcx.item_name(method).as_str()))
    .then_some(receiver)
}

// Borrow a whole local array only when neither it nor its contents can be
// changed through another use between initialization and the spawn.
fn borrowed_array<'tcx>(
    tcx: TyCtxt<'tcx>,
    ptr: &hir::Expr<'_>,
) -> Option<(HirId, &'tcx [hir::Expr<'tcx>])> {
    let array = core_receiver(tcx, uncast(ptr), &["as_ptr", "as_mut_ptr"])?;
    let id = local_id(array)?;
    let uses = utils::ir::path_uses(tcx, Res::Local(id));
    let values = utils::hir::local_values(tcx, id, &uses)?;
    let [value] = values.as_slice() else { return None };
    let E::Array(items) = value.source.kind else { return None };
    (value.reads == [array.hir_id]).then_some((id, items))
}

enum Argument {
    Bytes(String),
    View(HirId),
}

fn fixed_arguments(tcx: TyCtxt<'_>, call: &hir::Expr<'_>) -> Option<Vec<Argument>> {
    let E::Call(_, [_, path, _, _, argv, _]) = call.kind else { return None };
    let types = tcx.typeck(call.hir_id.owner);
    if foreign_name(tcx, call)?.as_str() != "posix_spawn" {
        return None;
    }
    let program = if let E::Lit(lit) = uncast(path).kind {
        let LitKind::ByteStr(bytes, _) = &lit.node else { return None };
        std::ffi::CStr::from_bytes_until_nul(bytes).ok()?;
        None
    } else {
        let path = core_receiver(tcx, path, &["as_ptr"])?;
        if !matches!(types.expr_ty(path).peel_refs().kind(),
            TyKind::Slice(elem) | TyKind::Array(elem, _) if *elem == tcx.types.i8)
        {
            return None;
        }
        Some(base(path)?)
    };
    let (table, [args @ .., end]) = borrowed_array(tcx, argv)? else { return None };
    if !matches!(tcx.typeck(table.owner).node_type(table).kind(),
        TyKind::Array(elem, _) if matches!(elem.kind(), TyKind::RawPtr(b, _) if *b == tcx.types.i8))
        || !is_null_pointer(tcx, uncast(end))
    {
        return None;
    }
    let mut strings = Vec::new();
    for arg in args {
        let src = uncast(arg);
        let ptr = core_receiver(tcx, src, &["cast_mut"]).unwrap_or(src);
        // The executable's shared slice already lives through the call.
        // The argument can also borrow a suffix returned by a local helper.
        if let Some(program) = program
            && let Some(slice) = core_receiver(tcx, ptr, &["as_ptr"])
            && matches!(types.node_type(program).kind(), TyKind::Ref(_, ty, Mutability::Not)
                if matches!(ty.kind(), TyKind::Slice(b) if *b == tcx.types.i8))
            && types.expr_ty(slice) == types.node_type(program)
            && (local_id(slice) == Some(program)
                || matches!(slice.kind, E::Call(_, [input])
                    if local_callee(tcx, slice).is_some() && local_id(input) == Some(program)))
        {
            strings.push(Argument::View(slice.hir_id));
            continue;
        }
        if table_id(src).is_some()
            && matches!(types.expr_ty(src).kind(), TyKind::RawPtr(b, _) if *b == tcx.types.i8)
        {
            strings.push(Argument::View(src.hir_id));
            continue;
        }
        let bytes = if let E::Lit(lit) = src.kind {
            let LitKind::ByteStr(bytes, _) = &lit.node else { return None };
            let bytes = std::ffi::CStr::from_bytes_until_nul(bytes).ok()?;
            format!(r#"b"{}""#, bytes.to_bytes_with_nul().escape_ascii())
        } else {
            let (id, [.., end]) = borrowed_array(tcx, arg)? else { return None };
            if !matches!(tcx.typeck(id.owner).node_type(id).kind(),
                TyKind::Array(elem, _) if *elem == tcx.types.i8 || *elem == tcx.types.u8)
                || !(matches!(uncast(end).kind, E::Lit(l) if matches!(l.node, LitKind::Byte(0)))
                    || errno::eval_to_int(end, tcx) == Some(0))
            {
                return None;
            }
            format!("::bytemuck::cast_slice(&{})", tcx.hir_name(id))
        };
        strings.push(Argument::Bytes(bytes));
    }
    Some(strings)
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Role {
    Pid,
    Actions,
    Attributes,
    Defaults,
    Command,
    Shell,
    String,
    Alias(HirId),
    Buffer,
    Cursor,
}

impl Role {
    fn object(self) -> &'static str {
        match self {
            Self::Actions => "::nix::spawn::PosixSpawnFileActions",
            Self::Attributes => "::nix::spawn::PosixSpawnAttr",
            _ => unreachable!(),
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Command {
    Parameter(usize),
    Global(LocalDefId),
}

#[derive(Default)]
pub(super) struct Plan {
    roles: FxHashMap<HirId, Role>,
    pub(super) slot_copies: FxHashMap<HirId, (String, String)>,
    fixed_arguments: FxHashMap<HirId, Vec<Argument>>,
    pub(super) option_arguments: FxHashSet<HirId>,
    slice_arguments: FxHashSet<HirId>,
    helpers: FxHashMap<LocalDefId, Command>,
    sources: FxHashSet<HirId>,
    pub(super) table_args: FxHashMap<HirId, HirId>,
}

impl Plan {
    pub(super) fn borrows(&self, arg: HirId) -> bool {
        self.sources.contains(&arg)
    }

    // A consumer can launch directly as well as reading words for diagnostics.
    // Leave the launch operands intact for the spawn rewrite.
    pub(super) fn command_use(&self, tcx: TyCtxt<'_>, root: HirId, use_id: HirId) -> bool {
        self.roles.get(&root) == Some(&Role::Command)
            && tcx.hir_parent_iter(use_id).any(|(_, node)| {
                let hir::Node::Expr(e) = node else { return false };
                local_callee(tcx, e).is_some_and(|f| self.helpers.contains_key(&f))
                    || foreign_name(tcx, e)
                        .is_some_and(|s| matches!(s.as_str(), "posix_spawn" | "posix_spawnp"))
            })
    }

    pub(super) fn is_shell(&self, dst: &hir::Expr<'_>) -> bool {
        base(dst).is_some_and(|id| self.roles.get(&id) == Some(&Role::Shell))
    }

    pub(super) fn reads_table(&self, f: LocalDefId, table: LocalDefId) -> bool {
        self.helpers.get(&f) == Some(&Command::Global(table))
    }

    fn source(&mut self, tcx: TyCtxt<'_>, argv: &hir::Expr<'_>) {
        self.sources.insert(argv.hir_id);
        if table_id(argv).is_some() {
            self.table_args.insert(uncast(argv).hir_id, argv.hir_id);
        } else if let Some((ptr, source, 2_000_000, _)) = checked_view(tcx, argv)
            && table_id(ptr).is_some()
            && table_id(ptr) == table_id(source)
        {
            self.table_args.insert(uncast(ptr).hir_id, argv.hir_id);
            self.table_args.insert(uncast(source).hir_id, argv.hir_id);
        }
    }

    // A search helper can read a shared command directly instead of receiving
    // argv. Pass the same slice through each private reader, so neither the
    // path nor a fallback vector needs to keep a borrow of a mutable static.
    fn shared_command(&mut self, tcx: TyCtxt<'_>, f: LocalDefId, table: LocalDefId) -> Option<()> {
        let command = Command::Global(table);
        if let Some(previous) = self.helpers.insert(f, command) {
            return (previous == command).then_some(());
        }
        let target = Res::Def(tcx.def_kind(table), table.to_def_id());
        for id in utils::ir::path_uses(tcx, target) {
            if let Some(offset) = parent_expr(tcx, id)
                && let Some(word) = parent_expr(tcx, offset.hir_id)
                && table_entry(word).is_some()
                && let Some(test) = parent_expr(tcx, word.hir_id)
                && matches!(test.kind, E::MethodCall(m, _, [], _) if m.ident.as_str() == "is_null")
                && let Some(previous) = self.helpers.insert(id.owner.def_id, command)
                && previous != command
            {
                return None;
            }
        }
        Some(())
    }

    // Trace the PID output, actions and attributes back to their owners. Only
    // functions forwarding the object and command together need new parameter types.
    pub(super) fn collect(
        visitor: &TransformVisitor<'_>,
        krate: &Crate,
        exports: &[String],
    ) -> Option<Self> {
        let tcx = visitor.tcx;
        if !tcx.hir_crate_items(()).foreign_items().any(|f| {
            matches!(
                tcx.item_name(f.owner_id.to_def_id()).as_str(),
                "posix_spawn" | "posix_spawnp"
            )
        }) {
            return None;
        }
        let mut plan = Plan::default();
        let mut spawns = vec![];
        let mut pending = vec![];
        let mut defaults = vec![];
        let mut copies = vec![];
        let mut initialized = FxHashSet::default();
        for call in tcx
            .hir_body_owners()
            .filter(|&f| tcx.def_kind(f) == DefKind::Fn)
            .flat_map(|f| calls(tcx, f))
        {
            let Some(name) = foreign_name(tcx, call) else { continue };
            let E::Call(_, args) = call.kind else { continue };
            match (name.as_str(), args) {
                ("posix_spawn" | "posix_spawnp", _) => spawns.push(call),
                ("memcpy", [dst, source, _]) => copies.push((call, dst, source)),
                ("posix_spawnattr_setsigdefault", [attr, set]) => {
                    defaults.push((base(attr)?, base(set)?))
                }
                ("posix_spawn_file_actions_init" | "posix_spawnattr_init", [obj]) => {
                    initialized.insert(base(obj)?);
                }
                (
                    "posix_spawnattr_setflags"
                    | "posix_spawnattr_destroy"
                    | "posix_spawn_file_actions_destroy"
                    | "posix_spawn_file_actions_adddup2"
                    | "posix_spawn_file_actions_addclose",
                    _,
                ) => {}
                (other, _) if other.starts_with("posix_spawn") => return None,
                _ => {}
            }
        }
        if spawns.is_empty() {
            return None;
        }
        for call in &spawns {
            let E::Call(_, [pid, path, actions, attr, argv, env]) = call.kind else { return None };
            let out = base(pid)?;
            if !matches!(pid.kind, E::AddrOf(_, Mutability::Mut, dst) if local_id(dst) == Some(out))
                && !matches!(tcx.typeck(out.owner).node_type(out).kind(), TyKind::Adt(def, args)
                    if utils::ir::is_option(def.did(), tcx)
                        && args.type_at(0).peel_refs() == tcx.types.i32)
            {
                return None;
            }
            if let Some(table) = table_id(argv) {
                if !inherited(tcx, env) {
                    return None;
                }
                if table_entry(path).is_none_or(|(t, _)| t != table) {
                    base(path)?;
                    plan.shared_command(tcx, call.hir_id.owner.def_id, table)?;
                }
                plan.source(tcx, argv);
            } else if let Some(args) = fixed_arguments(tcx, call) {
                if !inherited(tcx, env) {
                    plan.sources.insert(env.hir_id);
                }
                for arg in &args {
                    if let Argument::View(id) = arg {
                        if tcx.typeck(id.owner).node_type(*id).is_raw_ptr() {
                            plan.option_arguments.insert(*id);
                        } else {
                            plan.slice_arguments.insert(*id);
                        }
                    }
                }
                plan.fixed_arguments.insert(base(argv)?, args);
            } else {
                if !inherited(tcx, env) {
                    return None;
                }
                let f = call.hir_id.owner.def_id;
                if !matches!(uncast(path).kind, E::Lit(lit) if matches!(lit.node, LitKind::ByteStr(..)))
                {
                    base(path)?;
                }
                let vector = base(argv)?;
                if let Some(position) = param(tcx, vector) {
                    let source = match uncast(argv).kind {
                        E::MethodCall(m, p, [], _) if m.ident.as_str() == "as_ptr" => p,
                        _ => uncast(argv),
                    };
                    if position != vector_parameter(tcx, f)? || local_id(source) != Some(vector) {
                        return None;
                    }
                    plan.helpers.insert(f, Command::Parameter(position));
                } else {
                    let ty = tcx.typeck(f).node_type(vector);
                    if !ty.is_box()
                        && null_fill(tcx, vector).is_none()
                        && !matches!(ty.kind(), TyKind::Adt(def, args)
                        if utils::ir::is_option(def.did(), tcx) && args.type_at(0).is_box())
                    {
                        return None;
                    }
                    plan.roles.insert(vector, Role::Shell);
                }
                if !matches!(pid.kind, E::AddrOf(..)) && param(tcx, out).is_some() {
                    pending.push((out, Role::Pid));
                }
            }
            for (value, role) in [(actions, Role::Actions), (attr, Role::Attributes)] {
                if !is_null_pointer(tcx, value) {
                    pending.push((base(value)?, role));
                }
            }
        }
        while let Some((id, role)) = pending.pop() {
            if plan.roles.insert(id, role).is_some() {
                continue;
            }
            let Some(slot) = param(tcx, id) else {
                if role != Role::Pid && !initialized.contains(&id) {
                    return None;
                }
                continue;
            };
            let f = id.owner.def_id;
            if let std::collections::hash_map::Entry::Vacant(entry) = plan.helpers.entry(f) {
                entry.insert(Command::Parameter(vector_parameter(tcx, f)?));
            }
            for site in variadic::direct_calls(tcx, f)? {
                let E::Call(_, args) = tcx.hir_expect_expr(site).kind else { return None };
                let owner = base(args.get(slot)?)?;
                pending.push((owner, role));
            }
        }
        for (f, command) in plan.helpers.clone() {
            if crate::exposed(tcx, f, exports) {
                return None;
            }
            for site in variadic::direct_calls(tcx, f)? {
                let caller = site.owner.def_id;
                let Command::Parameter(position) = command else {
                    let Command::Global(table) = command else { unreachable!() };
                    if !tcx
                        .visibility(table)
                        .is_accessible_from(caller.to_def_id(), tcx)
                    {
                        return None;
                    }
                    continue;
                };
                let E::Call(_, args) = tcx.hir_expect_expr(site).kind else { return None };
                let argv = args.get(position)?;
                if let Some(Command::Parameter(index)) = plan.helpers.get(&caller) {
                    let source = local_id(argv).or_else(|| {
                        let (id, bound) = null_checked_slice(tcx, argv)?;
                        (bound == 2_000_000).then_some(id)
                    })?;
                    if param(tcx, source)? != *index {
                        return None;
                    }
                } else {
                    plan.source(tcx, argv);
                }
            }
            for (i, p) in tcx.hir_body_owned_by(f).params.iter().enumerate() {
                let hir::PatKind::Binding(_, binding, _, None) = p.pat.kind else { return None };
                let ty = tcx.typeck(f).node_type(binding);
                if command == Command::Parameter(i) {
                    plan.roles.insert(binding, Role::Command);
                } else if matches!(ty.kind(), TyKind::RawPtr(b, _) if *b == tcx.types.i8)
                    || matches!(ty.kind(), TyKind::Adt(def, args) if utils::ir::is_option(def.did(), tcx)
                        && args.type_at(0).peel_refs() == tcx.types.i8)
                {
                    plan.roles.insert(binding, Role::String);
                }
            }
        }
        for (attr, defaults) in defaults {
            if plan.roles.contains_key(&attr) {
                plan.roles.insert(defaults, Role::Defaults);
            }
        }
        // A byte count is a number of slots only when the original copy
        // covers whole pointers. Keep the sentinel if the caller copied it.
        let mut args = None;
        for (call, dst, source) in copies {
            if !plan.is_shell(dst) {
                continue;
            }
            let owner = call.hir_id.owner.def_id;
            if !is_vector(tcx, tcx.typeck(owner).expr_ty(uncast(source)))
                || matches!(plan.helpers.get(&owner), Some(Command::Parameter(_)))
                    && plan.roles.get(&base(source)?) != Some(&Role::Command)
            {
                return None;
            }
            let args =
                args.get_or_insert_with(|| variadic::call_arguments(krate, &visitor.ast_to_hir));
            let [to, _, size] = *args.get(&call.hir_id)? else { return None };
            let (array, elem) = utils::ir::array_of_as_ptr(to, &visitor.ast_to_hir, tcx)?;
            let n = visitor.get_len_from_size(size, elem, owner)?;
            plan.slot_copies
                .insert(call.hir_id, (text(array), text(&n)));
        }
        for call in &spawns {
            let E::Call(_, [_, _, _, _, argv, _]) = call.kind else { return None };
            if table_id(argv).is_some() {
                continue;
            }
            let vector = base(argv)?;
            if !plan.fixed_arguments.contains_key(&vector) {
                plan.roles.get(&vector)?;
                plan.helpers.get(&call.hir_id.owner.def_id)?;
            }
        }
        Some(plan)
    }
}

struct Rewrite<'a, 'tcx> {
    replacements: &'a mut FxHashMap<HirId, Expr>,
    views: &'a mut FxHashMap<HirId, String>,
    tcx: TyCtxt<'tcx>,
    map: &'a utils::ir::AstToHir,
    plan: Plan,
    unresolved: bool,
}

impl Visitor<'_> for Rewrite<'_, '_> {
    fn visit_expr(&mut self, e: &Expr) {
        if let Some(id) = self.map.local_map.get(&e.id) {
            if self.plan.sources.contains(id) && !self.replacements.contains_key(id) {
                self.unresolved = true;
            }
            // Capture a borrowed slice expression after any parser edits.
            if self.plan.slice_arguments.remove(id) {
                self.views.insert(*id, text(e));
            }
        }
        visit::walk_expr(self, e)
    }
}

impl TransformVisitor<'_> {
    pub(super) fn recover_spawn(&mut self, krate: &mut Crate, exports: &[String], plan: Plan) {
        if plan
            .option_arguments
            .iter()
            .any(|id| !self.option_views.contains_key(id))
        {
            return;
        }
        self.collect_child_environments(krate, exports);
        let mut rewrite = Rewrite {
            tcx: self.tcx,
            map: &self.ast_to_hir,
            replacements: &mut self.replacements,
            views: &mut self.option_views,
            plan,
            unresolved: false,
        };
        // A source must either already be a borrowed argument slice (getopt)
        // or have an owned table replacement pending in the libc visitor.
        Visitor::visit_crate(&mut rewrite, krate);
        if rewrite.unresolved || !rewrite.plan.slice_arguments.is_empty() {
            return;
        }
        if let Some((id, capture, edits)) =
            rewrite.child_environment(krate, exports, &mut self.bytemuck)
        {
            self.before_statements.insert(id, capture);
            rewrite.replacements.extend(edits);
            self.nix = true;
        }
        self.bytemuck = true;
        self.nix_process = true;
        self.nix_signal |= rewrite.plan.roles.values().any(|r| *r == Role::Defaults);
        MutVisitor::visit_crate(&mut rewrite, krate);
    }

    pub(super) fn wait_for_child(&mut self, args: &[P<Expr>]) -> Option<Expr> {
        let [pid, status, flags] = args else { return None };
        if self.ast_to_hir.constant_int(flags, self.tcx)? != 0 {
            return None;
        }
        let write = if self.ast_to_hir.is_null(status, self.tcx) {
            String::new()
        } else {
            let e = self
                .ast_to_hir
                .get_expr(unwrap_paren(status).id, self.tcx)?;
            let E::AddrOf(_, Mutability::Mut, dst) = e.kind else { return None };
            let status = self.tcx.hir_name(local_id(dst)?);
            format!("{status} = ___status.as_raw();")
        };
        // The caller consumes the raw wait status. Decoding it through a signal
        // enum loses Linux real-time signals and can turn success into EINVAL.
        let pid = pprust::expr_to_string(pid);
        self.nix_process = true;
        self.rustix_features.insert("process");
        Some(expr!(
            "{{
                use ::rustix::process as ___process;
                let ___flags = ___process::WaitOptions::empty();
                let ___wait = match {pid} {{
                    -1 => ___process::wait(___flags),
                    i32::MIN => Err(::rustix::io::Errno::SRCH),
                    n if n < -1 => ___process::waitpgid(___process::Pid::from_raw(-n).unwrap(), ___flags),
                    n => ___process::waitpid(___process::Pid::from_raw(n), ___flags),
                }};
                match ___wait {{
                    Ok(Some((___child, ___status))) => {{ {write} ___process::Pid::as_raw(Some(___child)) }},
                    Ok(None) => 0i32,
                    Err(err) => {{ ::nix::errno::Errno::set_raw(err.raw_os_error()); -1i32 }}
                }}
            }}"
        ))
    }
}

fn text(e: &Expr) -> String {
    pprust::expr_to_string(unwrap_paren(e))
}

fn receiver(e: &Expr) -> &Expr {
    let e = utils::ast::unwrap_cast_and_paren(e);
    if let ExprKind::MethodCall(c) = &e.kind
        && matches!(c.seg.ident.as_str(), "as_ptr" | "as_mut_ptr" | "as_mut")
    {
        &c.receiver
    } else {
        e
    }
}

fn borrowed_arguments(src: &str) -> Expr {
    // Owned tables omit the NULL slot. Reintroduce it while indexing a
    // borrowed table, including when a fallback copies the last element.
    expr!(
        "&({src}).iter().map(|s| ::bytemuck::cast_slice::<u8,i8>(s.as_bytes_with_nul()))
        .chain([&[][..]]).collect::<Vec<_>>()"
    )
}

impl Rewrite<'_, '_> {
    fn object_call(&self, name: &str, hargs: &[hir::Expr<'_>], args: &[P<Expr>]) -> Option<Expr> {
        let id = base(hargs.first()?)?;
        let role = *self.plan.roles.get(&id)?;
        let var = self.tcx.hir_name(id);
        let call = match (name, args) {
            ("posix_spawn_file_actions_init" | "posix_spawnattr_init", [_]) => {
                let ty = role.object();
                return Some(expr!(
                    "match {ty}::init() {{
                        Ok(value) => {{ {var} = Some(value); 0i32 }},
                        Err(err) => err as i32
                    }}"
                ));
            }
            ("posix_spawn_file_actions_destroy" | "posix_spawnattr_destroy", [_]) => {
                return Some(expr!("{{ drop({var}.take()); 0i32 }}"));
            }
            ("posix_spawn_file_actions_adddup2", [_, from, to]) => {
                format!("add_dup2({}, {})", text(from), text(to))
            }
            ("posix_spawn_file_actions_addclose", [_, fd]) => format!("add_close({})", text(fd)),
            ("posix_spawnattr_setflags", [_, flags]) => format!(
                "set_flags(::nix::spawn::PosixSpawnFlags::from_bits_retain(({}) as i32))",
                text(flags)
            ),
            ("posix_spawnattr_setsigdefault", [_, _]) => {
                let set = self.tcx.hir_name(base(&hargs[1])?);
                format!("set_sigdefault(&{set})")
            }
            ("sigemptyset", [_]) if role == Role::Defaults => {
                return Some(expr!(
                    "{{ {var} = ::nix::sys::signal::SigSet::empty(); 0i32 }}"
                ));
            }
            ("sigaddset", [_, signal]) if role == Role::Defaults => {
                let signal = text(signal);
                return Some(expr!(
                    "match ::nix::sys::signal::Signal::try_from({signal}) {{
                        Ok(signal) => {{ {var}.add(signal); 0i32 }},
                        Err(err) => {{err.set(); -1i32}}
                    }}"
                ));
            }
            _ => return None,
        };
        Some(expr!(
            "{var}.as_mut().unwrap().{call}.map_or_else(|err| err as i32, |_| 0i32)"
        ))
    }

    fn spawn_call(
        &self,
        name: &str,
        hargs: &[hir::Expr<'_>],
        args: &[P<Expr>],
        child_env: bool,
    ) -> Option<Expr> {
        let [pid, file, actions, attr, argv, env] = hargs else { return None };
        let [_, path, _, _, command, table] = args else { return None };
        let pid_name = self.tcx.hir_name(base(pid)?);
        let out = if matches!(pid.kind, E::AddrOf(..)) {
            pid_name.to_string()
        } else {
            format!("*{pid_name}.as_deref_mut().unwrap()")
        };
        let path = if let Some(word) = self.replacements.get(&file.hir_id) {
            text(word)
        } else {
            let path = self.bytes(path)?;
            format!(
                "::std::ffi::CStr::from_bytes_until_nul(::bytemuck::cast_slice({path})).unwrap()"
            )
        };
        let vector = if let Some(table) = table_id(argv)
            && !self.plan.reads_table(argv.hir_id.owner.def_id, table)
        {
            text(self.replacements.get(&argv.hir_id)?)
        } else if let Some(id) = base(argv)
            && let Some(args) = self.plan.fixed_arguments.get(&id)
            && args.iter().all(|arg| matches!(arg, Argument::Bytes(_)))
        {
            format!("&{}", self.tcx.hir_name(id))
        } else {
            let vector = if table_id(argv).is_some() {
                "___command".to_owned()
            } else {
                text(receiver(command))
            };
            format!(
                "&({vector}).iter().take_while(|s| !s.is_empty()).map(|s|
              ::std::ffi::CStr::from_bytes_until_nul(::bytemuck::cast_slice(s)).unwrap()
            ).collect::<Vec<_>>()"
            )
        };
        let table = if child_env {
            "&___child_environment".to_owned()
        } else if inherited(self.tcx, env) {
            format!("&{}", inherited_environment())
        } else {
            text(self.replacements.get(&env.hir_id).unwrap_or(table))
        };
        let mut prefix = String::new();
        let mut suffix = String::new();
        let mut object = |arg: &hir::Expr<'_>, role: Role, default: &str| {
            if is_null_pointer(self.tcx, arg) {
                prefix.push_str(&format!("{}::init().and_then(|{default}| ", role.object()));
                suffix.push(')');
                Some(format!("&{default}"))
            } else {
                let id = base(arg)?;
                let name = self.tcx.hir_name(id);
                if param(self.tcx, id).is_some() {
                    Some(format!("{name}.unwrap()"))
                } else {
                    Some(format!("{name}.as_ref().unwrap()"))
                }
            }
        };
        let actions = object(actions, Role::Actions, "___actions")?;
        let attr = object(attr, Role::Attributes, "___attr")?;
        Some(expr!(
            "match {prefix}::nix::spawn::{name}({path}, {actions}, {attr}, {vector}, {table}){suffix} {{
                Ok(___pid) => {{ {out} = ___pid.as_raw(); 0i32 }},
                Err(___err) => ___err as i32
            }}"
        ))
    }

    fn helper_call(&mut self, f: LocalDefId, call: &hir::Expr<'_>, args: &mut ThinVec<P<Expr>>) {
        let E::Call(_, hargs) = call.kind else { return };
        for (i, p) in self.tcx.hir_body_owned_by(f).params.iter().enumerate() {
            let role = self.plan.roles.get(&p.pat.hir_id);
            let value = match role {
                Some(Role::Command) => {
                    if let Some(Command::Parameter(index)) =
                        self.plan.helpers.get(&call.hir_id.owner.def_id)
                    {
                        let owner = self.tcx.hir_body_owned_by(call.hir_id.owner.def_id);
                        let src = self.tcx.hir_name(owner.params[*index].pat.hir_id);
                        expr!("{src}")
                    } else if let Some(src) = self.replacements.get(&hargs[i].hir_id) {
                        borrowed_arguments(&text(src))
                    } else {
                        continue;
                    }
                }
                Some(Role::Actions | Role::Attributes) => {
                    let Some(id) = base(&hargs[i]) else { continue };
                    if param(self.tcx, id).is_some() {
                        continue;
                    }
                    expr!("{}.as_ref()", self.tcx.hir_name(id))
                }
                Some(Role::String) => {
                    let Some(value) = self.bytes(&args[i]) else { continue };
                    expr!("{value}")
                }
                _ => continue,
            };
            args[i] = P(value);
        }
        if let Command::Global(table) = self.plan.helpers[&f] {
            let argv = if self.plan.reads_table(call.hir_id.owner.def_id, table) {
                expr!("___command")
            } else {
                borrowed_arguments(&format!("&crate::{}[..]", self.tcx.def_path_str(table)))
            };
            args.push(P(argv));
        }
    }
}

impl MutVisitor for Rewrite<'_, '_> {
    fn flat_map_stmt(&mut self, stmt: Stmt) -> smallvec::SmallVec<[Stmt; 1]> {
        if let StmtKind::Semi(e) = &stmt.kind
            && let Some([storage, cursor]) = self.environment_assignment(e)
        {
            return smallvec::smallvec![storage, cursor];
        }
        mut_visit::walk_flat_map_stmt(self, stmt)
    }

    fn visit_item(&mut self, item: &mut Item) {
        if let ItemKind::Fn(f) = &mut item.kind
            && let Some(def) = self.map.global_map.get(&item.id)
            && self.plan.helpers.contains_key(def)
        {
            let params = self.tcx.hir_body_owned_by(*def).params;
            for (param, h) in f.sig.decl.inputs.iter_mut().zip(params) {
                match self.plan.roles.get(&h.pat.hir_id) {
                    Some(role @ (Role::Actions | Role::Attributes)) => {
                        param.ty = P(utils::ty!("Option<&{}>", role.object()))
                    }
                    Some(Role::Command) => param.ty = P(utils::ty!("&[&[i8]]")),
                    Some(Role::String) => param.ty = P(utils::ty!("&[i8]")),
                    _ => {}
                }
            }
            if matches!(self.plan.helpers[def], Command::Global(_)) {
                f.sig
                    .decl
                    .inputs
                    .push(utils::param!("___command: &[&[i8]]"));
            }
        }
        mut_visit::walk_item(self, item);
    }

    fn visit_local(&mut self, local: &mut Local) {
        if let Some(l) = self.map.get_let_stmt(local.id, self.tcx)
            && let hir::PatKind::Binding(_, id, _, _) = l.pat.kind
        {
            let role = self.plan.roles.get(&id).copied();
            let (ty, init) = match (role, self.plan.fixed_arguments.get(&id)) {
                (Some(r @ (Role::Actions | Role::Attributes)), _) => {
                    (utils::ty!("Option<{}>", r.object()), expr!("None"))
                }
                (Some(Role::Defaults), _) => (
                    utils::ty!("::nix::sys::signal::SigSet"),
                    expr!("::nix::sys::signal::SigSet::empty()"),
                ),
                (_, Some(args)) => {
                    // A missing option ends the vector. An empty argument still
                    // has its NUL byte. Borrow these views at initialization
                    // and convert only the populated prefix when launching.
                    let fixed = args.iter().all(|arg| matches!(arg, Argument::Bytes(_)));
                    let ty = if fixed { "&::std::ffi::CStr" } else { "&[u8]" };
                    let mut values = Vec::new();
                    for arg in args {
                        values.push(match arg {
                            Argument::Bytes(bytes) if fixed => {
                                format!("::std::ffi::CStr::from_bytes_until_nul({bytes}).unwrap()")
                            }
                            Argument::Bytes(bytes) => bytes.clone(),
                            Argument::View(id) => {
                                format!("::bytemuck::cast_slice({})", self.views[id])
                            }
                        });
                    }
                    (
                        utils::ty!("[{ty}; {}]", args.len()),
                        expr!("[{}]", values.join(", ")),
                    )
                }
                _ => {
                    if self.plan.helpers.contains_key(&id.owner.def_id) {
                        self.search_local(local, id);
                    }
                    mut_visit::walk_local(self, local);
                    return;
                }
            };
            local.ty = Some(P(ty));
            local.kind = LocalKind::Init(P(init));
            return;
        }
        mut_visit::walk_local(self, local);
    }

    fn visit_expr(&mut self, e: &mut Expr) {
        if let Some(h) = self.map.get_expr(e.id, self.tcx) {
            if self.replacements.contains_key(&h.hir_id) {
                return;
            }
            if let ExprKind::Call(_, args) = &mut e.kind
                && let E::Call(_, hargs) = h.kind
            {
                if let Some(f) = local_callee(self.tcx, h)
                    && self.plan.helpers.contains_key(&f)
                {
                    self.helper_call(f, h, args);
                    return;
                }
                if let Some(name) = foreign_name(self.tcx, h) {
                    let edit = match name.as_str() {
                        "posix_spawn" | "posix_spawnp" => {
                            self.spawn_call(name.as_str(), hargs, args, false)
                        }
                        _ => self.object_call(name.as_str(), hargs, args),
                    };
                    if let Some(edit) = edit {
                        *e = edit;
                        return;
                    }
                }
            }
            if self.plan.helpers.contains_key(&h.hir_id.owner.def_id)
                && let Some(edit) = self.search_expr(e, h)
            {
                *e = edit;
                return;
            }
        }
        mut_visit::walk_expr(self, e);
    }
}
