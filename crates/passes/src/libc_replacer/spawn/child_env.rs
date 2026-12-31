//! A private launcher can set a single variable only to pass it to its
//! children. Capture the value at the overwrite, including for retry launches.
use rustc_hir::intravisit::{self, Visitor};
use rustc_span::Symbol;
use utils::{
    hir::{called_function, eval_to_int, foreign_c_symbol, parent_expr, unwrap_drop_temps},
    ir::bytes::{ByteAccess, byte_slice},
};

use super::*;

// Check uses throughout the executable, including other functions that
// could observe the change after the launcher's return. A reference through
// a function pointer is not a known reader or writer.
#[derive(Default)]
struct Uses {
    setter: Option<HirId>,
    inherited: FxHashSet<HirId>,
    calls: Vec<(Symbol, HirId)>,
    observable: bool,
}

struct Scan<'tcx>(TyCtxt<'tcx>, Uses);

impl<'tcx> Visitor<'tcx> for Scan<'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        if let E::Path(hir::QPath::Resolved(_, path)) = e.kind
            && let Res::Def(DefKind::Fn | DefKind::Static { .. }, d) = path.res
        {
            let Self(tcx, uses) = self;
            if tcx.is_foreign_item(d) {
                let name = tcx
                    .codegen_fn_attrs(d)
                    .link_name
                    .unwrap_or_else(|| tcx.item_name(d));
                match name.as_str() {
                    "setenv" => uses.observable |= uses.setter.replace(e.hir_id).is_some(),
                    "environ" | "__environ" => {
                        uses.inherited.insert(e.hir_id);
                    }
                    "getenv" | "secure_getenv" | "__secure_getenv" | "posix_spawn"
                    | "posix_spawnp" => uses.calls.push((name, e.hir_id)),
                    "unsetenv" | "putenv" | "clearenv" | "system" | "popen" | "fork" | "vfork" => {
                        uses.observable = true
                    }
                    n if n.starts_with("execl") || n.starts_with("execv") => uses.observable = true,
                    _ => {}
                }
            } else if tcx.crate_name(d.krate).as_str() == "std"
                && matches!(
                    tcx.item_name(d).as_str(),
                    "var" | "var_os" | "vars" | "vars_os" | "set_var" | "remove_var"
                )
                && tcx.def_path_str(d).starts_with("std::env::")
            {
                uses.calls.push((tcx.item_name(d), e.hir_id));
            }
        }
        intravisit::walk_expr(self, e);
    }
}

fn key<'tcx>(tcx: TyCtxt<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<&'tcx [u8]> {
    let e = uncast(e);
    let bytes = core_receiver(tcx, e, &["as_ptr"]).unwrap_or(e);
    let literal = utils::file::scan::literal_format(tcx, bytes)?;
    Some(
        std::ffi::CStr::from_bytes_until_nul(literal)
            .ok()?
            .to_bytes(),
    )
}

// The pointer pass can already have lowered getenv to var_os on an OsStr
// constructed from a NUL-terminated byte literal.
fn rust_key<'tcx>(tcx: TyCtxt<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<Vec<u8>> {
    if let E::Lit(lit) = e.kind
        && let LitKind::Str(s, _) = lit.node
    {
        return Some(s.as_str().as_bytes().to_vec());
    }
    let E::Call(_, [bytes]) = e.kind else { return None };
    let E::MethodCall(to_bytes, value, [], _) = bytes.kind else { return None };
    let E::MethodCall(unwrap, cstr, [], _) = value.kind else { return None };
    let E::Call(_, [literal]) = cstr.kind else { return None };
    let types = tcx.typeck(e.hir_id.owner);
    for (call, name) in [(e, "from_bytes"), (cstr, "from_bytes_until_nul")] {
        let E::Call(func, _) = call.kind else { return None };
        let TyKind::FnDef(d, _) = types.expr_ty(func).kind() else { return None };
        if !matches!(tcx.crate_name(d.krate).as_str(), "core" | "std")
            || tcx.item_name(*d).as_str() != name
        {
            return None;
        }
    }
    if to_bytes.ident.as_str() != "to_bytes" || unwrap.ident.as_str() != "unwrap" {
        return None;
    }
    Some(key(tcx, literal)?.to_vec())
}

// Only accept unconditional execution in this block. Keep a checked
// setenv's failure arm in place and return the replacement status to it.
fn statement(tcx: TyCtxt<'_>, set: HirId) -> Option<HirId> {
    let id = if let Some(compare) = parent_expr(tcx, set) {
        let E::Binary(op, lhs, rhs) = compare.kind else { return None };
        if !matches!(op.node, BinOpKind::Ne | BinOpKind::Eq)
            || lhs.hir_id != set
            || eval_to_int(rhs, tcx)? != 0
        {
            return None;
        }
        let mut branch = parent_expr(tcx, compare.hir_id)?;
        if matches!(branch.kind, E::DropTemps(_)) {
            branch = parent_expr(tcx, branch.hir_id)?;
        }
        let E::If(test, ..) = branch.kind else { return None };
        if unwrap_drop_temps(test).hir_id != compare.hir_id {
            return None;
        }
        branch.hir_id
    } else {
        set
    };
    Some(id)
}

impl Rewrite<'_, '_> {
    pub(super) fn child_environment(
        &self,
        krate: &Crate,
        exports: &[String],
        bytemuck: &mut bool,
    ) -> Option<(HirId, Stmt, FxHashMap<HirId, Expr>)> {
        let tcx = self.tcx;
        if !tcx
            .hir_crate_items(())
            .foreign_items()
            .any(|item| tcx.item_name(item.owner_id.to_def_id()).as_str() == "setenv")
        {
            return None;
        }
        let mut scan = Scan(tcx, Uses::default());
        for f in tcx.hir_body_owners() {
            scan.visit_body(tcx.hir_body_owned_by(f));
        }
        let mut uses = scan.1;
        let id = uses.setter?;
        let owner = id.owner.def_id;
        if uses.observable
            || tcx.def_kind(owner) != DefKind::Fn
            || tcx.visibility(owner).is_public()
            || crate::exposed(tcx, owner, exports)
        {
            return None;
        }
        let set = parent_expr(tcx, id)?;
        let E::Call(func, [name, _, overwrite]) = set.kind else { return None };
        if func.hir_id != id
            || foreign_c_symbol(tcx, called_function(set)?)?.as_str() != "setenv"
            || eval_to_int(overwrite, tcx)? != 1
        {
            return None;
        }
        let name = key(tcx, name)?;
        if name.is_empty() || name.contains(&b'=') {
            return None;
        }
        let before = statement(tcx, set.hir_id)?;
        let hir::Node::Stmt(stmt) = tcx.parent_hir_node(before) else { return None };
        let hir::Node::Block(block) = tcx.parent_hir_node(stmt.hir_id) else { return None };
        let args = variadic::call_arguments(krate, self.map);
        let [_, value, _] = *args.get(&set.hir_id)? else { return None };
        let value = byte_slice(value, false, ByteAccess::Read, self.map, tcx, bytemuck)?;
        let mut edits = FxHashMap::default();
        // Plan all of the launches together, including retries. A native
        // fallback would still see the original, unmodified environment.
        for (operation, site) in uses.calls {
            let call = parent_expr(tcx, site)?;
            let E::Call(func, inputs) = call.kind else { return None };
            if func.hir_id != site {
                return None;
            }
            match (operation.as_str(), inputs) {
                ("getenv" | "secure_getenv" | "__secure_getenv", [arg])
                    if key(tcx, arg)? != name => {}
                ("var" | "var_os", [arg]) if rust_key(tcx, arg)? != name => {}
                ("posix_spawn" | "posix_spawnp", [_, _, _, _, _, env])
                    if inherited(tcx, env)
                        && site.owner.def_id == owner
                        && (operation.as_str() != "posix_spawnp" || name != b"PATH")
                        && foreign_name(tcx, call)? == operation
                        && stmt.span.hi() <= call.span.lo()
                        && tcx.hir_parent_iter(site).any(|(p, _)| p == block.hir_id) =>
                {
                    if !uses.inherited.remove(&uncast(env).hir_id) {
                        return None;
                    }
                    let ast = *args.get(&call.hir_id)?;
                    edits.insert(
                        call.hir_id,
                        self.spawn_call(operation.as_str(), inputs, ast, true)?,
                    );
                }
                _ => return None,
            }
        }
        if edits.is_empty() || !uses.inherited.is_empty() {
            return None;
        }
        let capture = utils::stmt!(
            "let mut ___child_environment = {};",
            inherited_environment()
        );
        let prefix = name.escape_ascii();
        edits.insert(set.hir_id, expr!(r#"{{
            let ___prefix = b"{prefix}=";
            let ___value = ::std::ffi::CStr::from_bytes_until_nul({value}).unwrap().to_bytes_with_nul();
            let mut ___entry = Vec::new();
            let ___old = ___child_environment.iter().position(|s| s.as_bytes().starts_with(___prefix));
            if ___entry.try_reserve_exact(___prefix.len() + ___value.len()).is_err()
                || (___old.is_none() && ___child_environment.try_reserve(1).is_err()) {{
                ::nix::errno::Errno::ENOMEM.set();
                -1i32
            }} else {{
                ___entry.extend_from_slice(___prefix);
                ___entry.extend_from_slice(___value);
                let ___entry = ::std::ffi::CString::from_vec_with_nul(___entry).unwrap();
                if let Some(i) = ___old {{
                    ___child_environment[i] = ___entry;
                }} else {{
                    ___child_environment.push(___entry);
                }}
                0i32
            }}
        }}"#));
        Some((before, capture, edits))
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::tests::run_test;

    const LAUNCH: &str = r#"
extern "C" {
    static mut environ: *mut *mut i8;
    fn setenv(key: *const i8, value: *const i8, overwrite: i32) -> i32;
    fn getenv(key: *const i8) -> *mut i8;
    fn posix_spawn(pid: *mut i32, path: *const i8, actions: *const (), attrs: *const (),
        args: *const *mut i8, env: *const *mut i8) -> i32;
}
unsafe fn launch(path: &[i8], value: &mut [i8]) -> i32 {
    let mut pid = 0;
    let _ = ::std::env::var_os(<::std::ffi::OsStr as ::std::os::unix::ffi::OsStrExt>::from_bytes(
        ::std::ffi::CStr::from_bytes_until_nul(b"ALTERNATE\0").unwrap().to_bytes()));
    if setenv(b"DEST\0" as *const u8 as *const i8, value.as_ptr(), 1) != 0 { return -1; }
    value[0] = 0;
    let args: [*mut i8; 2] = [b"cmd\0" as *const u8 as *mut i8, 0 as *mut i8];
    posix_spawn(&raw mut pid, path.as_ptr(), std::ptr::null(), std::ptr::null(), args.as_ptr(), environ)
}
"#;

    #[test]
    fn overwrite_is_captured_before_mutation_and_shared_by_retry() {
        let code = LAUNCH.replace("    value[0] = 0;", r#"
    value[0] = 0;
    let first: [*mut i8; 2] = [b"first\0" as *const u8 as *mut i8, 0 as *mut i8];
    if value.len() > 2 {
        let status = posix_spawn(&raw mut pid, path.as_ptr(), std::ptr::null(), std::ptr::null(), first.as_ptr(), environ);
        if status == 0 { return status; }
    }
"#);
        let result = run_test(
            &code,
            &[
                r#"b"DEST=""#,
                "starts_with(___prefix)",
                "___child_environment[i] = ___entry",
                "___child_environment.push",
                "Errno::ENOMEM.set()",
                "to_bytes_with_nul()",
            ],
            &["if setenv(", "std::env::set_var"],
        );
        assert_eq!(result.code.matches("vars_os()").count(), 1);
        assert_eq!(result.code.matches("&___child_environment").count(), 2);
        assert!(
            result.code.find("___entry.extend_from_slice").unwrap()
                < result.code.find("value[0] = 0").unwrap()
        );
    }

    #[test]
    fn unconditional_overwrite_with_ignored_status() {
        let input = LAUNCH
            .replace("if setenv(", "setenv(")
            .replace(r#"b"DEST\0" as *const u8"#, r#"b"DEST\0".as_ptr()"#)
            .replace(" != 0 { return -1; }", ";");
        run_test(
            &input,
            &["let mut ___child_environment", "&___child_environment"],
            &["setenv(b"],
        );
    }

    #[test]
    fn observable_parent_state_and_conditional_overwrites_stay_native() {
        let code = LAUNCH;
        for input in [
            code.replace("value.as_ptr(), 1", "value.as_ptr(), 0"),
            code.replace("fn setenv(", r#"#[link_name = "replace_key"] fn setenv("#),
            code.replace("DEST", "D=ST"),
            code.replace("value[0] = 0;", "let lookup = getenv;"),
            code.replace("value[0] = 0;", r#"setenv(b"NEXT\0" as *const u8 as *const i8, value.as_ptr(), 1);"#),
            code.replace("unsafe fn launch", "pub unsafe fn launch"),
            code.replace("ALTERNATE", "DEST"),
            code.replace("if setenv(", "if value.len() > 1 && setenv("),
            code.replace("value[0] = 0;", "let copy = environ;"),
            code.replace("value[0] = 0;", r#"let _ = std::env::var_os("DEST");"#),
            code.replace("value[0] = 0;", "let _ = std::env::vars_os();"),
            code.replace("let mut pid = 0;", r#"
                let mut pid = 0;
                let args: [*mut i8; 2] = [b"early\0" as *const u8 as *mut i8, 0 as *mut i8];
                posix_spawn(&raw mut pid, path.as_ptr(), std::ptr::null(), std::ptr::null(), args.as_ptr(), environ);
            "#),
            format!(
                r#"{code} unsafe fn read() {{ getenv(b"DEST\0" as *const u8 as *const i8); }}"#
            ),
            format!(r#"{code} unsafe fn read(k: *const i8) {{ getenv(k); }}"#),
        ] {
            run_test(
                &input,
                &["setenv(b", "::nix::spawn::posix_spawn("],
                &["___child_environment"],
            );
        }
    }
}
