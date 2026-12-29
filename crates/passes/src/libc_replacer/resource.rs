use rustc_middle::ty;
use rustc_span::Symbol;

use super::*;

// glibc exposes each rusage counter as a long and a syscall word in
// the same union. A one-field repr(C) struct has the same layout on LP64.
pub(super) fn counter<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>) -> Option<Symbol> {
    let TyKind::Adt(adt, args) = ty.kind() else { return None };
    if !adt.is_union() || !adt.did().is_local() || !adt.repr().c() {
        return None;
    }
    let [field, word] = adt.non_enum_variant().fields.raw.as_slice() else { return None };
    let name = field.name;
    (name.as_str().starts_with("ru_")
        && word.name.as_str() == format!("__{name}_word")
        && field.ty(tcx, args) == tcx.types.i64
        && word.ty(tcx, args) == tcx.types.i64)
        .then_some(name)
}

impl TransformVisitor<'_> {
    pub(super) fn counter_word(&self, e: &mut Expr) {
        let ident = match &mut e.kind {
            ExprKind::Field(_, field) => field,
            ExprKind::Struct(s) if s.fields.len() == 1 => &mut s.fields[0].ident,
            _ => return,
        };
        if !ident.as_str().starts_with("__ru_") {
            return;
        }
        let Some(value) = self.ast_to_hir.get_expr(e.id, self.tcx) else { return };
        let base = match value.kind {
            hir::ExprKind::Field(base, _) => base,
            _ => value,
        };
        let ty = self.tcx.typeck(base.hir_id.owner).expr_ty(base).peel_refs();
        if let Some(name) = counter(self.tcx, ty) {
            ident.name = name;
            if let ExprKind::Struct(s) = &mut e.kind {
                s.fields[0].is_shorthand = false;
            }
        }
    }

    // Both a successful wait and an explicit query can copy the same
    // cumulative child counters into a caller-owned record.
    pub(super) fn child_usage(&mut self, usage: &Expr, success: &str) -> Option<String> {
        let tcx = self.tcx;
        let (usage, usage_ty) = self.record_argument(usage, true)?;
        let TyKind::Adt(adt, args) = usage_ty.kind() else { return None };
        if !adt.is_struct() || tcx.item_name(adt.did()).as_str() != "rusage" {
            return None;
        }
        let mut fields = String::new();
        for field in adt.all_fields() {
            let name = field.name;
            let ty = field.ty(tcx, args);
            let counter = counter(tcx, ty);
            let member = counter.unwrap_or(name);
            match member.as_str() {
                "ru_utime" | "ru_stime" if matches!(ty.kind(), TyKind::Adt(a, _) if a.is_struct() && tcx.item_name(a.did()).as_str() == "timeval") =>
                {
                    fields += &format!(
                        "
                        {usage}.{name}.tv_sec = ___usage.{name}.tv_sec as _;
                        {usage}.{name}.tv_usec = ___usage.{name}.tv_usec as _;"
                    );
                }
                "ru_maxrss" | "ru_ixrss" | "ru_idrss" | "ru_isrss" | "ru_minflt" | "ru_majflt"
                | "ru_nswap" | "ru_inblock" | "ru_oublock" | "ru_msgsnd" | "ru_msgrcv"
                | "ru_nsignals" | "ru_nvcsw" | "ru_nivcsw"
                    if counter.is_some() || ty.is_integral() =>
                {
                    let access = counter.map_or_else(String::new, |m| format!(".{m}"));
                    fields += &format!("{usage}.{name}{access} = ___usage.{member} as _;");
                }
                _ => return None,
            }
        }
        self.nix_resource = true;
        Some(format!(
            "{{
                use ::nix::sys::resource::{{getrusage, UsageWho}};
                match getrusage(UsageWho::RUSAGE_CHILDREN) {{
                    Ok(___record) => {{
                        let ___usage: &::nix::libc::rusage = ___record.as_ref();
                        {fields}
                        {success}
                    }}
                    Err(error) => {{ error.set(); -1i32 }}
                }}
            }}"
        ))
    }

    pub(super) fn wait_with_usage(&mut self, args: &[P<Expr>]) -> Option<Expr> {
        let tcx = self.tcx;
        let [status, options, usage] = args else { return None };
        if self.ast_to_hir.constant_int(options, tcx)? != 0 {
            return None;
        }
        let (status, status_ty) = self.record_argument(status, true)?;
        if status_ty != tcx.types.i32 {
            return None;
        }
        // RUSAGE_CHILDREN is cumulative. Assume a single child and decline
        // programs with more than one wait site.
        let wait_sites = tcx
            .hir_crate_items(())
            .foreign_items()
            .map(|i| i.owner_id.to_def_id())
            .filter(|&id| {
                tcx.def_kind(id) == DefKind::Fn
                    && matches!(
                        tcx.item_name(id).as_str(),
                        "wait" | "waitpid" | "wait3" | "wait4" | "waitid"
                    )
            })
            .map(|id| utils::ir::path_uses(tcx, Res::Def(DefKind::Fn, id)).len())
            .sum::<usize>();
        if wait_sites != 1 {
            return None;
        }
        let copy = self.child_usage(
            usage,
            &format!("{status} = ___state.as_raw(); ::rustix::process::Pid::as_raw(Some(___pid))"),
        )?;
        self.rustix_features.insert("process");
        Some(expr!(
            "{{
                match ::rustix::process::wait(::rustix::process::WaitOptions::empty()) {{
                    Ok(Some((___pid, ___state))) => {copy},
                    Ok(None) => 0i32,
                    Err(error) => {{ ::nix::errno::Errno::set_raw(error.raw_os_error()); -1i32 }}
                }}
            }}"
        ))
    }
}
