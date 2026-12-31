//! The request is read before the optional remainder is written. C permits
//! the two arguments to point to the same object.
use rustc_hir::ExprKind as E;
use rustc_middle::ty;

use super::*;

fn write_time(place: &str) -> String {
    format!("{place}.tv_sec = ___time.tv_sec as _; {place}.tv_nsec = ___time.tv_nsec as _;")
}

fn write_optional(option: &str) -> String {
    let write = write_time("___remainder");
    format!("if let Some(___remainder) = {option} {{ {write} }}")
}

fn sleep(request: &str, on_interrupt: &str) -> Expr {
    expr!(
        r#"{{
            let ___request = ::rustix::thread::Timespec {{
                tv_sec: {request}.tv_sec as _, tv_nsec: {request}.tv_nsec as _
            }};
            match ::rustix::thread::nanosleep(&___request) {{
                ::rustix::thread::NanosleepRelativeResult::Ok => 0i32,
                ::rustix::thread::NanosleepRelativeResult::Interrupted(___time) => {{
                    {on_interrupt}
                    ::nix::errno::Errno::EINTR.set();
                    -1i32
                }}
                ::rustix::thread::NanosleepRelativeResult::Err(error) => {{
                    ::nix::errno::Errno::set_raw(error.raw_os_error());
                    -1i32
                }}
            }}
        }}"#
    )
}

fn timespec<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>) -> bool {
    let TyKind::Adt(adt, args) = ty.kind() else { return false };
    adt.is_struct()
        && tcx.item_name(adt.did()).as_str() == "timespec"
        && adt
            .non_enum_variant()
            .fields
            .iter()
            .map(|field| (field.name.as_str(), field.ty(tcx, args).is_signed()))
            .eq([("tv_sec", true), ("tv_nsec", true)])
}

impl<'tcx> TransformVisitor<'tcx> {
    fn sleep_record(&self, arg: &Expr, output: bool) -> Option<String> {
        let (place, ty) = self.record_argument(arg, output)?;
        timespec(self.tcx, ty).then_some(place)
    }

    pub(super) fn nanosleep(&mut self, first: &Expr, second: &Expr) -> Option<Expr> {
        let req = self.sleep_record(first, false)?;
        let write = if self.ast_to_hir.is_null(second, self.tcx) {
            String::new()
        } else if let Some((option, ty)) = self.optional_time_record(second) {
            timespec(self.tcx, ty).then_some(())?;
            write_optional(&option)
        } else {
            write_time(&self.sleep_record(second, true)?)
        };
        self.rustix_features.insert("thread");
        self.nix = true;
        Some(sleep(&req, &write))
    }

    pub(in super::super) fn collect_sleep_forwarders(&mut self, krate: &Crate, exports: &[String]) {
        let tcx = self.tcx;
        let mut calls = None;
        for id in tcx.hir_body_owners() {
            if tcx.def_kind(id) != DefKind::Fn {
                continue;
            }
            let sig = tcx.fn_sig(id).instantiate_identity().skip_binder();
            let [req, rem] = sig.inputs() else { continue };
            let TyKind::RawPtr(record, Mutability::Mut) = *rem.kind() else { continue };
            if sig.output() != tcx.types.i32
                || !matches!(*req.kind(), TyKind::Ref(_, inner, Mutability::Not) | TyKind::RawPtr(inner, Mutability::Not) if inner == record)
                || !timespec(tcx, record)
                || tcx.generics_of(id).count() != 0
                || tcx.visibility(id).is_public()
                || crate::exposed(tcx, id, exports)
            {
                continue;
            }
            let calls =
                calls.get_or_insert_with(|| variadic::call_arguments(krate, &self.ast_to_hir));
            self.sleep_forwarder(id, record, req.is_raw_ptr(), calls);
        }
    }

    // Change a private signature only when every caller and every use of
    // the remainder can be accounted for. Keep the wrapper's own range
    // checks, chunking loop, return checks and remainder arithmetic.
    fn sleep_forwarder(
        &mut self,
        id: LocalDefId,
        record: ty::Ty<'tcx>,
        copy_request: bool,
        calls: &variadic::CallArgs<'_>,
    ) -> Option<()> {
        let tcx = self.tcx;
        let [req, rem] = tcx.hir_body_owned_by(id).params else { return None };
        let hir::PatKind::Binding(hir::BindingMode::MUT, out, name, None) = rem.pat.kind else {
            return None;
        };
        let mut edits = FxHashMap::default();
        let mut forwards = false;
        let uses = self.uses.locals.get(&out)?;
        for &site in uses {
            let parent = parent_expr(tcx, site)?;
            let replacement = match parent.kind {
                E::Call(_, [_, arg])
                    if arg.hir_id == site
                        && c_int_function(
                            tcx,
                            utils::hir::called_function(parent)?,
                            "nanosleep",
                        ) =>
                {
                    let [first, _] = *calls.get(&parent.hir_id)? else { return None };
                    let request = self.sleep_record(first, false)?;
                    forwards = true;
                    sleep(&request, &write_optional(&format!("{name}.as_deref_mut()")))
                }
                E::MethodCall(method, _, [], _) if method.ident.as_str() == "is_null" => {
                    expr!("{name}.is_none()")
                }
                E::Unary(hir::UnOp::Deref, _) => expr!("(*{name}.as_deref_mut().unwrap())"),
                _ => return None,
            };
            edits.insert(parent.hir_id, replacement);
        }
        if !forwards {
            return None;
        }
        // A raw request can alias the result. Pass a snapshot only if the
        // wrapper has already finished reading it when it uses the output.
        let input = req.pat.hir_id;
        if copy_request {
            if !tcx.type_is_copy_modulo_regions(ty::TypingEnv::post_analysis(tcx, id), record) {
                return None;
            }
            let first_output = uses.iter().map(|&site| tcx.hir_span(site).lo()).min()?;
            for &site in self.uses.locals.get(&input)? {
                let parent = parent_expr(tcx, site)?;
                if !matches!(parent.kind, E::Unary(hir::UnOp::Deref, _))
                    || parent.span.hi() > first_output
                    || tcx.hir_parent_iter(site).any(|(_, node)| {
                        matches!(node, hir::Node::Expr(e) if matches!(e.kind, E::Loop(..) | E::Closure(..)))
                    })
                {
                    return None;
                }
                edits.insert(parent.hir_id, expr!("{}", tcx.hir_name(input)));
            }
        }
        for call in variadic::direct_calls(tcx, id)? {
            let [first, second] = *calls.get(&call)? else { return None };
            let E::Call(_, [request, remainder]) = tcx.hir_expect_expr(call).kind else {
                return None;
            };
            if copy_request {
                let (value, ty) = self.record_argument(first, false)?;
                if ty != record {
                    return None;
                }
                edits.insert(request.hir_id, expr!("{value}"));
            } else if self.overlaps_mutable_input(request, std::slice::from_ref(second)) {
                return None;
            }
            let output = if self.ast_to_hir.is_null(second, tcx) {
                expr!("None")
            } else if let Some((option, ty)) = self.optional_time_record(second) {
                if ty != record {
                    return None;
                }
                expr!("{option}")
            } else {
                let (value, ty) = self.record_argument(second, true)?;
                if ty != record {
                    return None;
                }
                expr!("Some(&mut {value})")
            };
            edits.insert(remainder.hir_id, output);
        }
        let record = utils::ir::mir_ty_to_string(record, tcx);
        if copy_request {
            self.binding_types.insert(input, utils::ty!("{record}"));
        }
        self.binding_types
            .insert(out, utils::ty!("Option<&mut {record}>"));
        self.replacements.extend(edits);
        self.rustix_features.insert("thread");
        self.nix = true;
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use crate::libc_replacer::tests::run_test;

    const SLEEP: &str = r#"
#[repr(C)]
struct timespec { tv_sec: i64, tv_nsec: i64 }
impl Copy for timespec {}
impl Clone for timespec { fn clone(&self) -> Self { *self } }
extern "C" { fn nanosleep(req: *const timespec, rem: *mut timespec) -> i32; }
"#;

    #[test]
    fn nullable_remainder_is_written_only_on_interruption() {
        let input = format!(
            r#"{SLEEP}
unsafe fn run(t: timespec, mut rest: Option<&mut timespec>) -> i32 {{
    nanosleep(&t, std::ptr::null_mut());
    nanosleep(&t, rest.as_deref_mut().map_or(std::ptr::null_mut(), |r| r as *mut _))
}}
"#
        );
        let r = run_test(
            &input,
            &[
                "NanosleepRelativeResult::Interrupted",
                "if let Some(___remainder) = rest.as_deref_mut()",
                "___remainder.tv_nsec",
                "Errno::EINTR.set()",
                "Errno::set_raw(error.raw_os_error())",
            ],
            &["nanosleep(&t", ".unwrap()"],
        );
        assert_eq!(r.code.matches("::rustix::thread::nanosleep(").count(), 2);
        assert!(r.nix);
        assert_eq!(r.rustix_features, ["thread"]);
        let shared = input
            .replace("mut rest:", "rest:")
            .replace("rest.as_deref_mut()", "rest.as_deref()")
            .replace("|r| r as *mut _", "|r| r as *const timespec as *mut _");
        run_test(
            &shared,
            &["rest.as_deref().map_or"],
            &["rest.as_deref_mut()"],
        );
    }

    #[test]
    fn split_sleep_keeps_checks_and_adds_unslept_seconds() {
        let input = format!(
            r#"{SLEEP}
unsafe fn chunk(req: *const timespec, mut rest: *mut timespec) -> i32 {{
    if (*req).tv_nsec < 0 {{ return -1; }}
    let mut t = *req;
    while t.tv_sec > 60 {{
        let seconds = t.tv_sec - 60;
        t.tv_sec = 60;
        let status = nanosleep(&raw const t, rest);
        if status != 0 {{
            if !rest.is_null() {{ (*rest).tv_sec += seconds; }}
            return status;
        }}
        t.tv_sec = seconds;
        t.tv_nsec = 0;
    }}
    nanosleep(&t, rest)
}}
unsafe fn run(mut t: timespec) {{
    chunk(&raw const t, &raw mut t);
    chunk(&t, std::ptr::null_mut());
}}
"#
        );
        let r = run_test(
            &input,
            &[
                "if req.tv_nsec < 0",
                "chunk(t, Some(&mut t))",
                "chunk(t, None)",
                "if status != 0",
                "rest.is_none()",
                "tv_sec += seconds",
                "return status",
            ],
            &[
                "nanosleep(&t,",
                "nanosleep(&raw const",
                "*req",
                "(*rest).tv_sec",
            ],
        );
        assert_eq!(r.code.matches("::rustix::thread::nanosleep(").count(), 2);
        let borrowed = input
            .replace("*const timespec, mut rest", "&timespec, mut rest")
            .replace(
                "chunk(&raw const t, &raw mut t)",
                "let req = t; chunk(&req, &raw mut t)",
            );
        run_test(
            &borrowed,
            &["chunk(&req, Some(&mut t))", "chunk(&t, None)"],
            &["(*rest).tv_sec"],
        );
        let forwarded = format!(
            r#"{input}
unsafe fn opt(t: timespec, mut rest: Option<&mut timespec>) {{
    chunk(&t, rest.as_deref_mut().map_or(std::ptr::null_mut(), |r| r as *mut _));
}}
"#
        );
        run_test(
            &forwarded,
            &["chunk(t, rest.as_deref_mut())"],
            &[".map_or("],
        );

        for other in [
            input.replace("unsafe fn chunk", "pub unsafe fn chunk"),
            input.replace(
                "let mut t = *req;",
                "let addr = rest as usize; let mut t = *req;",
            ),
            input.replace("return status;", "let check = *req; return status;"),
            input.replace("let seconds = t.tv_sec", "let seconds = (*req).tv_sec"),
            input.replace("chunk(&t,", "let f = chunk; f(&t,"),
            input.replace("std::ptr::null_mut()", "7usize as *mut timespec"),
            input.replace("fn nanosleep", r#"#[link_name = "custom"] fn nanosleep"#),
        ] {
            run_test(
                &other,
                &["rest.is_null()", "nanosleep(&t, rest)"],
                &["::rustix::thread"],
            );
        }
    }
}
