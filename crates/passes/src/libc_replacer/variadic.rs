//! Replace a local printf-style variadic interface as a unit. Every call
//! supplies a checked format, and every list copy must end up in a formatter.
use rustc_hir::ExprKind as E;
use rustc_middle::ty;
use rustc_span::Symbol;

use super::*;

#[derive(Default)]
pub(super) struct Forwarding {
    pub functions: FxHashSet<LocalDefId>,
    pub calls: FxHashMap<HirId, Action>,
    pub copies: FxHashSet<HirId>,
}

pub(super) enum Action {
    Caller(usize, (String, String)),
    Copy(Symbol),
    Length(Symbol),
    Forward(Symbol, Symbol),
    Write(Symbol, Symbol, String),
    Print(Symbol, Symbol, &'static str),
}

#[derive(Default)]
struct Calls<'a>(FxHashMap<NodeId, &'a [P<Expr>]>);
impl<'a> Visitor<'a> for Calls<'a> {
    fn visit_expr(&mut self, e: &'a Expr) {
        if let ExprKind::Call(_, args) = &e.kind {
            self.0.insert(e.id, args);
        }
        visit::walk_expr(self, e);
    }
}

pub(super) fn direct_calls(tcx: TyCtxt<'_>, f: LocalDefId) -> Option<Vec<HirId>> {
    let uses = utils::ir::path_uses(tcx, Res::Def(DefKind::Fn, f.to_def_id()));
    if uses.is_empty() {
        return None;
    }
    uses.into_iter()
        .map(|id| {
            let call = parent_expr(tcx, id)?;
            matches!(call.kind,E::Call(callee,_) if callee.hir_id==id).then_some(call.hir_id)
        })
        .collect()
}

fn binding(p: &hir::Param<'_>) -> Option<(HirId, Symbol)> {
    let hir::PatKind::Binding(_, id, name, None) = p.pat.kind else { return None };
    Some((id, name.name))
}

fn stream(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> Option<&'static str> {
    let E::Path(hir::QPath::Resolved(_, p)) = e.kind else { return None };
    let Res::Def(DefKind::Static { .. }, def) = p.res else { return None };
    if !tcx.is_foreign_item(def) {
        return None;
    }
    match tcx.item_name(def).as_str() {
        "stderr" => Some("stderr"),
        "stdout" => Some("stdout"),
        _ => None,
    }
}

// Keep a typed binding for each va_copy. In particular a copied list may
// outlive the scope in which the original name was visible.
fn copy_target(tcx: TyCtxt<'_>, call: HirId, assignments: &mut FxHashSet<HirId>) -> Option<HirId> {
    let stmt = match tcx.parent_hir_node(call) {
        hir::Node::Expr(expr) => {
            let E::Assign(dst, _, _) = expr.kind else { return None };
            let target = local_id(dst)?;
            let hir::Node::LetStmt(l) = tcx.parent_hir_node(target) else { return None };
            if l.init.is_some() {
                return None;
            }
            assignments.insert(expr.hir_id);
            l
        }
        hir::Node::LetStmt(l) => l,
        _ => return None,
    };
    let hir::PatKind::Binding(_, target, _, None) = stmt.pat.kind else { return None };
    Some(target)
}

pub(super) type CallArgs<'a> = FxHashMap<HirId, &'a [P<Expr>]>;

pub(super) fn call_arguments<'a>(krate: &'a Crate, map: &utils::ir::AstToHir) -> CallArgs<'a> {
    let mut calls = Calls::default();
    calls.visit_crate(krate);
    calls
        .0
        .into_iter()
        .filter_map(|(id, args)| Some((*map.local_map.get(&id)?, args)))
        .collect()
}

impl<'tcx> TransformVisitor<'tcx> {
    // A shared string borrow cannot coexist with a fixed mutable argument
    // into the same local or static for the duration of a call.
    pub(super) fn overlaps_mutable_input(
        &self,
        string: &hir::Expr<'tcx>,
        fixed: &[P<Expr>],
    ) -> bool {
        #[derive(Default)]
        struct Bindings(FxHashSet<Res>);
        impl<'v> hir::intravisit::Visitor<'v> for Bindings {
            fn visit_expr(&mut self, e: &'v hir::Expr<'v>) {
                if let E::Path(hir::QPath::Resolved(_, path)) = e.kind
                    && matches!(
                        path.res,
                        Res::Local(_) | Res::Def(DefKind::Static { .. }, _)
                    )
                {
                    self.0.insert(path.res);
                }
                hir::intravisit::walk_expr(self, e)
            }
        }
        let mut mutable = Bindings::default();
        for arg in fixed {
            if let Some(e) = self.ast_to_hir.get_expr(arg.id, self.tcx)
                && self
                    .tcx
                    .typeck(e.hir_id.owner)
                    .expr_ty_adjusted(e)
                    .walk()
                    .any(|a| a.as_type().is_some_and(|t| t.is_mutable_ptr()))
            {
                hir::intravisit::Visitor::visit_expr(&mut mutable, e);
            }
        }
        let mut borrowed = Bindings::default();
        hir::intravisit::Visitor::visit_expr(&mut borrowed, string);
        !mutable.0.is_disjoint(&borrowed.0)
    }

    pub(super) fn collect_forwarders(&mut self, krate: &Crate, names: &[String]) {
        let tcx = self.tcx;
        let roots: Vec<_> = tcx
            .hir_body_owners()
            .filter(|&d| {
                tcx.def_kind(d) == DefKind::Fn
                    && tcx
                        .fn_sig(d)
                        .instantiate_identity()
                        .skip_binder()
                        .c_variadic
            })
            .collect();
        if roots.is_empty() {
            return;
        }
        let arguments = call_arguments(krate, &self.ast_to_hir);
        for root in roots {
            let old = self.bytemuck;
            if let Some(plan) = self.forwarders(root, &arguments, names) {
                self.proctor_libc = true;
                self.forwarding.functions.extend(plan.functions);
                self.forwarding.copies.extend(plan.copies);
                self.forwarding.calls.extend(plan.calls);
            } else {
                self.bytemuck = old;
            }
        }
    }

    fn forwarders(
        &mut self,
        root: LocalDefId,
        arguments: &CallArgs<'_>,
        names: &[String],
    ) -> Option<Forwarding> {
        let tcx = self.tcx;
        let mut plan = Forwarding::default();
        let mut pending = vec![root];
        while let Some(f) = pending.pop() {
            if !plan.functions.insert(f) {
                continue;
            }
            let sig = tcx.fn_sig(f).instantiate_identity().skip_binder();
            if crate::exposed(tcx, f, names) || tcx.generics_of(f).count() != 0 {
                return None;
            }
            let body = tcx.hir_body_owned_by(f);
            let [fixed @ .., fmt, list] = body.params else { return None };
            // Keep an explicit return lifetime tied only to fixed inputs.
            // If the format was already a distinct reference the result
            // cannot have depended on single-input lifetime elision.
            let (kept, changed) = sig.inputs().split_at(fixed.len());
            for part in sig.output().walk().filter_map(|a| a.as_type()) {
                let ty::Ref(region, ..) = *part.kind() else { continue };
                let ty::ReBound(_, bound) = region.kind() else { return None };
                let uses_region =
                    |input: &ty::Ty<'tcx>| input.walk().any(|a| a.as_region() == Some(region));
                if !matches!(bound.kind, ty::BoundRegionKind::Named(..))
                    || !changed.first()?.is_ref()
                    || !kept.iter().any(uses_region)
                    || changed.iter().any(uses_region)
                {
                    return None;
                }
            }
            let (fmt, format) = binding(fmt)?;
            let (list, _) = binding(list)?;
            if f == root {
                for site in direct_calls(tcx, f)? {
                    let [fmt, args @ ..] = arguments.get(&site)?.get(fixed.len()..)? else {
                        return None;
                    };
                    let rendered =
                        self.typed_arguments(fmt, args, Some(&arguments[&site][..fixed.len()]))?;
                    plan.calls
                        .insert(site, Action::Caller(fixed.len(), rendered));
                }
            }
            let mut reads = FxHashSet::default();
            let mut writes = FxHashSet::default();
            let mut assignments = FxHashSet::default();
            let mut copies = vec![list];
            let mut seen = FxHashSet::default();
            while let Some(local) = copies.pop() {
                if !seen.insert(local) {
                    continue;
                }
                let values = tcx.hir_name(local);
                for id in self.uses.locals.get(&local)?.clone() {
                    if id.owner.def_id != f {
                        return None;
                    }
                    let mut parent = parent_expr(tcx, id)?;
                    // A va_copy can use a shared slice only when no use consumes
                    // an argument or rebinds the copy to another list.
                    if let E::Assign(lhs, _, _) = parent.kind
                        && lhs.hir_id == id
                    {
                        writes.insert(parent.hir_id);
                        continue;
                    }
                    if let E::MethodCall(m, recv, [], _) = parent.kind
                        && recv.hir_id == id
                    {
                        match m.ident.as_str() {
                            "clone" => {
                                let target = copy_target(tcx, parent.hir_id, &mut assignments)?;
                                plan.calls.insert(parent.hir_id, Action::Copy(values));
                                plan.copies.insert(target);
                                copies.push(target);
                                continue;
                            }
                            "as_va_list" => parent = parent_expr(tcx, parent.hir_id)?,
                            _ => return None,
                        }
                    }
                    let E::Call(_, [.., arg_fmt, arg_list]) = parent.kind else { return None };
                    if arg_list.hir_id != id
                        && !matches!(arg_list.kind,E::MethodCall(_,r,[],_) if r.hir_id==id)
                    {
                        return None;
                    }
                    let arg_fmt = match arg_fmt.kind {
                        E::MethodCall(m, recv, [], _) if m.ident.as_str() == "as_ptr" => recv,
                        _ => arg_fmt,
                    };
                    if local_id(arg_fmt) != Some(fmt) {
                        return None;
                    }
                    reads.insert(arg_fmt.hir_id);
                    let site = parent.hir_id;
                    let action = self.forward_action(
                        parent,
                        arguments.get(&site)?,
                        format,
                        values,
                        &mut pending,
                    )?;
                    plan.calls.insert(site, action);
                }
            }
            if writes != assignments {
                return None;
            }
            for &id in self.uses.locals.get(&fmt)? {
                if reads.contains(&id) {
                    continue;
                }
                let mut call = parent_expr(tcx, id)?;
                if matches!(call.kind,E::MethodCall(m,_,[],_) if m.ident.as_str()=="as_ptr") {
                    call = parent_expr(tcx, call.hir_id)?;
                }
                if foreign_name(tcx, call)?.as_str() != "strlen" {
                    return None;
                }
                plan.calls.insert(call.hir_id, Action::Length(format));
            }
        }
        // A helper may also be passed a native list from outside the group.
        for &helper in &plan.functions {
            if helper == root {
                continue;
            }
            if direct_calls(tcx, helper)?
                .iter()
                .any(|site| !plan.calls.contains_key(site))
            {
                return None;
            }
        }
        plan.calls
            .values()
            .any(|a| matches!(a, Action::Print(..) | Action::Write(..)))
            .then_some(plan)
    }

    fn forward_action(
        &mut self,
        parent: &hir::Expr<'tcx>,
        arguments: &[P<Expr>],
        format: Symbol,
        values: Symbol,
        pending: &mut Vec<LocalDefId>,
    ) -> Option<Action> {
        let tcx = self.tcx;
        let E::Call(callee, original) = parent.kind else { return None };
        let action = match foreign_name(tcx, parent).as_ref().map(|s| s.as_str()) {
            Some("vsnprintf") => {
                let [dst, n, _, _] = arguments else { return None };

                if self.ast_to_hir.is_null(dst, self.tcx) && self.ast_to_hir.is_null(n, self.tcx) {
                    Action::Print(format, values, "sink")
                } else if matches!(
                    utils::ast::unwrap_paren(n).kind,
                    ExprKind::Path(..) | ExprKind::Lit(..)
                ) && let Some(bytes) = self.conditional_bytes(dst, true)
                    && !self.overlaps_mutable_input(original.get(1)?, &arguments[..1])
                {
                    Action::Write(format, values, bytes)
                } else {
                    // We evaluate the size before taking the mutable borrow.
                    let ExprKind::MethodCall(method) = &utils::ast::unwrap_cast_and_paren(dst).kind
                    else {
                        return None;
                    };
                    if method.seg.ident.as_str() != "as_mut_ptr"
                        || utils::ast::has_side_effects(dst)
                    {
                        return None;
                    }
                    Action::Write(format, values, self.c_byte_slice_mut(dst)?)
                }
            }
            Some("vfprintf") => {
                let E::Call(_, [out, _, _]) = parent.kind else { return None };

                Action::Print(format, values, stream(tcx, out)?)
            }
            Some("vprintf") => Action::Print(format, values, "stdout"),
            None => {
                let E::Path(hir::QPath::Resolved(_, p)) = callee.kind else { return None };
                let Res::Def(DefKind::Fn, d) = p.res else { return None };
                if tcx
                    .fn_sig(d)
                    .instantiate_identity()
                    .skip_binder()
                    .c_variadic
                {
                    return None;
                }
                pending.push(d.as_local()?);
                Action::Forward(format, values)
            }
            _ => return None,
        };
        Some(action)
    }

    pub(super) fn rewrite_forwarding_call(&mut self, e: &mut Expr, action: Action) {
        match action {
            Action::Copy(name) => *e = expr!("{name}"),
            Action::Caller(index, prepared) => {
                let ExprKind::Call(_, args) = &mut e.kind else { unreachable!() };
                // Re-render children that received ordinary libc rewrites (e.g. errno).
                let (fmt, values) = self
                    .typed_arguments(&args[index], &args[index + 1..], None)
                    .unwrap_or(prepared);
                args.truncate(index);
                args.push(P(expr!("{fmt}")));
                args.push(P(expr!("&[{values}]")));
            }
            Action::Length(fmt) => {
                *e = expr!("{fmt}.iter().position(|&b| b==0).unwrap_or({fmt}.len())")
            }
            Action::Forward(fmt, list) => {
                let ExprKind::Call(_, args) = &mut e.kind else { unreachable!() };
                let n = args.len();
                args[n - 2] = P(expr!("{fmt}"));
                args[n - 1] = P(expr!("{list}"));
            }
            Action::Write(fmt, list, dst) => {
                let ExprKind::Call(_, args) = &mut e.kind else { unreachable!() };
                *e = Self::write_formatted(&dst, Some(&args[1]), fmt.as_str(), list.as_str());
            }
            Action::Print(fmt, list, out) => {
                *e = expr!("::proctor_libc::fprintf(&mut ::std::io::{out}(),{fmt},{list}).0");
            }
        }
    }
}
