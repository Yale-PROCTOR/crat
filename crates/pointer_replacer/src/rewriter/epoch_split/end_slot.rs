//! A parser can select either its caller's end slot or a scratch local.
//! Keep one cursor and publish the borrowed suffix after each write. This
//! preserves early returns and gives strto a direct local destination.
use rustc_ast::Expr;
use rustc_hash::FxHashMap;
use rustc_hir::{self as hir, ExprKind as E, HirId, def::Res};
use rustc_middle::ty::{self, TyCtxt};
use utils::{hir::unwrap_drop_temps, ir::path_uses};

#[derive(Default)]
pub(super) struct EndSlots {
    pub(super) replace: FxHashMap<HirId, Expr>,
    pub(super) publish: FxHashMap<HirId, String>,
}

fn binding(e: &hir::Expr<'_>) -> Option<HirId> {
    let E::Path(hir::QPath::Resolved(_, path)) = e.kind else { return None };
    let Res::Local(id) = path.res else { return None };
    Some(id)
}

fn parent(tcx: TyCtxt<'_>, id: HirId) -> Option<&hir::Expr<'_>> {
    let hir::Node::Expr(e) = tcx.parent_hir_node(id) else { return None };
    Some(e)
}

fn tail<'a>(e: &'a hir::Expr<'a>) -> Option<&'a hir::Expr<'a>> {
    let E::Block(b, _) = e.kind else { return None };
    b.stmts.is_empty().then_some(b.expr?)
}

impl EndSlots {
    pub(super) fn collect(
        &mut self,
        tcx: TyCtxt<'_>,
        body: &hir::Body<'_>,
        slot: HirId,
    ) -> Option<HirId> {
        let typeck = tcx.typeck(slot.owner);
        let ty::RawPtr(inner, hir::Mutability::Mut) = typeck.node_type(slot).kind() else {
            return None;
        };
        if !matches!(inner.kind(), ty::RawPtr(t, hir::Mutability::Mut) if *t == tcx.types.i8) {
            return None;
        }
        let E::Block(block, _) = body.value.kind else { return None };
        let top_level = |e: &hir::Expr<'_>| {
            block
                .stmts
                .iter()
                .any(|stmt| matches!(stmt.kind, hir::StmtKind::Semi(x) if x.hir_id == e.hir_id))
        };
        let is_param = |id| body.params.iter().any(|p| p.pat.hir_id == id);
        let mut select = None;
        let mut conversion = None;
        let mut accesses = Vec::new();
        let mut writes = Vec::new();
        for path in path_uses(tcx, Res::Local(slot)) {
            let mut usage = parent(tcx, path)?;
            if let E::Assign(lhs, rhs, _) = usage.kind
                && lhs.hir_id == path
            {
                if !top_level(usage) || select.is_some() {
                    return None;
                }
                let E::If(cond, yes, Some(no)) = rhs.kind else { return None };
                let E::Unary(hir::UnOp::Not, test) = unwrap_drop_temps(cond).kind else {
                    return None;
                };
                let E::MethodCall(method, out, [], _) = test.kind else { return None };
                let E::AddrOf(_, hir::Mutability::Mut, local) = tail(no)?.kind else { return None };
                let output = binding(out)?;
                let scratch = binding(local)?;
                if method.ident.as_str() != "is_null"
                    || binding(tail(yes)?) != Some(output)
                    || !is_param(output)
                    || typeck.node_type(output) != typeck.node_type(slot)
                    || path_uses(tcx, Res::Local(output)).len() != 2
                    || !matches!(tcx.parent_hir_node(scratch), hir::Node::LetStmt(..))
                    || path_uses(tcx, Res::Local(scratch)).len() != 1
                {
                    return None;
                }
                select = Some((usage, output, scratch));
                continue;
            }
            if let E::Call(f, [src, end, ..]) = usage.kind {
                let ty::FnDef(def, _) = typeck.expr_ty(f).kind() else { return None };
                let write = parent(tcx, usage.hir_id)?;
                let source = binding(src)?;
                if conversion.is_some()
                    || !tcx.is_foreign_item(*def)
                    || !matches!(
                        tcx.item_name(*def).as_str(),
                        "strtol" | "strtoul" | "strtoimax" | "strtoumax" | "strtod"
                    )
                    || !matches!(typeck.expr_ty(src).kind(), ty::RawPtr(t, _) if *t == tcx.types.i8)
                    || end.hir_id != path
                    || !is_param(source)
                    || !top_level(write)
                    || !matches!(write.kind, E::Assign(lhs, rhs, _) if binding(lhs).is_some() && rhs.hir_id == usage.hir_id)
                {
                    return None;
                }
                conversion = Some((write, source, path));
                writes.push(write.hir_id);
                continue;
            }
            if let E::MethodCall(method, _, [n], _) = usage.kind
                && matches!(method.ident.as_str(), "offset" | "add")
                && matches!(n.kind, E::Lit(l) if matches!(l.node, rustc_ast::LitKind::Int(v, _) if v == 0))
            {
                usage = parent(tcx, usage.hir_id)?;
            }
            let E::Unary(hir::UnOp::Deref, _) = usage.kind else { return None };
            if let Some(write) = parent(tcx, usage.hir_id) {
                match write.kind {
                    E::Assign(lhs, rhs, _) if lhs.hir_id == usage.hir_id => {
                        let E::MethodCall(m, base, [_], _) = rhs.kind else { return None };
                        let E::Unary(hir::UnOp::Deref, ptr) = base.kind else { return None };
                        if binding(ptr) != Some(slot)
                            || !matches!(m.ident.as_str(), "offset" | "add")
                        {
                            return None;
                        }
                        writes.push(write.hir_id);
                    }
                    E::AddrOf(..) | E::AssignOp(..) => return None,
                    _ => (),
                }
            }
            accesses.push(usage);
        }
        let (selector, output, scratch) = select?;
        let (convert, source, path) = conversion?;
        if selector.span.hi() > convert.span.lo()
            || accesses.iter().any(|e| e.span.lo() < convert.span.hi())
            || path_uses(tcx, Res::Local(source))
                .into_iter()
                .any(|id| utils::hir::is_lhs(tcx.hir_expect_expr(id), tcx))
        {
            return None;
        }
        let (out, tmp, src) = (
            tcx.hir_name(output),
            tcx.hir_name(scratch),
            tcx.hir_name(source),
        );
        // The generated writes also occur inside nested blocks. Their
        // names must continue to resolve to these same three bindings.
        if typeck.node_types().items().any(|(id,_)| {
            let hir::Node::Pat(p)=tcx.hir_node(HirId {owner:slot.owner,local_id:id}) else {return false;};
            matches!(p.kind,hir::PatKind::Binding(_,local,ident,_) if [out,tmp,src].contains(&ident.name) && ![output,scratch,source].contains(&local))
        }) {return None;}
        // Express the result as a suffix of the input. The nested borrow
        // then carries the input lifetime, independently of the scratch.
        let publish = format!(
            "if !{out}.is_null() {{ *{out} = {src}.add({tmp}.offset_from({src}) as usize) as *mut i8; }}"
        );
        self.publish
            .extend(writes.into_iter().map(|id| (id, publish.clone())));
        self.replace.insert(path, utils::expr!("&mut {tmp}"));
        self.replace.extend(
            accesses
                .into_iter()
                .map(|e| (e.hir_id, utils::expr!("{tmp}"))),
        );
        Some(selector.hir_id)
    }
}
