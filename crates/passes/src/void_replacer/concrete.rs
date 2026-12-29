//! Unify the pointee across ordinary assignments, projections and calls.
//! A cast is evidence, not a license to pick one of several conflicting types.
use rustc_hir::{
    Expr, ExprKind as E,
    def::Res,
    intravisit::{self, Visitor},
};

use super::*;

#[derive(Default)]
struct Constraints<'tcx> {
    links: FxHashMap<HirId, Vec<HirId>>,
    // Only components with an actual declaration need rewriting. A cast at a
    // foreign call, for instance, should not trigger an edit on its own.
    declared: FxHashSet<HirId>,
    evidence: FxHashMap<HirId, ty::Ty<'tcx>>,
    blocked: FxHashSet<HirId>,
    edits: FxHashMap<HirId, Edit>,
}

enum Edit {
    Type(ast::Mutability),
    Cast(ast::Mutability),
    Erase(ast::Mutability),
    Null(ast::Mutability),
    Strip,
    ArrayAddress,
}

impl<'tcx> Constraints<'tcx> {
    fn link(&mut self, x: HirId, y: HirId) {
        self.links.entry(x).or_default().push(y);
        self.links.entry(y).or_default().push(x);
    }

    fn declare(&mut self, id: HirId, t: &hir::Ty<'_>) {
        if let hir::TyKind::Ptr(p) = t.kind {
            self.link(id, t.hir_id);
            self.declared.insert(t.hir_id);
            self.edits.insert(t.hir_id, Edit::Type(p.mutbl));
        } else {
            self.blocked.insert(id);
        }
    }

    fn solve(mut self, tcx: TyCtxt<'tcx>, plan: &mut Plan) {
        let mut seen = FxHashSet::default();
        for root in self.declared {
            let mut pending = vec![root];
            let mut group = vec![];
            let mut types = FxHashSet::default();
            let mut blocked = false;
            while let Some(id) = pending.pop() {
                if !seen.insert(id) {
                    continue;
                }
                group.push(id);
                blocked |= self.blocked.contains(&id)
                    || plan.types.contains_key(&id)
                    || plan.casts.contains_key(&id)
                    || plan.replace.contains_key(&id)
                    || plan.strip.contains(&id);
                types.extend(self.evidence.get(&id).copied());
                pending.extend(self.links.remove(&id).unwrap_or_default());
            }
            if blocked {
                continue;
            }
            // A read-only byte view can originate in a wider numeric
            // array. Keep the element cast at the array, so offsets in
            // helpers still count bytes. Never reconcile conflicting
            // typed accesses this way.
            let byte_view = types.len() > 1;
            if byte_view {
                types = group
                    .iter()
                    .filter(|id| !matches!(self.edits.get(id), Some(Edit::ArrayAddress)))
                    .filter_map(|id| self.evidence.get(id).copied())
                    .collect();
                if !types.contains(&tcx.types.i8) && !types.contains(&tcx.types.u8) {
                    continue;
                }
            }
            if types.len() != 1 {
                continue;
            }
            let elem = *types.iter().next().unwrap();
            if let ty::Adt(adt, _) = elem.kind()
                && group.iter().any(|id| {
                    !tcx.visibility(adt.did())
                        .is_accessible_from(id.owner.to_def_id(), tcx)
                })
            {
                continue;
            }
            let mut name = String::new();
            if utils::ir::format_mir_ty(&mut name, elem, tcx).is_err() {
                continue;
            }
            let ptr = |m: ast::Mutability, value: &str| format!("*{} {value}", m.ptr_str());
            for id in group {
                match self.edits.remove(&id) {
                    Some(Edit::Type(m)) => {
                        plan.types.insert(id, ptr(m, &name));
                    }
                    Some(Edit::Cast(m)) => {
                        plan.casts.insert(id, ptr(m, &name));
                    }
                    Some(Edit::Erase(m)) => {
                        plan.casts.insert(id, ptr(m, "::core::ffi::c_void"));
                    }
                    Some(Edit::Null(m)) => {
                        plan.replace.insert(id, format!("0 as {}", ptr(m, &name)));
                    }
                    Some(Edit::Strip | Edit::ArrayAddress) => {
                        plan.strip.insert(id);
                        if byte_view && self.evidence.get(&id).is_some_and(|&ty| ty != elem) {
                            plan.casts.insert(id, ptr(ast::Mutability::Not, &name));
                        }
                    }
                    None => (),
                }
            }
        }
    }
}

struct Gather<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    types: &'tcx ty::TypeckResults<'tcx>,
    vars: &'a mut Constraints<'tcx>,
    // Parameter bindings followed by a separate return variable per function.
    functions: &'a FxHashSet<LocalDefId>,
    result: HirId,
}

impl<'tcx> Gather<'_, 'tcx> {
    fn field(&mut self, base: ty::Ty<'tcx>, field: HirId, value: HirId) {
        if let ty::Adt(adt, args) = base.kind()
            && adt.is_struct()
            && args.is_empty()
            && let Some(id) = adt.non_enum_variant().fields[self.types.field_index(field)]
                .did
                .as_local()
            && let hir::Node::Field(field) = self.tcx.hir_node_by_def_id(id)
        {
            self.vars.declare(field.hir_id, field.ty);
            self.vars.link(field.hir_id, value);
        } else {
            self.vars.blocked.insert(value);
        }
    }

    fn flow(&mut self, id: HirId, e: &Expr<'_>) {
        if void_ptr(self.tcx, self.types.expr_ty(e)) {
            self.vars.link(id, e.hir_id);
        }
    }

    fn call(&mut self, e: &Expr<'_>) {
        let types = self.types;
        let tcx = self.tcx;
        let (def, args, first_arg) = match e.kind {
            E::Call(callee, args) => {
                let def = match types.expr_ty(callee).kind() {
                    ty::FnDef(def, _) => Some(*def),
                    _ => None,
                };
                (def, args, 0)
            }
            E::MethodCall(method, recv, args, _) => {
                if void_ptr(tcx, types.expr_ty(recv)) && method.ident.name.as_str() != "is_null" {
                    self.vars.blocked.insert(recv.hir_id);
                }
                (types.type_dependent_def_id(e.hir_id), args, 1)
            }
            _ => unreachable!(),
        };
        if let Some(f) = def.and_then(|def| def.as_local())
            && self.functions.contains(&f)
        {
            let body = tcx.hir_body_owned_by(f);
            let sig = tcx.fn_sig(f).instantiate_identity().skip_binder();
            // A type parameter instantiated as a void pointer can be fixed by
            // another argument. Only link pointers declared in the signature.
            let mut connect = |id, value, declared| {
                if void_ptr(tcx, declared) {
                    self.flow(id, value);
                } else if void_ptr(tcx, types.expr_ty(value)) {
                    self.vars.blocked.insert(value.hir_id);
                }
            };
            for ((arg, param), &ty) in args.iter().zip(body.params).zip(sig.inputs()) {
                connect(param.pat.hir_id, arg, ty);
            }
            connect(body.value.hir_id, e, sig.output());
        } else {
            // Preserve fixed ABI casts. For methods (including qualified
            // calls) the receiver can fix a generic argument or result to
            // a void pointer, so only cast at explicitly declared void slots.
            let sig = def.map(|d| tcx.fn_sig(d).instantiate_identity().skip_binder());
            let method = def.is_some_and(|d| tcx.def_kind(d) == DefKind::AssocFn);
            for (i, arg) in args.iter().enumerate() {
                if let ty::RawPtr(elem, m) = types.expr_ty_adjusted(arg).kind()
                    && elem.is_c_void(tcx)
                {
                    if let Some(declared) = sig.and_then(|s| s.inputs().get(first_arg + i).copied())
                        && (!method || void_ptr(tcx, declared))
                    {
                        self.vars.edits.insert(arg.hir_id, Edit::Erase(*m));
                    } else {
                        self.vars.blocked.insert(arg.hir_id);
                    }
                }
            }
            if let ty::RawPtr(elem, m) = types.expr_ty(e).kind()
                && elem.is_c_void(tcx)
            {
                if method && sig.is_some_and(|s| !void_ptr(tcx, s.output())) {
                    self.vars.blocked.insert(e.hir_id);
                } else {
                    self.vars.edits.insert(e.hir_id, Edit::Cast(*m));
                }
            }
        }
    }
}

impl<'tcx> Visitor<'tcx> for Gather<'_, 'tcx> {
    fn visit_local(&mut self, l: &'tcx hir::LetStmt<'tcx>) {
        if let hir::PatKind::Binding(_, id, ..) = l.pat.kind
            && void_ptr(self.tcx, self.types.node_type(id))
        {
            if let Some(t) = l.ty {
                self.vars.declare(id, t)
            }
            if let Some(init) = l.init {
                self.flow(id, init)
            }
        }
        intravisit::walk_local(self, l);
    }

    fn visit_expr(&mut self, e: &'tcx Expr<'tcx>) {
        let tcx = self.tcx;
        let ty = |e: &Expr<'_>| self.types.expr_ty(e);
        let erased = |e: &Expr<'_>| void_ptr(tcx, ty(e));
        let id = e.hir_id;
        match e.kind {
            E::Path(hir::QPath::Resolved(_, p)) if erased(e) => {
                if let Res::Local(local) = p.res {
                    self.vars.link(id, local);
                } else if let ty::RawPtr(_, m) = ty(e).kind() {
                    let edit = if let Res::Def(DefKind::Const, def) = p.res
                        && let Ok(v) = tcx.const_eval_poly(def)
                        && let Some(n) = v.try_to_scalar_int()
                        && n.to_bits(n.size()) == 0
                    {
                        Edit::Null(*m)
                    } else {
                        self.vars.blocked.insert(id);
                        Edit::Cast(*m)
                    };
                    self.vars.edits.insert(id, edit);
                }
            }
            E::Path(_) => {
                if let ty::FnDef(def, _) = ty(e).kind()
                    && let Some(f) = def.as_local()
                    && self.functions.contains(&f)
                    && !matches!(tcx.parent_hir_node(id), hir::Node::Expr(Expr {kind:E::Call(target,_),..}) if target.hir_id==id)
                {
                    let body = tcx.hir_body_owned_by(f);
                    self.vars.blocked.insert(body.value.hir_id);
                    self.vars
                        .blocked
                        .extend(body.params.iter().map(|p| p.pat.hir_id));
                }
            }
            E::Cast(inner, t) if erased(e) || erased(inner) => {
                if erased(e) {
                    self.vars.link(id, t.hir_id);
                    if let ty::RawPtr(_, m) = ty(e).kind() {
                        self.vars.edits.insert(t.hir_id, Edit::Type(*m));
                    }
                }
                if erased(e) && erased(inner) {
                    self.vars.link(id, inner.hir_id);
                } else {
                    let (raw, typed) = if erased(e) { (e, inner) } else { (inner, e) };
                    if let ty::RawPtr(elem, m) = ty(typed).kind() {
                        if matches!(
                            elem.kind(),
                            ty::Int(_) | ty::Uint(_) | ty::Float(_) | ty::Bool | ty::Char
                        ) || matches!(elem.kind(),ty::Adt(d,a) if d.did().is_local() && a.is_empty())
                        {
                            self.vars.evidence.insert(raw.hir_id, *elem);
                            if matches!(ty(raw).kind(),ty::RawPtr(_,n) if m==n) {
                                self.vars.link(id, raw.hir_id);
                                let edit = if erased(e)
                                    && *m == ast::Mutability::Not
                                    && elem.is_numeric()
                                    && let E::MethodCall(method, base, [], _) = inner.kind
                                    && method.ident.as_str() == "as_ptr"
                                    && matches!(ty(base).peel_refs().kind(),
                                        ty::Array(t, _) | ty::Slice(t) if t == elem)
                                {
                                    Edit::ArrayAddress
                                } else {
                                    Edit::Strip
                                };
                                self.vars.edits.insert(id, edit);
                            }
                        } else {
                            self.vars.blocked.insert(raw.hir_id);
                        }
                    }
                }
            }
            E::Field(base, _) if erased(e) => self.field(self.types.expr_ty_adjusted(base), id, id),
            E::Struct(_, fields, _) => {
                for f in fields {
                    if erased(f.expr) {
                        self.field(ty(e), f.hir_id, f.expr.hir_id);
                    }
                }
            }
            E::Assign(lhs, rhs, _) | E::Binary(_, lhs, rhs) if erased(lhs) => {
                self.flow(lhs.hir_id, rhs)
            }
            E::Call(..) | E::MethodCall(..) => self.call(e),
            E::Ret(Some(v)) => self.flow(self.result, v),
            E::Block(b, _) if erased(e) => {
                if let Some(v) = b.expr {
                    self.flow(id, v)
                }
            }
            E::If(_, a, Some(b)) if erased(e) => {
                self.flow(id, a);
                self.flow(id, b)
            }
            E::Match(_, arms, _) if erased(e) => {
                for a in arms {
                    self.flow(id, a.body)
                }
            }
            E::AddrOf(_, _, x) | E::Unary(hir::UnOp::Deref, x) if erased(x) => {
                self.vars.blocked.insert(x.hir_id);
            }
            _ if erased(e) => {
                self.vars.blocked.insert(id);
            }
            _ => (),
        }
        intravisit::walk_expr(self, e);
    }
}

pub(super) fn collect(tcx: TyCtxt<'_>, names: &[String], plan: &mut Plan) {
    let functions: FxHashSet<_> = functions(tcx)
        .filter(|&id| !plan.handled.contains(&id))
        .collect();
    let mut vars = Constraints::default();
    // Include initializers, closures and callers inside the groups handled
    // above. Only ordinary local functions can change signature here.
    for f in tcx.hir_body_owners().filter(|&f| {
        matches!(
            tcx.def_kind(f),
            DefKind::Fn
                | DefKind::Const
                | DefKind::Static { .. }
                | DefKind::Closure
                | DefKind::AssocFn
                | DefKind::AssocConst
        )
    }) {
        let body = tcx.hir_body_owned_by(f);
        let types = tcx.typeck(f);
        let result = body.value.hir_id;
        if functions.contains(&f)
            && !exposed(tcx, f, names)
            && let hir::ItemKind::Fn { sig, .. } = tcx.hir_expect_item(f).kind
        {
            for (p, t) in body.params.iter().zip(sig.decl.inputs) {
                if void_ptr(tcx, types.node_type(p.pat.hir_id)) {
                    vars.declare(p.pat.hir_id, t);
                }
            }
            if let hir::FnRetTy::Return(t) = sig.decl.output
                && void_ptr(
                    tcx,
                    tcx.fn_sig(f).instantiate_identity().skip_binder().output(),
                )
            {
                vars.declare(result, t);
            }
        } else {
            vars.blocked.insert(result);
            vars.blocked
                .extend(body.params.iter().map(|p| p.pat.hir_id));
        }
        Gather {
            tcx,
            types,
            vars: &mut vars,
            functions: &functions,
            result,
        }
        .visit_expr(body.value);
    }
    vars.solve(tcx, plan);
}

#[cfg(test)]
mod tests {
    use super::super::check;
    #[test]
    fn payload_through_fields_parameters_and_returns() {
        let code = check(
            r#"
        use std::ffi::c_void;
        struct Slot { data: *mut c_void }
        unsafe extern "C" {fn observe(p:*const c_void);}
        unsafe fn get(s:&Slot)->*mut c_void {
            let p:*mut c_void=s.data;
            observe(p);
            if p.is_null(){return 0 as *mut c_void;}
            p
        }
        fn put(s:&mut Slot,p:*mut c_void){s.data=p;}
        unsafe fn run(x:*mut i32)->i32{
            let mut s=Slot{data:0 as *mut c_void};
            put(&mut s,x as *mut c_void);
            *(get(&s) as *mut i32)
        }
        "#,
            &[],
        );
        assert!(
            code.contains("data: *mut i32") && code.contains("-> *mut i32"),
            "{code}"
        );
        assert!(code.contains("observe(p: *const c_void)"), "{code}");
    }
    #[test]
    fn existing_generic_argument_and_result_keep_the_instantiated_pointer_type() {
        let code = r#"
        use std::ffi::c_void;
        struct Slot<T = *mut c_void>(T);
        fn put<T>(slot: &mut Slot<T>, value: T) { slot.0 = value; }
        fn get<T: Copy>(slot: &Slot<T>) -> T { slot.0 }
        fn store(slot: &mut Slot, p: *mut c_void) { put(slot, p); }
        fn load(slot: &Slot) -> *mut c_void { get(slot) }
        fn run(slot: &mut Slot, p: *mut i32) -> *mut i32 {
            store(slot, p as *mut c_void);
            load(slot) as *mut i32
        }
        "#;
        assert_eq!(check(code, &[]), code);
    }

    #[test]
    fn method_argument_and_result_follow_the_receiver_type() {
        let code = r#"
        use std::ffi::c_void;
        struct Slot<T = *mut c_void>(T);
        impl<T: Copy> Slot<T> {
            fn put(&mut self, key: usize, value: T) { self.0 = value; }
            fn get(&self) -> T { self.0 }
        }
        fn store(slot: &mut Slot, p: *mut c_void) {
            if !p.is_null() { slot.put(1, p); }
        }
        fn load(slot: &Slot) -> *mut c_void { slot.get() }
        fn run(slot: &mut Slot, p: *mut i32) -> *mut i32 {
            store(slot, p as *mut c_void);
            load(slot) as *mut i32
        }
        "#;
        assert_eq!(check(code, &[]), code);
        let qualified = code
            .replace("slot.put(1, p)", "Slot::put(slot, 1, p)")
            .replace("slot.get()", "Slot::get(slot)");
        assert_eq!(check(&qualified, &[]), qualified);
    }

    #[test]
    fn method_constraints_are_specific_to_each_argument() {
        let code = check(
            r#"
        use std::ffi::c_void;
        struct Sink;
        impl Sink {
            fn send<T>(&self, first: *const c_void, second: T) {}
        }
        fn forward(s: &Sink, x: *mut c_void, y: *mut c_void) {
            if !x.is_null() { s.send::<*mut c_void>(x, y); }
        }
        fn run(s: &Sink, x: *mut i32, y: *mut u8) {
            forward(s, x as *mut c_void, y as *mut c_void);
        }
        "#,
            &[],
        );
        assert!(
            code.contains("fn forward(s: &Sink, x: *mut i32, y: *mut c_void)"),
            "{code}"
        );
    }

    #[test]
    fn external_pointer_constructor_still_allows_specialization() {
        let code = check(
            r#"
        use std::ffi::c_void;
        fn choose(take: bool, p: *mut c_void) -> *mut c_void {
            if take { p } else { std::ptr::null_mut::<c_void>() }
        }
        fn run(take: bool, p: *mut i32) -> *mut i32 {
            choose(take, p as *mut c_void) as *mut i32
        }
        "#,
            &[],
        );
        assert!(
            code.contains("fn choose(take: bool, p: *mut i32) -> *mut i32"),
            "{code}"
        );
    }

    #[test]
    fn unknown_storage_and_untyped_arithmetic_are_not_reinterpreted() {
        let code = r#"
        use std::ffi::c_void;
        static mut SAVED:*mut c_void=0 as *mut c_void;
        unsafe fn save(p:*mut c_void,out:*mut *const c_void) { *out=p; SAVED=p; }
        unsafe fn read(p:*mut c_void)->i32{*(p as *mut i32)}
        unsafe fn run(x:*mut i32,v:*mut c_void,q:*mut *const c_void)->i32 {
            save(x as *mut c_void,q);
            read(v.offset(4))
        }
        "#;
        assert_eq!(check(code, &[]), code);
    }

    #[test]
    fn includes_initializers_and_closures() {
        let code = check(
            r#"
        use std::ffi::c_void;
        struct Holder{ value:*mut c_void }
        const EMPTY:*mut c_void=0 as *mut c_void;
        static mut SAVED:Holder=Holder{value:EMPTY};
        unsafe fn set(v:*mut c_void) { SAVED.value=v; }
        unsafe fn run(x:*mut i32){ (|| set(x as *mut c_void))(); }
        "#,
            &[],
        );
        assert!(
            code.contains("value: *mut i32") && code.contains("value: 0 as *mut i32"),
            "{code}"
        );
    }

    #[test]
    fn numeric_tables_can_supply_a_shared_byte_view() {
        let code = r#"
        use std::ffi::c_void;
        unsafe fn at(p: *const c_void, offset: isize) -> i8 {
            *(p as *const i8).offset(offset)
        }
        unsafe fn relay(q: *const c_void, offset: isize) -> i8 { at(q, offset) }
        unsafe fn read(a: &[u32; 3], b: &[u16]) -> i8 {
            relay(a.as_ptr() as *const c_void, 3) ^ relay(b.as_ptr() as *const c_void, 1)
        }
        "#;
        let result = check(code, &[]);
        assert!(result.contains("q: *const i8"), "{result}");
        assert!(result.contains("as *const i8, 3)"), "{result}");
        assert!(!result.contains("as *const c_void"), "{result}");
        for incompatible in [
            code.replace("as *const i8", "as *const u32")
                .replace("offset(offset)", "offset(offset) as i8"),
            code.replace("b: &[u16]", "b: *const u16")
                .replace("b.as_ptr()", "b"),
            code.replace("u32", "bool"),
        ] {
            assert_eq!(check(&incompatible, &[]), incompatible);
        }
    }

    #[test]
    fn conflicting_evidence_or_abi_keeps_raw_declarations() {
        let code = r#"
        use std::ffi::c_void;
        fn either(p:*mut c_void) -> usize { p as usize }
        fn exported(p:*mut c_void) {}
        fn indirect(p:*mut c_void)->*mut i32 {p as *mut i32}
        fn run(x:*mut i32,y:*mut u16) {
            either(x as *mut c_void);
            either(y as *mut c_void);
            exported(x as *mut c_void);
            let f: fn(*mut c_void)->*mut i32=indirect;
        }
        "#;
        assert_eq!(check(code, &["exported".into()]), code);
    }
}
