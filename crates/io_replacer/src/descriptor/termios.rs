//! A saved terminal configuration and its working copies must change together.
//! Leave the ABI record in place if it escapes or any descriptor is unknown.
use rustc_hir::ExprKind as E;

use super::*;

impl TransformVisitor<'_> {
    pub(super) fn collect_termios(&mut self, calls: &Calls<'_>) {
        let tcx = self.tcx;
        for &id in calls.args.keys() {
            if let hir::Node::Expr(call) = tcx.hir_node(id)
                && foreign_name(tcx, call).is_some_and(|n| n.as_str() == "tcgetattr")
                && let E::Call(_, [_, out]) = call.kind
                && let E::AddrOf(_, Mutability::Mut, place) = out.kind
                && let Some(root) = fields::binding(tcx, place)
                && !self.file_types.contains_key(&root)
            {
                self.terminal_copies(root, calls);
            }
        }
    }

    fn terminal_copies(&mut self, root: HirId, calls: &Calls<'_>) -> Option<()> {
        let tcx = self.tcx;
        let mut pending = vec![root];
        let mut seen = FxHashSet::default();
        let mut edits = FxHashMap::default();
        while let Some(binding) = pending.pop() {
            if !seen.insert(binding) {
                continue;
            }
            let (init, uses) = match tcx.hir_node(binding) {
                hir::Node::Field(field) => fields::record(tcx, field)?,
                _ => {
                    let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(binding) else {
                        return None;
                    };
                    (stmt.init?, self.uses.locals.get(&binding)?.clone())
                }
            };
            let E::Struct(_, fields, hir::StructTailExpr::None) = init.kind else { return None };
            if !fields.iter().all(|field| {
                let e = match field.expr.kind {
                    E::Repeat(value, _) => value,
                    _ => field.expr,
                };
                utils::hir::eval_to_int(e, tcx) == Some(0)
            }) {
                return None;
            }
            edits.insert(init.hir_id, expr!("None"));
            for id in uses {
                let name = fields::place(tcx, tcx.hir_expect_expr(id), calls)?;
                let parent = parent_expr(tcx, id)?;
                match parent.kind {
                    E::Assign(dst, src, _) if src.hir_id == id => {
                        pending.push(local_id(dst)?);
                        edits.insert(id, expr!("::std::clone::Clone::clone(&{name})"));
                    }
                    E::Assign(_, src, _) if edits.contains_key(&src.hir_id) => {}
                    E::Field(_, field) => {
                        let update = parent_expr(tcx, parent.hir_id)?;
                        let E::AssignOp(op, dst, rhs) = update.kind else { return None };
                        if dst.hir_id != parent.hir_id
                            || !matches!(
                                op.node,
                                hir::AssignOpKind::BitAndAssign
                                    | hir::AssignOpKind::BitOrAssign
                                    | hir::AssignOpKind::BitXorAssign
                            )
                        {
                            return None;
                        }
                        let (field, ty) = match field.as_str() {
                            "c_iflag" => ("input_modes", "InputModes"),
                            "c_oflag" => ("output_modes", "OutputModes"),
                            "c_cflag" => ("control_modes", "ControlModes"),
                            "c_lflag" => ("local_modes", "LocalModes"),
                            _ => return None,
                        };
                        let value = tcx.sess.source_map().span_to_snippet(rhs.span).ok()?;
                        edits.insert(parent.hir_id, expr!("{name}.as_mut().unwrap().{field}"));
                        edits.insert(
                            rhs.hir_id,
                            expr!("::rustix::termios::{ty}::from_bits_retain(({value}) as _)"),
                        );
                    }
                    E::AddrOf(..) => {
                        let call = parent_expr(tcx, parent.hir_id)?;
                        let E::Call(_, [fd, rest @ ..]) = call.kind else { return None };
                        let ast = calls.args.get(&call.hir_id)?;
                        let fd = if let Some(Expr {
                            kind: ExprKind::Call(_, args),
                            ..
                        }) = self.replacements.get(&fd.hir_id)
                            && let [view] = args.as_slice()
                        {
                            // The descriptor plan already generated AsRawFd::as_raw_fd(view).
                            pprust::expr_to_string(view)
                        } else {
                            self.descriptor(ast.first()?)?
                        };
                        let get_error =
                            "|e| { ::nix::errno::Errno::set_raw(e.raw_os_error()); -1i32 }";
                        let replacement = match (foreign_name(tcx, call)?.as_str(), rest) {
                            ("tcgetattr", [out]) if out.hir_id == parent.hir_id => expr!(
                                "::rustix::termios::tcgetattr({fd}).map_or_else({get_error},
                                    |value| {{ {name} = Some(value); 0i32 }})"
                            ),
                            ("tcsetattr", [when, input]) if input.hir_id == parent.hir_id => {
                                let action = match utils::hir::eval_to_int(when, tcx)? {
                                    0 => "Now",
                                    1 => "Drain",
                                    2 => "Flush",
                                    _ => return None,
                                };
                                expr!(
                                    "::rustix::termios::tcsetattr({fd},
                                    ::rustix::termios::OptionalActions::{action},
                                    {name}.as_ref().unwrap()).map_or_else({get_error}, |_| 0i32)"
                                )
                            }
                            _ => return None,
                        };
                        edits.insert(call.hir_id, replacement);
                    }
                    _ => return None,
                }
            }
        }
        for id in seen {
            if matches!(tcx.hir_node(id), hir::Node::Field(_)) {
                self.file_records.insert(id.owner.def_id);
            }
            self.file_types
                .insert(id, utils::ty!("Option<::rustix::termios::Termios>"));
        }
        self.replacements.extend(edits);
        self.rustix_features.insert("termios");
        self.nix = true;
        Some(())
    }
}
