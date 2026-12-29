//! Replaces extern items with `use`.

use std::path::PathBuf;

use ast::ptr::P;
use etrace::some_or;
use rustc_abi::VariantIdx;
use rustc_ast::{
    self as ast,
    mut_visit::{self, MutVisitor as _},
};
use rustc_ast_pretty::pprust;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::{
    self as hir,
    def::{DefKind, Res},
    definitions::DefPathData,
    intravisit,
};
use rustc_middle::{
    hir::nested_filter,
    ty::{self, List, TyCtxt, TypeSuperVisitable, TypeVisitor},
};
use rustc_span::{Symbol, def_id::LocalDefId};
use serde::Deserialize;
use smallvec::SmallVec;
use thin_vec::ThinVec;
use typed_arena::Arena;
use utils::{
    disjoint_set::DisjointSets,
    equiv_classes::{EquivClassId, EquivClasses},
    expr,
    ir::AstToHir,
    item, path,
};

mod cmake_reply;

#[derive(Debug, Default, Deserialize)]
pub struct Config {
    pub cmake_reply_index_file: Option<PathBuf>,
    pub build_dir: Option<PathBuf>,
    pub source_dir: Option<PathBuf>,
    #[serde(default)]
    pub choose_arbitrary: bool,
    #[serde(default)]
    pub ignore_return_type: bool,
    #[serde(default)]
    pub ignore_param_type: bool,

    #[serde(default)]
    pub function_hints: Vec<LinkHint>,
    #[serde(default)]
    pub static_hints: Vec<LinkHint>,
    #[serde(default)]
    pub type_hints: Vec<LinkHint>,
}

#[derive(Debug, Deserialize)]
pub struct LinkHint {
    pub from: String,
    pub to: String,
}

impl LinkHint {
    #[inline]
    pub fn new(from: String, to: String) -> Self {
        Self { from, to }
    }
}

pub fn resolve_extern(config: &Config, tcx: TyCtxt<'_>) -> String {
    let mut expanded_ast = utils::ast::expanded_ast(tcx);

    let priorities = config.cmake_reply_index_file.as_ref().map(|index_file| {
        let top_level_mods = expanded_ast
            .items
            .iter()
            .find_map(|item| {
                if let ast::ItemKind::Mod(_, ident, ast::ModKind::Loaded(items, _, _, _)) =
                    &item.kind
                    && ident.name.as_str() == "src"
                {
                    Some(items)
                } else {
                    None
                }
            })
            .unwrap()
            .iter()
            .filter_map(|item| {
                if let ast::ItemKind::Mod(_, ident, _) = &item.kind {
                    Some(ident.name.as_str())
                } else {
                    None
                }
            })
            .collect();
        let build_dir = config.build_dir.as_deref().unwrap();
        let source_dir = config.source_dir.as_deref().unwrap();
        cmake_reply::parse_index_file(index_file, build_dir, source_dir, &top_level_mods)
    });

    let ast_to_hir = utils::ast::make_ast_to_hir(&mut expanded_ast, tcx);
    let result = resolve(config.ignore_return_type, config.ignore_param_type, tcx);
    let resolve_map = make_resolve_map(&result, &priorities, config, tcx);
    let cast_map = if config.ignore_param_type || config.ignore_return_type {
        make_cast_map(&resolve_map, config, tcx)
    } else {
        FxHashMap::default()
    };
    utils::ast::remove_unnecessary_items_from_ast(&mut expanded_ast);
    let mut visitor = AstVisitor {
        tcx,
        ast_to_hir,
        resolve_map,
        cast_map,
        used_stack: vec![],
        updated: false,
    };
    visitor.visit_crate(&mut expanded_ast);
    pprust::crate_to_string_for_macros(&expanded_ast)
}

fn make_resolve_map(
    result: &ResolveResult,
    priorities: &Option<FxHashMap<String, usize>>,
    config: &Config,
    tcx: TyCtxt<'_>,
) -> FxHashMap<LocalDefId, LocalDefId> {
    let mut resolve_map = FxHashMap::default();
    for classes in result
        .equiv_adts
        .values()
        .chain(result.equiv_tys.values())
        .chain(result.equiv_fns.values())
        .chain(result.equiv_consts.values())
        .chain(result.equiv_statics.values())
        .chain(std::iter::once(&result.equiv_unnameds))
    {
        for class in &classes.0 {
            let rep = find_representative_def_id(class, tcx);
            for def_id in class {
                if *def_id != rep {
                    resolve_map.insert(*def_id, rep);
                }
            }
        }
    }

    for def_ids in result.opaque_foreign_tys.values() {
        if def_ids.len() <= 1 {
            continue;
        }
        let rep = find_representative_def_id(def_ids, tcx);
        for def_id in def_ids {
            if *def_id != rep {
                resolve_map.insert(*def_id, rep);
            }
        }
    }

    let mut link_failed = false;
    link_failed |= link_externs(
        "Type",
        &result.extern_adts,
        &result.equiv_adts,
        &mut resolve_map,
        &config.type_hints,
        priorities,
        config.choose_arbitrary,
        tcx,
    );
    link_failed |= link_externs(
        "Function",
        &result.extern_fns,
        &result.equiv_fns,
        &mut resolve_map,
        &config.function_hints,
        priorities,
        config.choose_arbitrary,
        tcx,
    );
    link_failed |= link_externs(
        "Static",
        &result.extern_statics,
        &result.equiv_statics,
        &mut resolve_map,
        &config.static_hints,
        priorities,
        config.choose_arbitrary,
        tcx,
    );

    assert!(!link_failed);

    resolve_map
}

struct CallCasts<'tcx> {
    args: Vec<Option<Cast<'tcx>>>,
    result: Option<&'static str>,
}

fn make_cast_map<'tcx>(
    resolve_map: &FxHashMap<LocalDefId, LocalDefId>,
    config: &Config,
    tcx: TyCtxt<'tcx>,
) -> FxHashMap<LocalDefId, CallCasts<'tcx>> {
    let mut cast_map = FxHashMap::default();
    for (&extern_id, &resolved_id) in resolve_map {
        if !tcx.def_kind(extern_id).is_fn_like() {
            continue;
        }
        let extern_sig = tcx.fn_sig(extern_id).skip_binder().skip_binder();
        let resolved_sig = tcx.fn_sig(resolved_id).skip_binder().skip_binder();
        let extern_inputs = extern_sig.inputs();
        let resolved_inputs = resolved_sig.inputs();
        if extern_inputs.len() != resolved_inputs.len() {
            continue;
        }
        let args: Vec<_> = extern_inputs
            .iter()
            .zip(resolved_inputs)
            .map(|(extern_ty, resolved_ty)| {
                if config.ignore_param_type
                    && !tys_equal_after_resolution(*extern_ty, *resolved_ty, resolve_map)
                {
                    Some(Cast {
                        extern_ty: *extern_ty,
                        target_ty: *resolved_ty,
                    })
                } else {
                    None
                }
            })
            .collect();
        // C2Rust can spell a typedef as a pointer-sized integer in one module
        // and its fixed-width equivalent in another. Preserve the caller's type.
        let width = tcx.sess.target.pointer_width;
        let result = match (extern_sig.output().kind(), resolved_sig.output().kind()) {
            (ty::Int(a), ty::Int(b)) if a != b && a.normalize(width) == b.normalize(width) => {
                Some(a.name_str())
            }
            (ty::Uint(a), ty::Uint(b)) if a != b && a.normalize(width) == b.normalize(width) => {
                Some(a.name_str())
            }
            _ => None,
        };
        if result.is_some() || args.iter().any(Option::is_some) {
            cast_map.insert(extern_id, CallCasts { args, result });
        }
    }
    cast_map
}

struct Cast<'tcx> {
    extern_ty: ty::Ty<'tcx>,
    target_ty: ty::Ty<'tcx>,
}

/// Compare two types for equality, considering that def_ids in `resolve_map`
/// that map to the same representative should be treated as equal.
fn tys_equal_after_resolution<'tcx>(
    ty1: ty::Ty<'tcx>,
    ty2: ty::Ty<'tcx>,
    resolve_map: &FxHashMap<LocalDefId, LocalDefId>,
) -> bool {
    use ty::*;
    match (ty1.kind(), ty2.kind()) {
        (Adt(adt1, args1), Adt(adt2, args2)) => {
            let did1 = resolve_def_id(adt1.did(), resolve_map);
            let did2 = resolve_def_id(adt2.did(), resolve_map);
            did1 == did2
                && args1.len() == args2.len()
                && args1.iter().zip(args2.iter()).all(|(a1, a2)| {
                    use rustc_type_ir::GenericArgKind::*;
                    match (a1.kind(), a2.kind()) {
                        (Type(t1), Type(t2)) => tys_equal_after_resolution(t1, t2, resolve_map),
                        _ => a1 == a2,
                    }
                })
        }
        (RawPtr(t1, m1), RawPtr(t2, m2)) => {
            m1 == m2 && tys_equal_after_resolution(*t1, *t2, resolve_map)
        }
        (Ref(r1, t1, m1), Ref(r2, t2, m2)) => {
            r1 == r2 && m1 == m2 && tys_equal_after_resolution(*t1, *t2, resolve_map)
        }
        (Array(t1, c1), Array(t2, c2)) => {
            c1 == c2 && tys_equal_after_resolution(*t1, *t2, resolve_map)
        }
        (Slice(t1), Slice(t2)) => tys_equal_after_resolution(*t1, *t2, resolve_map),
        (Foreign(def_id1), Foreign(def_id2)) => {
            resolve_def_id(*def_id1, resolve_map) == resolve_def_id(*def_id2, resolve_map)
        }
        (FnPtr(sig1, header1), FnPtr(sig2, header2)) => {
            if header1 != header2 {
                return false;
            }
            let sig1 = sig1.skip_binder();
            let sig2 = sig2.skip_binder();
            let inputs1 = sig1.inputs();
            let inputs2 = sig2.inputs();
            inputs1.len() == inputs2.len()
                && tys_equal_after_resolution(sig1.output(), sig2.output(), resolve_map)
                && inputs1
                    .iter()
                    .zip(inputs2)
                    .all(|(ty1, ty2)| tys_equal_after_resolution(*ty1, *ty2, resolve_map))
        }
        _ => ty1 == ty2,
    }
}

fn resolve_def_id(
    def_id: rustc_span::def_id::DefId,
    resolve_map: &FxHashMap<LocalDefId, LocalDefId>,
) -> rustc_span::def_id::DefId {
    if let Some(local) = def_id.as_local()
        && let Some(&resolved) = resolve_map.get(&local)
    {
        return resolved.to_def_id();
    }
    def_id
}

fn ty_to_string_after_resolution<'tcx>(
    ty: ty::Ty<'tcx>,
    resolve_map: &FxHashMap<LocalDefId, LocalDefId>,
    tcx: TyCtxt<'tcx>,
) -> String {
    use ty::*;
    match ty.kind() {
        Adt(adt_def, args) => {
            let def_id = adt_def.did();
            let path_str = if let Some(local) = def_id.as_local()
                && let Some(resolved) = resolve_map.get(&local)
            {
                format!("crate::{}", tcx.def_path_str(*resolved))
            } else {
                let path_str = tcx.def_path_str(def_id);
                if path_str.starts_with("std") {
                    let name = tcx.item_name(def_id);
                    let name = name.as_str();
                    if matches!(name, "Option" | "Result" | "Vec" | "String" | "Box") {
                        name.to_string()
                    } else {
                        path_str
                    }
                } else if def_id.is_local() {
                    format!("crate::{path_str}")
                } else {
                    path_str
                }
            };

            if args.is_empty() {
                path_str
            } else {
                let args = args
                    .iter()
                    .map(|arg| {
                        use rustc_type_ir::GenericArgKind::*;
                        match arg.kind() {
                            Type(ty) => ty_to_string_after_resolution(ty, resolve_map, tcx),
                            Const(cnst) => cnst.to_string(),
                            Lifetime(_) => "'_".to_string(),
                        }
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{path_str}<{args}>")
            }
        }
        Foreign(def_id) => {
            let def_id = resolve_def_id(*def_id, resolve_map);
            if def_id.is_local() {
                format!("crate::{}", tcx.def_path_str(def_id))
            } else {
                tcx.def_path_str(def_id)
            }
        }
        RawPtr(ty, mutability) => {
            let m = if mutability.is_mut() { "mut" } else { "const" };
            format!(
                "*{m} {}",
                ty_to_string_after_resolution(*ty, resolve_map, tcx)
            )
        }
        Ref(_, ty, mutability) => {
            let m = if mutability.is_mut() { "mut " } else { "" };
            format!(
                "&{m}{}",
                ty_to_string_after_resolution(*ty, resolve_map, tcx)
            )
        }
        Array(ty, cnst) => {
            format!(
                "[{}; {cnst}]",
                ty_to_string_after_resolution(*ty, resolve_map, tcx)
            )
        }
        Slice(ty) => format!("[{}]", ty_to_string_after_resolution(*ty, resolve_map, tcx)),
        FnPtr(sig, header) => {
            let sig = sig.skip_binder();
            let mut inputs: Vec<_> = sig
                .inputs()
                .iter()
                .map(|ty| ty_to_string_after_resolution(*ty, resolve_map, tcx))
                .collect();
            if header.c_variadic {
                inputs.push("...".to_string());
            }
            let safety = if header.safety.is_unsafe() {
                "unsafe "
            } else {
                ""
            };
            let abi = if header.abi.is_rustic_abi() {
                String::new()
            } else {
                format!("extern \"{}\" ", header.abi.name())
            };
            let output = ty_to_string_after_resolution(sig.output(), resolve_map, tcx);
            format!("{safety}{abi}fn({}) -> {output}", inputs.join(", "))
        }
        _ => utils::ir::mir_ty_to_string(ty, tcx),
    }
}

#[allow(clippy::too_many_arguments)]
#[inline]
fn link_externs(
    kind: &str,
    externs: &[(LocalDefId, Vec<EquivClassId>)],
    equivs: &FxHashMap<Symbol, EquivClasses<LocalDefId>>,
    resolve_map: &mut FxHashMap<LocalDefId, LocalDefId>,
    hints: &[LinkHint],
    priorities: &Option<FxHashMap<String, usize>>,
    choose_arbitrary: bool,
    tcx: TyCtxt<'_>,
) -> bool {
    let hints: FxHashMap<_, _> = hints
        .iter()
        .map(|hint| (hint.from.as_str(), hint.to.as_str()))
        .collect();

    let mut link_failed = false;
    for (def_id, link_candidates) in externs {
        let name = utils::ir::def_id_to_symbol(*def_id, tcx).unwrap();
        let classes = &equivs[&name];

        let mut link_candidates = link_candidates;
        let candidates: Vec<_>;
        if link_candidates.len() > 1
            && let Some(hint) = hints.get(tcx.def_path_str(*def_id).as_str())
        {
            candidates = link_candidates
                .iter()
                .copied()
                .filter(|id| {
                    let class = &classes.0[*id];
                    class
                        .iter()
                        .any(|def_id| tcx.def_path_str(*def_id) == *hint)
                })
                .collect();
            link_candidates = &candidates;
        }

        if let [id, others @ ..] = &link_candidates[..]
            && (choose_arbitrary || others.is_empty())
        {
            let class = &classes.0[*id];
            let rep = find_representative_def_id(class, tcx);
            resolve_map.insert(*def_id, rep);
        } else if let Some(priorities) = priorities {
            let (id, _) = link_candidates
                .iter()
                .flat_map(|cand| {
                    let class = &classes.0[*cand];
                    let priority = class
                        .iter()
                        .flat_map(|def_id| {
                            let s = tcx.def_path_str(*def_id);
                            let i = s.rfind("::").unwrap();
                            priorities.get(&s[..i]).copied()
                        })
                        .min();
                    priority.map(|p| (cand, p))
                })
                .min_by_key(|(_, p)| *p)
                .unwrap_or_else(|| panic!("{def_id:?}"));

            let class = &classes.0[*id];
            let rep = find_representative_def_id(class, tcx);
            resolve_map.insert(*def_id, rep);
        } else {
            eprintln!(
                "{kind} link failed: {} ({link_candidates:?})",
                tcx.def_path_str(*def_id)
            );
            for (id, class) in classes.0.iter_enumerated() {
                eprintln!("  {id:?}");
                for def_id in class {
                    eprintln!("    {}", tcx.def_path_str(*def_id));
                }
            }
            link_failed = true;
        }
    }
    link_failed
}

#[inline]
fn find_representative_def_id(def_ids: &[LocalDefId], tcx: TyCtxt<'_>) -> LocalDefId {
    def_ids
        .iter()
        .copied()
        .min_by_key(|def_id| tcx.def_path_str(*def_id))
        .unwrap()
}

struct ResolveResult {
    equiv_adts: FxHashMap<Symbol, EquivClasses<LocalDefId>>,
    equiv_unnameds: EquivClasses<LocalDefId>,
    extern_adts: Vec<(LocalDefId, Vec<EquivClassId>)>,
    opaque_foreign_tys: FxHashMap<Symbol, Vec<LocalDefId>>,

    equiv_tys: FxHashMap<Symbol, EquivClasses<LocalDefId>>,

    equiv_fns: FxHashMap<Symbol, EquivClasses<LocalDefId>>,
    extern_fns: Vec<(LocalDefId, Vec<EquivClassId>)>,

    equiv_consts: FxHashMap<Symbol, EquivClasses<LocalDefId>>,

    equiv_statics: FxHashMap<Symbol, EquivClasses<LocalDefId>>,
    extern_statics: Vec<(LocalDefId, Vec<EquivClassId>)>,
}

fn resolve(ignore_return_type: bool, ignore_param_type: bool, tcx: TyCtxt<'_>) -> ResolveResult {
    let mut visitor = HirVisitor::new(tcx);
    tcx.hir_visit_all_item_likes_in_crate(&mut visitor);
    let hir_data = visitor.data;

    let mut name_to_adts: FxHashMap<_, Vec<_>> = FxHashMap::default();
    let mut dependencies: FxHashMap<_, FxHashSet<_>> = FxHashMap::default();
    for def_id in hir_data.adts.iter().copied() {
        let adt_def = tcx.adt_def(def_id);
        let variant = adt_def.variant(VariantIdx::ZERO);
        let mut visitor = AdtVisitor::default();
        for fd in &variant.fields {
            let ty = fd.ty(tcx, List::empty());
            visitor.visit_ty(ty);
        }
        let name = utils::ir::def_id_to_symbol(def_id, tcx).unwrap();
        name_to_adts.entry(name).or_default().push(def_id);
        dependencies.entry(name).or_default().extend(
            visitor
                .adts
                .into_iter()
                .map(|def_id| utils::ir::def_id_to_symbol(def_id, tcx).unwrap()),
        );
    }

    let sccs: utils::graph::Sccs<_, false> = utils::graph::sccs_copied(&dependencies);
    let arena = Arena::new();
    let mut cmp = TypeComparator {
        tcx,
        equiv_adts: DisjointSets::new(&arena),
        equiv_unnameds: DisjointSets::new(&arena),
        compared_names: FxHashSet::default(),
        possibly_equiv_unnameds: FxHashSet::default(),
        visited_names: FxHashSet::default(),
        ignore_return_type,
        ignore_param_type,
    };
    let mut equiv_adts = FxHashMap::default();
    for scc_id in sccs.post_order() {
        let scc = &sccs.scc_elems[scc_id];
        for name in scc {
            if is_unnamed(name.as_str()) {
                continue;
            }
            let adts = &name_to_adts[name];
            let mut classes = EquivClasses::new();
            for def_id in adts {
                classes.insert(*def_id, |id1, id2| {
                    let res = cmp.with_equiv_unnameds_update(|cmp| cmp.cmp_adts(*id1, *id2));
                    if res {
                        cmp.equiv_adts.union(*id1, *id2);
                    }
                    res
                });
            }
            equiv_adts.insert(*name, classes);
            cmp.compared_names.insert(*name);
        }
    }
    let mut extern_adts = vec![];
    let mut opaque_foreign_tys: FxHashMap<_, Vec<_>> = FxHashMap::default();
    for def_id in hir_data.foreign_tys {
        let name = utils::ir::def_id_to_symbol(def_id, tcx).unwrap();
        if let Some(classes) = equiv_adts.get_mut(&name) {
            let mut link_candidates: Vec<_> = classes.0.indices().collect();
            filter_by_common_def_path(&mut link_candidates, def_id, classes, tcx);
            extern_adts.push((def_id, link_candidates));
        } else {
            opaque_foreign_tys.entry(name).or_default().push(def_id);
        }
    }

    let mut equiv_tys: FxHashMap<_, EquivClasses<LocalDefId>> = FxHashMap::default();
    for def_id in hir_data.tys {
        let name = utils::ir::def_id_to_symbol(def_id, tcx).unwrap();
        if is_unnamed(name.as_str()) {
            continue;
        }
        let classes = equiv_tys.entry(name).or_insert_with(EquivClasses::new);
        classes.insert(def_id, |id1, id2| {
            cmp.with_equiv_unnameds_update(|cmp| cmp.cmp_type_of(*id1, *id2))
        });
    }

    let mut equiv_fns: FxHashMap<_, EquivClasses<LocalDefId>> = FxHashMap::default();
    for def_id in hir_data.fns {
        let name = utils::ir::def_id_to_symbol(def_id, tcx).unwrap();
        let name_str = name.as_str();
        if name_str == "main" {
            continue;
        }
        let classes = equiv_fns.entry(name).or_insert_with(EquivClasses::new);
        classes.insert(def_id, |id1, id2| {
            let hir::Node::Item(item1) = tcx.hir_node_by_def_id(*id1) else { panic!() };
            let hir::Node::Item(item2) = tcx.hir_node_by_def_id(*id2) else { panic!() };
            let span1 = item1.span;
            let span2 = item2.span;
            let source_map = tcx.sess.source_map();
            let str1 = source_map.span_to_snippet(span1).unwrap();
            let str2 = source_map.span_to_snippet(span2).unwrap();
            str1 == str2 && cmp.with_equiv_unnameds_update(|cmp| cmp.cmp_fn_sigs(*id1, *id2))
        });
    }
    let mut extern_fns = vec![];
    for def_id in hir_data.foreign_fns {
        let name = utils::ir::def_id_to_symbol(def_id, tcx).unwrap();
        let classes = some_or!(equiv_fns.get_mut(&name), continue);
        let mut link_candidates: Vec<_> = classes
            .0
            .iter_enumerated()
            .filter_map(|(id, class)| {
                if cmp.with_equiv_unnameds_update(|cmp| cmp.cmp_fn_sigs(class[0], def_id)) {
                    Some(id)
                } else {
                    None
                }
            })
            .collect();
        filter_by_common_def_path(&mut link_candidates, def_id, classes, tcx);
        extern_fns.push((def_id, link_candidates));
    }

    let mut equiv_consts: FxHashMap<_, EquivClasses<LocalDefId>> = FxHashMap::default();
    for def_id in hir_data.consts {
        let name = utils::ir::def_id_to_symbol(def_id, tcx).unwrap();
        let classes = equiv_consts.entry(name).or_insert_with(EquivClasses::new);
        classes.insert(def_id, |id1, id2| {
            cmp.with_equiv_unnameds_update(|cmp| cmp.cmp_type_of(*id1, *id2))
                && const_body_eq(*id1, *id2, tcx)
        });
    }

    let mut equiv_statics: FxHashMap<_, EquivClasses<LocalDefId>> = FxHashMap::default();
    for def_id in hir_data.statics {
        let name = utils::ir::def_id_to_symbol(def_id, tcx).unwrap();
        let classes = equiv_statics.entry(name).or_insert_with(EquivClasses::new);
        classes.insert(def_id, |id1, id2| {
            if !cmp.with_equiv_unnameds_update(|cmp| cmp.cmp_type_of(*id1, *id2)) {
                return false;
            }
            let init1 = tcx.eval_static_initializer(*id1);
            let init2 = tcx.eval_static_initializer(*id2);
            init1 == init2
        });
    }
    let mut extern_statics = vec![];
    for def_id in hir_data.foreign_statics {
        let name = utils::ir::def_id_to_symbol(def_id, tcx).unwrap();
        let classes = some_or!(equiv_statics.get_mut(&name), continue);
        let mut link_candidates: Vec<_> = classes
            .0
            .iter_enumerated()
            .filter_map(|(id, class)| {
                if cmp.with_equiv_unnameds_update(|cmp| cmp.cmp_type_of(class[0], def_id)) {
                    Some(id)
                } else {
                    None
                }
            })
            .collect();
        filter_by_common_def_path(&mut link_candidates, def_id, classes, tcx);
        extern_statics.push((def_id, link_candidates));
    }

    let equiv_unnameds = cmp.equiv_unnameds.to_equiv_classes();

    ResolveResult {
        equiv_adts,
        equiv_unnameds,
        extern_adts,
        opaque_foreign_tys,
        equiv_tys,
        equiv_fns,
        extern_fns,
        equiv_consts,
        equiv_statics,
        extern_statics,
    }
}

fn const_body_eq(def_id1: LocalDefId, def_id2: LocalDefId, tcx: TyCtxt<'_>) -> bool {
    let hir::Node::Item(item1) = tcx.hir_node_by_def_id(def_id1) else { panic!() };
    let hir::Node::Item(item2) = tcx.hir_node_by_def_id(def_id2) else { panic!() };
    let hir::ItemKind::Const(_, _, _, body_id1) = item1.kind else { panic!() };
    let hir::ItemKind::Const(_, _, _, body_id2) = item2.kind else { panic!() };

    let source_map = tcx.sess.source_map();
    let body1 = tcx.hir_body(body_id1).value;
    let body2 = tcx.hir_body(body_id2).value;
    source_map.span_to_snippet(body1.span).unwrap()
        == source_map.span_to_snippet(body2.span).unwrap()
}

fn filter_by_common_def_path(
    candidates: &mut Vec<EquivClassId>,
    def_id: LocalDefId,
    classes: &EquivClasses<LocalDefId>,
    tcx: TyCtxt<'_>,
) {
    if candidates.len() > 1 {
        let common_lengths: Vec<_> = candidates
            .iter()
            .map(|id| {
                let class = &classes.0[*id];
                let max = class
                    .iter()
                    .map(|def_id0| common_def_path_len(def_id, *def_id0, tcx))
                    .max()
                    .unwrap();
                (*id, max)
            })
            .collect();
        candidates.clear();
        let mut max = 0;
        for (i, len) in common_lengths {
            if len > max {
                max = len;
                candidates.clear();
                candidates.push(i);
            } else if len == max {
                candidates.push(i);
            }
        }
    }
}

fn common_def_path_len(def_id1: LocalDefId, def_id2: LocalDefId, tcx: TyCtxt<'_>) -> usize {
    let def_path1 = tcx.def_path(def_id1.to_def_id());
    let def_path2 = tcx.def_path(def_id2.to_def_id());
    def_path1
        .data
        .into_iter()
        .zip(def_path2.data)
        .take_while(|(data1, data2)| {
            let DefPathData::TypeNs(name1) = data1.data else { panic!() };
            let DefPathData::TypeNs(name2) = data2.data else { panic!() };
            name1 == name2
        })
        .count()
}

struct TypeComparator<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,

    equiv_adts: DisjointSets<'a, LocalDefId>,
    equiv_unnameds: DisjointSets<'a, LocalDefId>,
    compared_names: FxHashSet<Symbol>,

    possibly_equiv_unnameds: FxHashSet<(LocalDefId, LocalDefId)>,
    visited_names: FxHashSet<Symbol>,

    ignore_return_type: bool,
    ignore_param_type: bool,
}

impl<'tcx> TypeComparator<'_, 'tcx> {
    #[inline]
    fn with_equiv_unnameds_update<F: FnMut(&mut Self) -> bool>(&mut self, mut f: F) -> bool {
        self.possibly_equiv_unnameds.clear();
        let res = f(self);
        let possibly_equiv_unnameds = self.possibly_equiv_unnameds.drain();
        if res {
            for (unnamed1, unnamed2) in possibly_equiv_unnameds {
                self.equiv_unnameds.union(unnamed1, unnamed2);
            }
        }
        res
    }

    fn cmp_adts(&mut self, def_id1: LocalDefId, def_id2: LocalDefId) -> bool {
        let name = utils::ir::def_id_to_symbol(def_id1, self.tcx).unwrap();
        let unnamed = is_unnamed(name.as_str());
        if !unnamed {
            if self.compared_names.contains(&name) {
                return self.equiv_adts.equiv(def_id1, def_id2) == Some(true);
            }
            self.visited_names.insert(name);
        }
        let res = self.cmp_adts_inner(def_id1, def_id2);
        if !unnamed {
            assert!(self.visited_names.remove(&name));
        }
        res
    }

    fn cmp_adts_inner(&mut self, def_id1: LocalDefId, def_id2: LocalDefId) -> bool {
        let hir::Node::Item(item1) = self.tcx.hir_node_by_def_id(def_id1) else { panic!() };
        let hir::Node::Item(item2) = self.tcx.hir_node_by_def_id(def_id2) else { panic!() };

        let ((hir::ItemKind::Struct(_, _, vd1), hir::ItemKind::Struct(_, _, vd2))
        | (hir::ItemKind::Union(_, _, vd1), hir::ItemKind::Union(_, _, vd2))) =
            (item1.kind, item2.kind)
        else {
            return false;
        };

        match (vd1, vd2) {
            (
                hir::VariantData::Struct { fields: fs1, .. },
                hir::VariantData::Struct { fields: fs2, .. },
            )
            | (hir::VariantData::Tuple(fs1, _, _), hir::VariantData::Tuple(fs2, _, _)) => {
                if fs1.len() != fs2.len() {
                    return false;
                }
                for (f1, f2) in fs1.iter().zip(fs2) {
                    if f1.ident.name != f2.ident.name {
                        return false;
                    }
                    let ty1 = self.tcx.type_of(f1.def_id).skip_binder();
                    let ty2 = self.tcx.type_of(f2.def_id).skip_binder();
                    if !self.cmp_tys(ty1, ty2) {
                        return false;
                    }
                }
            }
            (hir::VariantData::Unit(_, _), hir::VariantData::Unit(_, _)) => {}
            _ => return false,
        }

        true
    }

    fn cmp_tys(&mut self, ty1: ty::Ty<'tcx>, ty2: ty::Ty<'tcx>) -> bool {
        use ty::*;
        let ty1_kind = ty1.kind();
        let ty2_kind = ty2.kind();
        match ty1_kind {
            Bool | Char | Int(_) | Uint(_) | Float(_) | Never => ty1_kind == ty2_kind,
            Adt(adt_def1, args1) => {
                if let Foreign(def_id2) = ty2_kind {
                    let def_id1 = adt_def1.did();
                    let name1 = utils::ir::def_id_to_symbol(def_id1, self.tcx).unwrap();
                    let name2 = utils::ir::def_id_to_symbol(def_id2, self.tcx).unwrap();
                    return name1 == name2;
                }
                let Adt(adt_def2, args2) = ty2_kind else { return false };

                if args1.len() != args2.len() {
                    return false;
                }

                let def_id1 = adt_def1.did();
                let name1 = utils::ir::def_id_to_symbol(def_id1, self.tcx).unwrap();
                let def_id2 = adt_def2.did();
                let name2 = utils::ir::def_id_to_symbol(def_id2, self.tcx).unwrap();

                match (def_id1.as_local(), def_id2.as_local()) {
                    (Some(def_id1), Some(def_id2)) => {
                        assert!(args1.is_empty());
                        match (is_unnamed(name1.as_str()), is_unnamed(name2.as_str())) {
                            (true, true) => {
                                let res = self.cmp_adts(def_id1, def_id2);
                                if res {
                                    self.possibly_equiv_unnameds.insert((def_id1, def_id2));
                                }
                                res
                            }
                            (false, false) => {
                                if name1 != name2 {
                                    false
                                } else if self.visited_names.contains(&name1) {
                                    true
                                } else {
                                    self.cmp_adts(def_id1, def_id2)
                                }
                            }
                            _ => false,
                        }
                    }
                    (None, None) => {
                        def_id1 == def_id2
                            && args1.iter().zip(args2.iter()).all(|(arg1, arg2)| {
                                use rustc_type_ir::GenericArgKind::*;
                                match (arg1.kind(), arg2.kind()) {
                                    (Type(ty1), Type(ty2)) => self.cmp_tys(ty1, ty2),
                                    (Lifetime(_), Lifetime(_)) => true,
                                    (Const(_), Const(_)) => true,
                                    _ => false,
                                }
                            })
                    }
                    _ => false,
                }
            }
            Foreign(def_id1) => match ty2_kind {
                Adt(_, _) => self.cmp_tys(ty2, ty1),
                Foreign(def_id2) => {
                    let name1 = utils::ir::def_id_to_symbol(def_id1, self.tcx).unwrap();
                    let name2 = utils::ir::def_id_to_symbol(def_id2, self.tcx).unwrap();
                    name1 == name2
                }
                _ => false,
            },
            Array(ty1, _) => {
                let Array(ty2, _) = ty2_kind else { return false };
                self.cmp_tys(*ty1, *ty2)
            }
            RawPtr(ty1, m1) => {
                let RawPtr(ty2, m2) = ty2_kind else { return false };
                m1 == m2 && self.cmp_tys(*ty1, *ty2)
            }
            FnPtr(sig1, header1) => {
                let FnPtr(sig2, header2) = ty2_kind else { return false };
                if header1 != header2 {
                    return false;
                }
                let sig1 = sig1.skip_binder();
                let sig2 = sig2.skip_binder();
                if !self.cmp_tys(sig1.output(), sig2.output()) {
                    return false;
                }
                let inputs1 = sig1.inputs();
                let inputs2 = sig2.inputs();
                if inputs1.len() != inputs2.len() {
                    return false;
                }
                inputs1
                    .iter()
                    .zip(inputs2)
                    .all(|(ty1, ty2)| self.cmp_tys(*ty1, *ty2))
            }
            Tuple(tys1) => {
                let Tuple(tys2) = ty2_kind else { return false };
                // Only appears as (), being the return type of a function.
                assert_eq!(tys1.len(), 0);
                assert_eq!(tys2.len(), 0);
                true
            }
            _ => panic!("{ty1_kind:?}"),
        }
    }

    fn cmp_fn_sigs(&mut self, def_id1: LocalDefId, def_id2: LocalDefId) -> bool {
        let sig1 = self.tcx.fn_sig(def_id1).skip_binder().skip_binder();
        let sig2 = self.tcx.fn_sig(def_id2).skip_binder().skip_binder();
        let inputs1 = sig1.inputs();
        let inputs2 = sig2.inputs();
        if sig1.c_variadic != sig2.c_variadic
            || sig1.safety != sig2.safety
            || sig1.abi != sig2.abi
            || inputs1.len() != inputs2.len()
        {
            return false;
        }
        if !self.ignore_param_type {
            for (ty1, ty2) in inputs1.iter().zip(inputs2) {
                if !self.cmp_tys(*ty1, *ty2) {
                    return false;
                }
            }
        }
        self.ignore_return_type || self.cmp_tys(sig1.output(), sig2.output())
    }

    fn cmp_type_of(&mut self, def_id1: LocalDefId, def_id2: LocalDefId) -> bool {
        let ty1 = self.tcx.type_of(def_id1).skip_binder();
        let ty2 = self.tcx.type_of(def_id2).skip_binder();
        self.cmp_tys(ty1, ty2)
    }
}

fn is_unnamed(name: &str) -> bool {
    name.starts_with("C2RustUnnamed")
}

struct AstVisitor<'tcx> {
    tcx: TyCtxt<'tcx>,
    ast_to_hir: AstToHir,
    resolve_map: FxHashMap<LocalDefId, LocalDefId>,
    cast_map: FxHashMap<LocalDefId, CallCasts<'tcx>>,
    used_stack: Vec<FxHashSet<LocalDefId>>,
    updated: bool,
}

impl mut_visit::MutVisitor for AstVisitor<'_> {
    fn flat_map_item(&mut self, item: P<ast::Item>) -> SmallVec<[P<ast::Item>; 1]> {
        let hir_item = self.ast_to_hir.get_item(item.id, self.tcx).unwrap();
        if let ast::ItemKind::Fn(..)
        | ast::ItemKind::Const(..)
        | ast::ItemKind::Static(..)
        | ast::ItemKind::Struct(..)
        | ast::ItemKind::Union(..)
        | ast::ItemKind::TyAlias(..) = &item.kind
            && self.resolve_map.contains_key(&hir_item.owner_id.def_id)
        {
            self.updated = true;
            SmallVec::new()
        } else if let hir::ItemKind::Impl(imp) = &hir_item.kind
            && let hir::TyKind::Path(hir::QPath::Resolved(_, path)) = imp.self_ty.kind
            && let Res::Def(_, def_id) = path.res
            && let Some(def_id) = def_id.as_local()
            && self.resolve_map.contains_key(&def_id)
        {
            self.updated = true;
            SmallVec::new()
        } else {
            let mut items = mut_visit::walk_flat_map_item(self, item);
            items.retain(|item| {
                if let ast::ItemKind::ForeignMod(fm) = &item.kind {
                    !fm.items.is_empty()
                } else {
                    true
                }
            });
            items
        }
    }

    fn visit_item(&mut self, item: &mut ast::Item) {
        if matches!(
            item.kind,
            ast::ItemKind::Mod(_, _, ast::ModKind::Loaded(..))
        ) {
            self.used_stack.push(FxHashSet::default());
        }

        mut_visit::walk_item(self, item);

        if let ast::ItemKind::Mod(_, _, ast::ModKind::Loaded(items, _, _, _)) = &mut item.kind {
            let mut used: Vec<_> = self
                .used_stack
                .pop()
                .unwrap()
                .into_iter()
                .map(|def_id| self.tcx.def_path_str(def_id))
                .collect();
            if !used.is_empty() {
                used.sort();
                used.dedup();
                let mut new_items: ThinVec<_> = used
                    .into_iter()
                    .map(|s| P(item!("use crate::{};", s)))
                    .collect();
                new_items.append(items);
                *items = new_items;
                self.updated = true;
            }
        }
    }

    fn flat_map_foreign_item(
        &mut self,
        item: P<ast::ForeignItem>,
    ) -> SmallVec<[P<ast::ForeignItem>; 1]> {
        let hir_item = self.ast_to_hir.get_foreign_item(item.id, self.tcx).unwrap();
        if let ast::ForeignItemKind::Fn(..)
        | ast::ForeignItemKind::Static(..)
        | ast::ForeignItemKind::TyAlias(..) = &item.kind
            && self.resolve_map.contains_key(&hir_item.owner_id.def_id)
        {
            self.updated = true;
            SmallVec::new()
        } else {
            mut_visit::walk_flat_map_foreign_item(self, item)
        }
    }

    fn visit_expr(&mut self, expr: &mut ast::Expr) {
        mut_visit::walk_expr(self, expr);

        if let ast::ExprKind::Call(callee, args) = &mut expr.kind
            && let ast::ExprKind::Path(_, path) = &callee.kind
            && let Some(res) = self.ast_to_hir.path_span_to_res.get(&path.span)
            && let Res::Def(_, def_id) = *res
            && let Some(def_id) = def_id.as_local()
            && let Some(casts) = self.cast_map.get(&def_id)
        {
            for (arg, cast) in args.iter_mut().zip(&casts.args) {
                if let Some(cast) = cast {
                    let arg_str = pprust::expr_to_string(arg);
                    let target_ty =
                        ty_to_string_after_resolution(cast.target_ty, &self.resolve_map, self.tcx);
                    if matches!(cast.extern_ty.kind(), ty::TyKind::RawPtr(..))
                        && matches!(cast.target_ty.kind(), ty::TyKind::RawPtr(..))
                        && let Some(hir_arg) = self.ast_to_hir.get_expr(arg.id, self.tcx)
                        && matches!(
                            self.tcx
                                .typeck(hir_arg.hir_id.owner)
                                .expr_ty(hir_arg)
                                .kind(),
                            ty::TyKind::Ref(..)
                        )
                    {
                        let extern_ty = ty_to_string_after_resolution(
                            cast.extern_ty,
                            &self.resolve_map,
                            self.tcx,
                        );
                        *arg = P(expr!("({}) as {} as {}", arg_str, extern_ty, target_ty));
                    } else {
                        *arg = P(expr!("({}) as {}", arg_str, target_ty));
                    }
                }
            }
            if let Some(result) = casts.result {
                expr.kind = ast::ExprKind::Cast(P(expr.clone()), P(utils::ty!("{result}")));
            }
        }
    }

    fn visit_pat(&mut self, pat: &mut ast::Pat) {
        if matches!(pat.kind, ast::PatKind::Ident(_, _, None))
            && let Some(hir_pat) = self.ast_to_hir.get_pat(pat.id, self.tcx)
            && let hir::PatKind::Expr(hir::PatExpr {
                kind: hir::PatExprKind::Path(hir::QPath::Resolved(_, path)),
                ..
            }) = hir_pat.kind
            && let Res::Def(DefKind::Const, def_id) = path.res
            && let Some(def_id) = def_id.as_local()
            && let Some(resolved) = self.resolve_map.get(&def_id)
        {
            pat.kind =
                ast::PatKind::Path(None, path!("crate::{}", self.tcx.def_path_str(*resolved)));
            self.updated = true;
        } else {
            mut_visit::walk_pat(self, pat);
        }
    }

    fn visit_pat_field(&mut self, field: &mut ast::PatField) {
        mut_visit::walk_pat_field(self, field);
        if field.is_shorthand && matches!(field.pat.kind, ast::PatKind::Path(..)) {
            field.is_shorthand = false;
        }
    }

    fn visit_path(&mut self, path: &mut ast::Path) {
        if let Some(res) = self.ast_to_hir.path_span_to_res.get(&path.span)
            && let Res::Def(_, def_id) = *res
            && let Some(def_id) = def_id.as_local()
            && let Some(resolved) = self.resolve_map.get(&def_id)
        {
            self.updated = true;
            let name = utils::ir::def_id_to_symbol(*resolved, self.tcx).unwrap();
            if is_unnamed(name.as_str()) {
                *path = path!("crate::{}", self.tcx.def_path_str(*resolved));
            } else {
                path.segments.last_mut().unwrap().ident.name = name;
                self.used_stack.last_mut().unwrap().insert(*resolved);
            }
        }

        walk_path(self, path);
    }
}

fn walk_path<T: mut_visit::MutVisitor>(
    vis: &mut T,
    ast::Path {
        segments,
        span,
        tokens: _,
    }: &mut ast::Path,
) {
    for segment in segments {
        vis.visit_path_segment(segment);
    }
    vis.visit_span(span);
}

struct HirVisitor<'tcx> {
    tcx: TyCtxt<'tcx>,
    data: HirData,
}

impl<'tcx> HirVisitor<'tcx> {
    #[inline]
    fn new(tcx: TyCtxt<'tcx>) -> Self {
        Self {
            tcx,
            data: HirData::default(),
        }
    }
}

#[derive(Default)]
struct HirData {
    fns: Vec<LocalDefId>,
    consts: Vec<LocalDefId>,
    statics: Vec<LocalDefId>,
    adts: Vec<LocalDefId>,
    tys: Vec<LocalDefId>,
    foreign_fns: Vec<LocalDefId>,
    foreign_statics: Vec<LocalDefId>,
    foreign_tys: Vec<LocalDefId>,
}

impl<'tcx> intravisit::Visitor<'tcx> for HirVisitor<'tcx> {
    type NestedFilter = nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_item(&mut self, item: &'tcx hir::Item<'tcx>) -> Self::Result {
        let vec = match item.kind {
            hir::ItemKind::Fn { .. } => Some(&mut self.data.fns),
            hir::ItemKind::Const(..) => Some(&mut self.data.consts),
            hir::ItemKind::Static(..) => Some(&mut self.data.statics),
            hir::ItemKind::Struct(..) | hir::ItemKind::Union(..) => Some(&mut self.data.adts),
            hir::ItemKind::TyAlias(..) => Some(&mut self.data.tys),
            _ => None,
        };
        let def_id = item.owner_id.def_id;
        if let Some(vec) = vec
            && self.tcx.visibility(def_id).is_public()
        {
            vec.push(def_id);
        }

        intravisit::walk_item(self, item)
    }

    fn visit_foreign_item(&mut self, item: &'tcx hir::ForeignItem<'tcx>) -> Self::Result {
        let def_id = item.owner_id.def_id;
        match item.kind {
            hir::ForeignItemKind::Fn(_, _, _) => {
                self.data.foreign_fns.push(def_id);
            }
            hir::ForeignItemKind::Static(_, _, _) => {
                self.data.foreign_statics.push(def_id);
            }
            hir::ForeignItemKind::Type => {
                self.data.foreign_tys.push(def_id);
            }
        }

        intravisit::walk_foreign_item(self, item)
    }
}

#[derive(Default)]
struct AdtVisitor {
    adts: FxHashSet<LocalDefId>,
}

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for AdtVisitor {
    fn visit_ty(&mut self, t: ty::Ty<'tcx>) -> Self::Result {
        if let ty::TyKind::Adt(adt_def, _) = t.kind()
            && let Some(def_id) = adt_def.did().as_local()
        {
            self.adts.insert(def_id);
        }
        t.super_visit_with(self)
    }
}

#[cfg(test)]
mod tests;
