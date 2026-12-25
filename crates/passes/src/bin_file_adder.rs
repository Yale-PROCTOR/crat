use std::{
    collections::{BTreeMap, BTreeSet},
    fs::{self, File},
    io::Write as _,
    path::Path,
};

use rustc_hir as hir;
use rustc_hir::intravisit;
use rustc_middle::{hir::nested_filter, ty::TyCtxt};
use rustc_span::def_id::LocalDefId;
use serde::Deserialize;
use toml_edit::{DocumentMut, Table};

#[derive(Debug, Default, Deserialize)]
pub struct Config {
    #[serde(default)]
    pub ignores: Vec<String>,
    pub name: Option<String>,
    #[serde(default)]
    pub targets: BTreeMap<String, Vec<String>>,
}

fn binary_names(config: &Config, mains: &[String]) -> Vec<String> {
    if config.targets.is_empty() {
        if let Some(name) = &config.name
            && mains.len() == 1
        {
            return vec![name.clone()];
        }
        return mains
            .iter()
            .map(|main| main.replace("::", "_").replace("r#", ""))
            .collect();
    }

    let mut matched = BTreeSet::new();
    let mut names = Vec::new();
    for main in mains {
        let module = main.strip_suffix("::main").unwrap().replace("r#", "");
        let mut owners = config
            .targets
            .iter()
            .filter(|(_, modules)| modules.contains(&module));
        let Some((name, _)) = owners.next() else {
            panic!("no executable target owns {main}");
        };
        assert!(
            owners.next().is_none(),
            "multiple executable targets own {main}"
        );
        assert!(matched.insert(name), "multiple main functions for {name}");
        names.push(name.clone());
    }
    for name in config.targets.keys() {
        assert!(matched.contains(name), "no main function for {name}");
    }
    names
}

pub fn add_bin_files(dir: &Path, config: &Config, tcx: TyCtxt<'_>) {
    let mut visitor = HirVisitor {
        tcx,
        data: HirData::default(),
    };
    tcx.hir_visit_all_item_likes_in_crate(&mut visitor);

    let path = dir.join("Cargo.toml");
    let content = fs::read_to_string(&path).unwrap();
    let mut doc = content.parse::<DocumentMut>().unwrap();
    let lib = doc["lib"].as_table().unwrap();
    let crate_name = lib["name"].as_str().unwrap().to_string();
    let bins = doc["bin"]
        .or_insert(toml_edit::array())
        .as_array_of_tables_mut()
        .unwrap();

    let mains: Vec<_> = visitor
        .data
        .mains
        .into_iter()
        .map(|id| tcx.def_path_str(id))
        .filter(|main| !config.ignores.iter().any(|s| main.starts_with(s)))
        .collect();
    for (def_path_str, bin_name) in mains.iter().zip(binary_names(config, &mains)) {
        let filename = format!("{}.rs", def_path_str.replace("::", "_").replace("r#", ""));
        let path = dir.join(&filename);
        // A later repair run preserves explicit Cargo binaries through expansion.
        if let Some(existing) = bins
            .iter()
            .find(|bin| bin.get("name").and_then(|item| item.as_str()) == Some(&bin_name))
        {
            assert_eq!(
                existing.get("path").and_then(|item| item.as_str()),
                Some(filename.as_str()),
                "conflicting binary target {bin_name}"
            );
            assert!(
                path.is_file(),
                "missing source for binary target {bin_name}"
            );
            continue;
        }
        let mut file = File::create_new(path).unwrap();
        write!(file, "fn main() {{ {crate_name}::{def_path_str}(); }}").unwrap();

        let mut t = Table::new();
        t["name"] = toml_edit::value(bin_name);
        t["path"] = toml_edit::value(filename);
        bins.push(t);
    }

    fs::write(path, doc.to_string()).unwrap();
}

struct HirVisitor<'tcx> {
    tcx: TyCtxt<'tcx>,
    data: HirData,
}

#[derive(Default)]
struct HirData {
    mains: Vec<LocalDefId>,
}

impl<'tcx> intravisit::Visitor<'tcx> for HirVisitor<'tcx> {
    type NestedFilter = nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_item(&mut self, item: &'tcx hir::Item<'tcx>) -> Self::Result {
        if let hir::ItemKind::Fn { ident, .. } = item.kind
            && ident.name.as_str() == "main"
        {
            self.data.mains.push(item.owner_id.def_id);
        }

        intravisit::walk_item(self, item)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn matches_mains_by_source_module_in_any_order() {
        let config = Config {
            name: Some("time".into()),
            targets: BTreeMap::from([
                (
                    "time".into(),
                    vec!["src::src::time".into(), "src::common".into()],
                ),
                (
                    "time-aux".into(),
                    vec!["src::tests::time_aux".into(), "src::common".into()],
                ),
            ]),
            ..Config::default()
        };
        let mains = [
            "src::tests::time_aux::main".into(),
            "src::src::time::main".into(),
        ];
        assert_eq!(binary_names(&config, &mains), ["time-aux", "time"]);
    }

    #[test]
    #[should_panic(expected = "no main function for helper")]
    fn rejects_missing_entry_point() {
        let config = Config {
            targets: BTreeMap::from([("helper".into(), vec!["src::other".into()])]),
            ..Config::default()
        };
        binary_names(&config, &[]);
    }
}
