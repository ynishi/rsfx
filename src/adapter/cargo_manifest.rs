//! Generates, from the manifest of a package, the manifest with which `cargo` compiles a generated
//! file.
//!
//! ```text
//! member's Cargo.toml ---- [dependencies], [dev-dependencies], [features] --+
//!      | its workspace                                                      v
//! root's Cargo.toml ------ the inherited [workspace.dependencies] ----> generated manifest
//! ```
//!
//! An inherited entry stays inherited (`workspace = true`), and the workspace entry that it inherits
//! is copied into the generated manifest: merging the two is left to `cargo`, whose rules differ by
//! edition and version. Only a relative `path` is changed, because the generated manifest is in
//! another directory.
//!
//! `[patch]`, `[replace]` and the dependencies of a `[target.'cfg(..)']` are not copied.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, anyhow, bail};
use toml::{Table, Value};

use crate::domain::cfg_ways::Package;

/// The name of the target that compiles the generated file.
pub const UNIT: &str = "rsfx_unit";

/// The edition of the Rust that rsfx generates.
const EDITION: &str = "2024";

/// What a generated file is compiled as.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Unit {
    Lib,
    Bin,
    /// A program that also gets the `[dev-dependencies]`: it is built as a `cargo` example, which
    /// has them.
    Test,
}

/// The manifest for a generated file.
#[derive(Debug)]
pub struct UnitManifest {
    pub text: String,
    /// The path of the `Cargo.lock` of the package, which may not exist: next to the manifest of its
    /// workspace, or next to its own.
    pub lock_file: PathBuf,
}

/// A parsed manifest, with its absolute path.
#[derive(Debug, Clone)]
struct Manifest {
    path: PathBuf,
    table: Table,
}

impl UnitManifest {
    /// `manifest` is the package's, `rust_file` the generated file; both are absolute.
    pub fn new(manifest: &Path, rust_file: &Path, unit: Unit) -> Result<Self> {
        let member = Manifest::read(manifest)?;
        let root = member.workspace_root()?;
        let edition = member.edition(root.as_ref())?;

        let mut sections = vec![("dependencies", member.dependencies("dependencies")?)];
        if unit == Unit::Test {
            let dev = member.dependencies("dev-dependencies")?;
            sections.push(("dev-dependencies", dev));
        }
        let mut inherited = Table::new();
        for (name, _) in sections.iter().flat_map(|(_, entries)| entries.iter()) {
            let inherits = sections
                .iter()
                .any(|(_, entries)| entries.get(name).is_some_and(is_inherited));
            if inherits && !inherited.contains_key(name) {
                inherited.insert(name.clone(), member.inherited(name, root.as_ref())?);
            }
        }

        let mut package = Table::new();
        package.insert("name".into(), UNIT.into());
        package.insert("version".into(), "0.1.0".into());
        package.insert("edition".into(), edition.as_str().into());

        let mut workspace = Table::new();
        workspace.insert("resolver".into(), "3".into());
        workspace.insert("dependencies".into(), inherited.into());

        let mut target = Table::new();
        let file = rust_file
            .to_str()
            .ok_or_else(|| anyhow!("{} is not valid UTF-8", rust_file.display()))?;
        target.insert("name".into(), UNIT.into());
        target.insert("path".into(), file.into());
        // The edition of the package determines how `cargo` reads its dependencies; the generated
        // Rust has its own edition. `cargo` warns about the target key, so it is set only if the two
        // differ.
        if edition != EDITION {
            target.insert("edition".into(), EDITION.into());
        }

        let mut generated = Table::new();
        generated.insert("package".into(), package.into());
        generated.insert("workspace".into(), workspace.into());
        match unit {
            Unit::Lib => generated.insert("lib".into(), target.into()),
            Unit::Bin => generated.insert("bin".into(), Value::Array(vec![target.into()])),
            Unit::Test => generated.insert("example".into(), Value::Array(vec![target.into()])),
        };
        for (section, entries) in sections {
            generated.insert(section.into(), entries.into());
        }
        // The features that `#[cfg(feature = "..")]` refers to, including the default ones.
        generated.insert("features".into(), member.section("features")?.into());

        let text = toml::to_string(&generated).context("failed to write the generated manifest")?;
        let lock_file = root.as_ref().unwrap_or(&member).dir()?.join("Cargo.lock");
        Ok(Self { text, lock_file })
    }
}

/// The information that the manifest of a package gives about a program in it.
pub fn package(manifest: &Path) -> Result<Package> {
    let manifest = Manifest::read(manifest)?;
    let mut implies = manifest.implied()?;
    // Close the relation transitively: an enabled feature may enable others.
    loop {
        let known = implies.clone();
        for all in implies.values_mut() {
            let further = all.iter().filter_map(|one| known.get(one));
            let further: BTreeSet<String> = further.flatten().cloned().collect();
            all.extend(further);
        }
        if implies == known {
            break;
        }
    }
    Ok(Package {
        implies,
        crates: Some(manifest.crates()?),
    })
}

impl Manifest {
    /// The features that each feature enables directly. `x/y`, where `x` is an optional dependency,
    /// also enables the feature `x` if there is one: a declared one, or the implicit one that
    /// `cargo` creates for a dependency that no feature names as `dep:x`. `x?/y` and `dep:x` do not.
    fn implied(&self) -> Result<BTreeMap<String, BTreeSet<String>>> {
        let dependencies = self.section("dependencies")?;
        let is_optional = |name: &str| {
            let entry = dependencies.get(name);
            entry.and_then(|entry| entry.get("optional")?.as_bool()) == Some(true)
        };
        let features = self.section("features")?;
        let mut values = features.values().filter_map(Value::as_array).flatten();
        let named: BTreeSet<&str> = values
            .by_ref()
            .filter_map(|one| one.as_str()?.strip_prefix("dep:"))
            .collect();
        let is_feature = |name: &str| features.contains_key(name) || !named.contains(name);
        let enabled = |value: &str| match value.split_once('/') {
            Some((name, _)) => (is_optional(name) && is_feature(name)).then(|| name.to_string()),
            None => (!value.starts_with("dep:")).then(|| value.to_string()),
        };
        let implied = features.iter().map(|(name, all)| {
            let all = all.as_array().into_iter().flatten();
            let all = all.filter_map(Value::as_str).filter_map(enabled);
            (name.clone(), all.collect())
        });
        Ok(implied.collect())
    }

    /// The names by which the code of the package refers to other crates, and the name of its own
    /// library.
    fn crates(&self) -> Result<BTreeSet<String>> {
        let mut names = BTreeSet::new();
        let targets = self.section("target")?;
        let of_targets = targets.values().filter_map(Value::as_table);
        for table in std::iter::once(&self.table).chain(of_targets) {
            for section in ["dependencies", "dev-dependencies"] {
                let entries = table.get(section).and_then(Value::as_table);
                names.extend(entries.into_iter().flat_map(Table::keys).cloned());
            }
        }
        let library = self.table.get("lib").and_then(|lib| lib.get("name"));
        let own = library.or_else(|| self.package("name"));
        names.extend(own.and_then(Value::as_str).map(str::to_string));
        Ok(names.iter().map(|name| name.replace('-', "_")).collect())
    }

    fn read(path: &Path) -> Result<Self> {
        let text = fs::read_to_string(path)
            .with_context(|| format!("failed to read {}", path.display()))?;
        let table = text
            .parse::<Table>()
            .with_context(|| format!("failed to parse {}", path.display()))?;
        Ok(Self {
            path: path.to_path_buf(),
            table,
        })
    }

    fn dir(&self) -> Result<&Path> {
        self.path
            .parent()
            .ok_or_else(|| anyhow!("{} has no parent directory", self.path.display()))
    }

    fn package(&self, key: &str) -> Option<&Value> {
        self.table.get("package")?.get(key)
    }

    fn workspace(&self) -> Option<&Table> {
        self.table.get("workspace")?.as_table()
    }

    /// The manifest of the workspace of the package, found as `cargo` finds it: its own, the one
    /// that `package.workspace` names, or the nearest one in a parent directory that does not
    /// exclude it. `None`: it is in no workspace.
    fn workspace_root(&self) -> Result<Option<Self>> {
        if self.workspace().is_some() {
            return Ok(Some(self.clone()));
        }
        if let Some(root) = self.named_root()? {
            return Ok(Some(root));
        }
        for dir in self.dir()?.ancestors().skip(1) {
            let path = dir.join("Cargo.toml");
            if !path.is_file() {
                continue;
            }
            let above = Self::read(&path)?;
            if let Some(workspace) = above.workspace() {
                if !excludes(workspace, dir, &self.path) {
                    return Ok(Some(above));
                }
            } else if let Some(root) = above.named_root()? {
                return Ok(Some(root));
            }
        }
        Ok(None)
    }

    /// The manifest that `package.workspace` names.
    fn named_root(&self) -> Result<Option<Self>> {
        let Some(named) = self.package("workspace").and_then(Value::as_str) else {
            return Ok(None);
        };
        let path = self.dir()?.join(named).join("Cargo.toml");
        let path = fs::canonicalize(&path).with_context(|| {
            format!(
                "failed to resolve {}, which `package.workspace` of {} names",
                path.display(),
                self.path.display()
            )
        })?;
        Self::read(&path).map(Some)
    }

    /// The edition whose rules `cargo` applies to the dependencies of the package.
    fn edition(&self, root: Option<&Self>) -> Result<String> {
        if !self.table.contains_key("package") {
            return Ok(EDITION.to_string());
        }
        let value = match self.package("edition") {
            None => return Ok("2015".to_string()),
            Some(own) if is_inherited(own) => self.of_workspace("package", "edition", root)?,
            Some(own) => own,
        };
        let edition = value.as_str().map(str::to_string);
        edition.ok_or_else(|| {
            anyhow!(
                "`package.edition` of {} is not a valid edition",
                self.path.display()
            )
        })
    }

    fn section(&self, name: &str) -> Result<Table> {
        match self.table.get(name) {
            None => Ok(Table::new()),
            Some(Value::Table(entries)) => Ok(entries.clone()),
            Some(_) => bail!("`{name}` of {} is not a table", self.path.display()),
        }
    }

    fn dependencies(&self, section: &str) -> Result<Table> {
        let mut entries = self.section(section)?;
        for (_, entry) in entries.iter_mut() {
            make_path_absolute(entry, self.dir()?);
        }
        Ok(entries)
    }

    /// The entry of the workspace that the dependency `name` inherits.
    fn inherited(&self, name: &str, root: Option<&Self>) -> Result<Value> {
        let mut entry = self.of_workspace("dependencies", name, root)?.clone();
        if let Some(root) = root {
            make_path_absolute(&mut entry, root.dir()?);
        }
        Ok(entry)
    }

    /// The value of `key` in `[workspace.<section>]`, which this manifest inherits.
    fn of_workspace<'a>(
        &self,
        section: &str,
        key: &str,
        root: Option<&'a Self>,
    ) -> Result<&'a Value> {
        let own = self.path.display();
        let Some(root) = root else {
            bail!("`{key}` in {own} is inherited from a workspace, but the package is in none");
        };
        let found = root
            .workspace()
            .and_then(|workspace| workspace.get(section))
            .and_then(|entries| entries.get(key));
        found.ok_or_else(|| {
            anyhow!(
                "`{key}` in {own} is inherited from its workspace, but `[workspace.{section}]` in {} has no `{key}`",
                root.path.display()
            )
        })
    }
}

/// `{ workspace = true, .. }`
fn is_inherited(entry: &Value) -> bool {
    entry.get("workspace").and_then(Value::as_bool) == Some(true)
}

/// Make the `path` of a dependency absolute; it is relative to the manifest it is written in.
fn make_path_absolute(entry: &mut Value, dir: &Path) {
    let Some(Value::String(path)) = entry.get_mut("path") else {
        return;
    };
    if let Some(absolute) = dir.join(&path).to_str() {
        *path = absolute.to_string();
    }
}

/// Whether the workspace in `dir` excludes a manifest. A path listed in `members` is included, even
/// below an excluded directory.
fn excludes(workspace: &Table, dir: &Path, manifest: &Path) -> bool {
    let names = |key: &str| {
        let paths = workspace.get(key).and_then(Value::as_array);
        paths
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
            .any(|path| manifest.starts_with(dir.join(path)))
    };
    names("exclude") && !names("members")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Writes some manifests, and generates the one for a file of the first.
    fn generate(name: &str, unit: Unit, files: &[(&str, &str)]) -> (PathBuf, Result<UnitManifest>) {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("target/rsfx-test-cargo-manifest")
            .join(name);
        for (file, text) in files {
            let path = dir.join(file);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        }
        let dir = fs::canonicalize(dir).unwrap();
        let manifest = UnitManifest::new(&dir.join(files[0].0), Path::new("/unit.rs"), unit);
        (dir, manifest)
    }

    fn table(manifest: Result<UnitManifest>) -> Table {
        manifest.unwrap().text.parse().unwrap()
    }

    #[test]
    fn copies_only_the_inherited_entries() {
        let member = "[package]\nname = \"core\"\nedition.workspace = true\n\
             [dependencies]\npinned = { workspace = true, features = [\"b\"], optional = true }\n\
             near = { path = \"../near\" }\npathdiff = \"0.2\"\n[dependencies.long]\nversion = \"1\"\n\
             [dev-dependencies]\nhelper.workspace = true\n";
        let root = "[workspace]\nmembers = [\"core\"]\n[workspace.package]\nedition = \"2021\"\n\
             [workspace.dependencies]\nunused = \"1\"\nhelper = { path = \"helper\" }\n\
             pinned = { git = \"https://example.invalid/p\", rev = \"abc\", package = \"other\", default-features = false, features = [\"a\"] }\n";
        let files = [("core/Cargo.toml", member), ("Cargo.toml", root)];

        let (dir, check) = generate("inherited", Unit::Lib, &files);
        let check = table(check);
        let shared = check["workspace"]["dependencies"].as_table().unwrap();
        assert_eq!(shared.keys().collect::<Vec<_>>(), ["pinned"]);
        assert_eq!(shared["pinned"]["rev"].as_str(), Some("abc"));
        assert_eq!(shared["pinned"]["package"].as_str(), Some("other"));
        assert_eq!(shared["pinned"]["default-features"].as_bool(), Some(false));
        let own = &check["dependencies"];
        assert_eq!(own["pinned"]["workspace"].as_bool(), Some(true));
        assert_eq!(own["pinned"]["optional"].as_bool(), Some(true));
        assert_eq!(own["pathdiff"].as_str(), Some("0.2"));
        assert_eq!(own["long"]["version"].as_str(), Some("1"));
        let near = Path::new(own["near"]["path"].as_str().unwrap());
        assert_eq!(near, dir.join("core/../near"));
        assert_eq!(check["package"]["edition"].as_str(), Some("2021"));
        assert_eq!(check["lib"]["edition"].as_str(), Some("2024"));
        assert!(!check.contains_key("dev-dependencies"));

        let (dir, test) = generate("inherited", Unit::Test, &files);
        let test = table(test);
        let helper = &test["workspace"]["dependencies"]["helper"]["path"];
        assert_eq!(helper.as_str(), dir.join("helper").to_str());
        assert!(test["dev-dependencies"].get("helper").is_some());
        assert_eq!(test["example"][0]["name"].as_str(), Some(UNIT));
    }

    #[test]
    fn finds_the_workspace_as_cargo_does() {
        let member =
            "[package]\nname = \"m\"\nedition = \"2024\"\n[dependencies]\na.workspace = true\n";
        let root = "[workspace]\n[workspace.dependencies]\na = \"1\"\n";
        let excluding = "[workspace]\nexclude = [\"in\"]\n";
        let elsewhere = format!("{member}\n[package.metadata]\n")
            .replace("name = \"m\"", "name = \"m\"\nworkspace = \"../root\"");
        for (name, files, found) in [
            (
                "above",
                vec![("in/m/Cargo.toml", member), ("Cargo.toml", root)],
                "Cargo.lock",
            ),
            (
                "named",
                vec![
                    ("m/Cargo.toml", elsewhere.as_str()),
                    ("root/Cargo.toml", root),
                ],
                "root/Cargo.lock",
            ),
            (
                "excluded",
                vec![
                    ("low/in/m/Cargo.toml", member),
                    ("low/Cargo.toml", excluding),
                    ("Cargo.toml", root),
                ],
                "Cargo.lock",
            ),
            (
                "included",
                vec![
                    ("in/m/Cargo.toml", member),
                    (
                        "Cargo.toml",
                        "[workspace]\nexclude = [\"in\"]\nmembers = [\"in/m\"]\n[workspace.dependencies]\na = \"1\"\n",
                    ),
                ],
                "Cargo.lock",
            ),
        ] {
            let (dir, manifest) = generate(&format!("root-{name}"), Unit::Bin, &files);
            assert_eq!(manifest.unwrap().lock_file, dir.join(found), "{name}");
        }
    }

    #[test]
    fn reports_a_key_that_the_workspace_lacks() {
        let head = "[package]\nname = \"m\"\n";
        let entry = format!("{head}edition = \"2024\"\n[dependencies]\nabsent.workspace = true\n");
        let edition = format!("{head}edition.workspace = true\n");
        // Nothing above the outer manifest is read.
        let none = "[workspace]\nexclude = [\"m\"]\n";
        for (name, member, key) in [
            ("entry", &entry, "absent"),
            ("edition", &edition, "edition"),
        ] {
            let files = [
                ("m/Cargo.toml", member.as_str()),
                ("Cargo.toml", "[workspace]\n"),
            ];
            let (dir, manifest) = generate(&format!("missing-{name}"), Unit::Lib, &files);
            let message = manifest.unwrap_err().to_string();
            let root = dir.join("Cargo.toml").display().to_string();
            assert!(
                message.contains(&format!("`{key}`")) && message.contains(&root),
                "{message}"
            );
        }
        for (name, member) in [("entry", &entry), ("edition", &edition)] {
            // This repository's own manifest is above, and is not a workspace.
            let files = [("m/Cargo.toml", member.as_str()), ("Cargo.toml", none)];
            let (dir, manifest) = generate(&format!("alone-{name}"), Unit::Lib, &files);
            let message = manifest.unwrap_err().to_string();
            let own = dir.join("m/Cargo.toml").display().to_string();
            assert!(
                message.contains(&own) && message.contains("is in none"),
                "{message}"
            );
        }
    }

    #[test]
    fn reads_the_features_and_crate_names_of_a_package() {
        // As `cargo rustc --features .. -- --print cfg` reports them.
        let text = "[package]\nname = \"my-app\"\n[dependencies]\nserde_json = \"1\"\nlog-more = { version = \"1\", optional = true }\n\
             shown = { version = \"1\", optional = true }\nplain = { version = \"1\", optional = true }\n\
             [target.'cfg(unix)'.dependencies]\nlibc = \"1\"\n[dev-dependencies]\ninsta = \"1\"\n\
             [features]\na = [\"b\"]\nb = [\"c\", \"dep:log-more\"]\nc = [\"serde_json/std\"]\nd = [\"log-more/std\"]\ne = [\"log-more?/std\"]\n\
             f = [\"shown/std\"]\nshown = [\"dep:shown\", \"c\"]\ng = [\"plain/std\"]\n";
        let (dir, _) = generate("package", Unit::Lib, &[("Cargo.toml", text)]);
        let read = package(&dir.join("Cargo.toml")).unwrap();
        let of = |name: &str| {
            read.implies[name]
                .iter()
                .map(String::as_str)
                .collect::<Vec<_>>()
        };
        assert_eq!(of("a"), ["b", "c"]);
        assert_eq!(of("b"), ["c"]);
        // A dependency named as `dep:` has no implicit feature.
        assert!(of("c").is_empty() && of("d").is_empty() && of("e").is_empty());
        assert_eq!(of("f"), ["c", "shown"]);
        assert_eq!(of("g"), ["plain"]);
        let crates = read.crates.unwrap();
        let crates: Vec<&str> = crates.iter().map(String::as_str).collect();
        assert_eq!(
            crates,
            [
                "insta",
                "libc",
                "log_more",
                "my_app",
                "plain",
                "serde_json",
                "shown"
            ]
        );
    }
}
