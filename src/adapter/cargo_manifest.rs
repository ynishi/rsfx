//! The manifest that `cargo` compiles a generated file with, made from the one of a package.
//!
//! ```text
//! member's Cargo.toml ---- [dependencies], [dev-dependencies], [features] --+
//!      | its workspace                                                      v
//! root's Cargo.toml ------ the inherited [workspace.dependencies] ----> generated manifest
//! ```
//!
//! An inherited entry stays one (`workspace = true`), and what it inherits is copied beside it:
//! how the two are put together is up to `cargo`, whose rules differ by edition and version. Only
//! a relative `path` is changed, for the generated manifest stands elsewhere.
//!
//! `[patch]`, `[replace]` and the dependencies of a `[target.'cfg(..)']` are not copied.

use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, anyhow, bail};
use toml::{Table, Value};

/// The name of the target that the generated file is.
pub const UNIT: &str = "rsfx_unit";

/// The edition of the Rust that rsfx generates.
const EDITION: &str = "2024";

/// What a generated file is compiled as.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Unit {
    Lib,
    Bin,
    /// A program with the `[dev-dependencies]`, too: for `cargo` it is an example, which has them.
    Test,
}

/// The manifest for a generated file.
#[derive(Debug)]
pub struct UnitManifest {
    pub text: String,
    /// Where the `Cargo.lock` of the package is, if it has one: beside the manifest of its
    /// workspace, or beside its own.
    pub lock_file: PathBuf,
}

/// A manifest that was read, by its absolute path.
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
            .ok_or_else(|| anyhow!("{} is no UTF-8", rust_file.display()))?;
        target.insert("name".into(), UNIT.into());
        target.insert("path".into(), file.into());
        // The edition of the package says how `cargo` reads its dependencies; the generated Rust
        // has its own. `cargo` warns of the key, so it is there only if they differ.
        if edition != EDITION {
            target.insert("edition".into(), EDITION.into());
        }

        let mut made = Table::new();
        made.insert("package".into(), package.into());
        made.insert("workspace".into(), workspace.into());
        match unit {
            Unit::Lib => made.insert("lib".into(), target.into()),
            Unit::Bin => made.insert("bin".into(), Value::Array(vec![target.into()])),
            Unit::Test => made.insert("example".into(), Value::Array(vec![target.into()])),
        };
        for (section, entries) in sections {
            made.insert(section.into(), entries.into());
        }
        // What a `#[cfg(feature = "..")]` asks for, with the ones that are on by default.
        made.insert("features".into(), member.section("features")?.into());

        let text = toml::to_string(&made).context("failed to write the generated manifest")?;
        let lock_file = root.as_ref().unwrap_or(&member).dir()?.join("Cargo.lock");
        Ok(Self { text, lock_file })
    }
}

impl Manifest {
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

    /// The manifest of the workspace the package is in, found as `cargo` finds it: what
    /// `package.workspace` names, its own, or the nearest one above that does not exclude it.
    /// `None`: it is in no workspace.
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

    /// The edition whose rules `cargo` reads the package's dependencies by.
    fn edition(&self, root: Option<&Self>) -> Result<String> {
        if !self.table.contains_key("package") {
            return Ok(EDITION.to_string());
        }
        let said = match self.package("edition") {
            None => return Ok("2015".to_string()),
            Some(own) if is_inherited(own) => self.of_workspace("package", "edition", root)?,
            Some(own) => own,
        };
        let edition = said.as_str().map(str::to_string);
        edition.ok_or_else(|| anyhow!("`package.edition` of {} is no edition", self.path.display()))
    }

    fn section(&self, name: &str) -> Result<Table> {
        match self.table.get(name) {
            None => Ok(Table::new()),
            Some(Value::Table(entries)) => Ok(entries.clone()),
            Some(_) => bail!("`{name}` of {} is no table", self.path.display()),
        }
    }

    fn dependencies(&self, section: &str) -> Result<Table> {
        let mut entries = self.section(section)?;
        for (_, entry) in entries.iter_mut() {
            anchor(entry, self.dir()?);
        }
        Ok(entries)
    }

    /// The entry of the workspace that the dependency `name` inherits.
    fn inherited(&self, name: &str, root: Option<&Self>) -> Result<Value> {
        let mut entry = self.of_workspace("dependencies", name, root)?.clone();
        if let Some(root) = root {
            anchor(&mut entry, root.dir()?);
        }
        Ok(entry)
    }

    /// What `[workspace.<section>]` says of `key`, which this manifest inherits.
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
fn anchor(entry: &mut Value, dir: &Path) {
    let Some(Value::String(path)) = entry.get_mut("path") else {
        return;
    };
    if let Some(absolute) = dir.join(&path).to_str() {
        *path = absolute.to_string();
    }
}

/// Whether the workspace in `dir` leaves a manifest out. What `members` names by its path is in,
/// also below something excluded.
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

    /// Write some manifests, and make the one for a file of the first.
    fn made(name: &str, unit: Unit, files: &[(&str, &str)]) -> (PathBuf, Result<UnitManifest>) {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("target/rsfx-test-cargo-manifest")
            .join(name);
        for (file, text) in files {
            let path = dir.join(file);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        }
        let dir = fs::canonicalize(dir).unwrap();
        let made = UnitManifest::new(&dir.join(files[0].0), Path::new("/unit.rs"), unit);
        (dir, made)
    }

    fn table(made: Result<UnitManifest>) -> Table {
        made.unwrap().text.parse().unwrap()
    }

    #[test]
    fn copies_what_is_inherited_and_no_more() {
        let member = "[package]\nname = \"core\"\nedition.workspace = true\n\
             [dependencies]\npinned = { workspace = true, features = [\"b\"], optional = true }\n\
             near = { path = \"../near\" }\npathdiff = \"0.2\"\n[dependencies.long]\nversion = \"1\"\n\
             [dev-dependencies]\nhelper.workspace = true\n";
        let root = "[workspace]\nmembers = [\"core\"]\n[workspace.package]\nedition = \"2021\"\n\
             [workspace.dependencies]\nunused = \"1\"\nhelper = { path = \"helper\" }\n\
             pinned = { git = \"https://example.invalid/p\", rev = \"abc\", package = \"other\", default-features = false, features = [\"a\"] }\n";
        let files = [("core/Cargo.toml", member), ("Cargo.toml", root)];

        let (dir, check) = made("inherited", Unit::Lib, &files);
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

        let (dir, test) = made("inherited", Unit::Test, &files);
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
            let (dir, made) = made(&format!("root-{name}"), Unit::Bin, &files);
            assert_eq!(made.unwrap().lock_file, dir.join(found), "{name}");
        }
    }

    #[test]
    fn names_what_the_workspace_does_not_have() {
        let head = "[package]\nname = \"m\"\n";
        let entry = format!("{head}edition = \"2024\"\n[dependencies]\nabsent.workspace = true\n");
        let edition = format!("{head}edition.workspace = true\n");
        // Of the outer one nothing above is read.
        let none = "[workspace]\nexclude = [\"m\"]\n";
        for (name, member, key) in [
            ("entry", &entry, "absent"),
            ("edition", &edition, "edition"),
        ] {
            let files = [
                ("m/Cargo.toml", member.as_str()),
                ("Cargo.toml", "[workspace]\n"),
            ];
            let (dir, made) = made(&format!("missing-{name}"), Unit::Lib, &files);
            let said = made.unwrap_err().to_string();
            let root = dir.join("Cargo.toml").display().to_string();
            assert!(
                said.contains(&format!("`{key}`")) && said.contains(&root),
                "{said}"
            );
        }
        for (name, member) in [("entry", &entry), ("edition", &edition)] {
            // This repository's own manifest is above, and is no workspace.
            let files = [("m/Cargo.toml", member.as_str()), ("Cargo.toml", none)];
            let (dir, made) = made(&format!("alone-{name}"), Unit::Lib, &files);
            let said = made.unwrap_err().to_string();
            let own = dir.join("m/Cargo.toml").display().to_string();
            assert!(said.contains(&own) && said.contains("is in none"), "{said}");
        }
    }
}
