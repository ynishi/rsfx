//! The TOML file of `rsfx mutate --mutants`, as it is written; `mutants_of` checks its contents.

use std::path::Path;

use anyhow::Result;
use serde::Deserialize;

use crate::domain::mutants::{DetectedBy, EquivalentMutant, Replacement, UserMutant, UserMutants};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct MutantsToml {
    #[serde(default)]
    mutant: Vec<MutantToml>,
    #[serde(default)]
    equivalent: Vec<EquivalentToml>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct MutantToml {
    name: String,
    file: String,
    replace: String,
    with: String,
    #[serde(default)]
    detected_by: DetectedByToml,
}

#[derive(Default, Deserialize)]
#[serde(rename_all = "lowercase")]
enum DetectedByToml {
    #[default]
    Test,
    Check,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct EquivalentToml {
    file: String,
    replace: String,
    with: String,
    reason: String,
}

/// Reads the text of the file. Its paths are relative to `dir`, the directory of the program.
pub fn read(text: &str, dir: &Path) -> Result<UserMutants> {
    let written: MutantsToml = toml::from_str(text)?;
    let replacement = |file: String, replace: String, with: String| Replacement {
        file: dir.join(file).display().to_string(),
        replace,
        with,
    };
    let mutants = written.mutant.into_iter().map(|one| UserMutant {
        name: one.name,
        detected_by: match one.detected_by {
            DetectedByToml::Test => DetectedBy::Test,
            DetectedByToml::Check => DetectedBy::Check,
        },
        replacement: replacement(one.file, one.replace, one.with),
    });
    let equivalents = written.equivalent.into_iter().map(|one| EquivalentMutant {
        reason: one.reason,
        replacement: replacement(one.file, one.replace, one.with),
    });
    Ok(UserMutants {
        mutants: mutants.collect(),
        equivalents: equivalents.collect(),
    })
}
