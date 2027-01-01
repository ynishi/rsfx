use std::env;
use std::fs;
use std::io::{self, Read};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};

use crate::app::port::SourceStore;

pub struct FsStore;

/// Reads a diff from a file, or from the standard input if the path is `-`. It may contain files that
/// are not UTF-8; an `.rsfx` file always is.
pub fn read_diff(path: &Path) -> Result<String> {
    let bytes = if path == Path::new("-") {
        let mut bytes = Vec::new();
        let read = io::stdin().read_to_end(&mut bytes);
        read.context("failed to read the diff from the standard input")?;
        bytes
    } else {
        fs::read(path).with_context(|| format!("failed to read {}", path.display()))?
    };
    Ok(String::from_utf8_lossy(&bytes).into_owned())
}

impl SourceStore for FsStore {
    fn read_source(&self, path: &Path) -> Result<String> {
        fs::read_to_string(path).with_context(|| format!("failed to read {}", path.display()))
    }

    fn write_generated(&self, path: &Path, content: &str) -> Result<()> {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent)
                .with_context(|| format!("failed to create {}", parent.display()))?;
        }
        fs::write(path, content).with_context(|| format!("failed to write {}", path.display()))
    }

    fn write_source(&self, path: &Path, content: &str) -> Result<()> {
        fs::write(path, content).with_context(|| format!("failed to write {}", path.display()))
    }

    fn current_dir(&self) -> Result<PathBuf> {
        env::current_dir().context("failed to determine the current directory")
    }

    fn is_file(&self, path: &Path) -> bool {
        path.is_file()
    }
}
