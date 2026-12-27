use std::fs;
use std::path::Path;

use anyhow::{Context, Result};

use crate::app::port::SourceStore;

pub struct FsStore;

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
}
