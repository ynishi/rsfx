//! Unified diffs, for `rsfx mutate --in-diff`: the lines of the files of a program that one changed.
//!
//! ```text
//!  diff --parse--> UnifiedDiff: the changes of each file, by its path in the diff
//!                    --(find the file with this path)--> file of the program
//!                    --(compare the lines)-------------> FileChanges
//! ```
//!
//! The paths of a diff are relative to a directory that `rsfx` does not know. If there is a file with
//! that path in the current directory, the path refers to it. Any other path refers to the file of the
//! program whose absolute path ends with all of its components; it is an error if several files match.
//! A file that is not part of the program is skipped.
//!
//! Invariant: every line that the diff shows of the new version is equal to that line of the file.
//! Otherwise the diff is of another version or of another file, and its line numbers would select the
//! wrong code.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::RangeInclusive;
use std::path::Path;

use anyhow::{Result, anyhow, bail};

use crate::domain::mutants::folded;

/// What a diff changed in one file. Lines are those of the new version.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FileChanges {
    /// The lines that were added or changed.
    added: BTreeSet<usize>,
    /// The lines directly after removed lines.
    after_removed: BTreeSet<usize>,
}

impl FileChanges {
    /// Whether one of these lines was added or changed.
    pub fn has_added(&self, lines: &RangeInclusive<usize>) -> bool {
        self.added.iter().any(|line| lines.contains(line))
    }

    /// Whether a line between two of these was removed or changed.
    pub fn has_removed_within(&self, lines: &RangeInclusive<usize>) -> bool {
        let mut removed = self.after_removed.iter();
        removed.any(|line| lines.contains(line) && line != lines.start())
    }

    /// Whether lines between two of these were removed, and none was added in their place.
    pub fn has_only_removed_within(&self, lines: &RangeInclusive<usize>) -> bool {
        let mut removed = self.after_removed.difference(&self.added);
        removed.any(|line| lines.contains(line) && line != lines.start())
    }
}

/// The part of a diff about one file.
#[derive(Debug, Default)]
struct FileDiff<'a> {
    changes: FileChanges,
    /// The lines of the new version that the diff shows, with their numbers.
    shown: Vec<(usize, &'a str)>,
}

/// A unified diff, by the paths of the new versions of its files.
#[derive(Debug)]
pub struct UnifiedDiff<'a> {
    files: BTreeMap<String, FileDiff<'a>>,
}

impl<'a> UnifiedDiff<'a> {
    pub fn parse(diff: &'a str) -> Result<Self> {
        Ok(Self {
            files: parse(diff)?,
        })
    }

    /// The paths of its files, as written.
    pub fn paths(&self) -> impl Iterator<Item = &str> {
        self.files.keys().map(String::as_str)
    }

    /// Returns what it changed in the files of a program. `sources` has the text of each file by its
    /// path. `current_dir` is the absolute path of the directory that this path is relative to, and
    /// `existing` has the [`paths`](Self::paths) for which there is a file in that directory.
    pub fn changes_of(
        &self,
        sources: &BTreeMap<String, String>,
        current_dir: &Path,
        existing: &BTreeSet<&str>,
    ) -> Result<BTreeMap<String, FileChanges>> {
        let absolute = |path: &str| folded(&current_dir.join(path).display().to_string());
        let files: Vec<(&String, String)> =
            sources.keys().map(|file| (file, absolute(file))).collect();
        let mut paths: BTreeMap<&str, &str> = BTreeMap::new();
        let mut all = BTreeMap::new();
        for (path, of_file) in &self.files {
            let is_there = existing.contains(path.as_str());
            let (whole, end) = (absolute(path), folded(path));
            let is_meant = |of: &str| match is_there {
                true => of == whole,
                false => Path::new(of).ends_with(&end),
            };
            let matching = files.iter().filter(|(_, of)| is_meant(of));
            let matching: Vec<&String> = matching.map(|(file, _)| *file).collect();
            let file = match matching.as_slice() {
                [] => continue,
                [file] => *file,
                [one, other, ..] => {
                    bail!("`{path}` of the diff may be `{one}` or `{other}`: {OTHER_DIRECTORY}")
                }
            };
            if let Some(other) = paths.insert(file, path) {
                bail!("`{file}` may be `{other}` or `{path}` of the diff: {OTHER_DIRECTORY}");
            }
            let lines: Vec<&str> = sources[file].lines().collect();
            for (number, shown) in &of_file.shown {
                let line = number.checked_sub(1).and_then(|at| lines.get(at));
                if line != Some(&without_cr(shown)) {
                    bail!(
                        "the diff is of another version of `{file}`: its line {number} is `{}` in the diff, {}; if it is of another file with this path, {OTHER_DIRECTORY}",
                        shown.trim(),
                        match line {
                            Some(line) => format!("and `{}` in the file", line.trim()),
                            None => "and the file is shorter".to_string(),
                        }
                    );
                }
            }
            all.insert(file.clone(), of_file.changes.clone());
        }
        Ok(all)
    }
}

/// How the user makes the paths of a diff refer to the right files.
const OTHER_DIRECTORY: &str =
    "run `rsfx` in the directory that the paths of the diff are relative to, with a relative path";

/// `git` may show a file with CRLF line ends without them.
fn without_cr(line: &str) -> &str {
    line.strip_suffix('\r').unwrap_or(line)
}

/// Returns the parts of a diff by the paths of the new versions.
fn parse(diff: &str) -> Result<BTreeMap<String, FileDiff<'_>>> {
    let mut files: BTreeMap<String, FileDiff<'_>> = BTreeMap::new();
    let mut lines = diff.split('\n');
    let mut is_diff = false;
    let mut previous = "";
    // Of the hunks that follow. `Some(None)`: the file was deleted.
    let mut path: Option<Option<String>> = None;
    while let Some(line) = lines.next() {
        let header = without_cr(line);
        if header.starts_with("diff --cc ") || header.starts_with("diff --combined ") {
            bail!("the diff is a combined diff of a merge: use a diff between two versions");
        }
        if header.starts_with("diff ") {
            is_diff = true;
            path = None;
        } else if let Some(written) = header.strip_prefix("+++ ")
            && previous.starts_with("--- ")
        {
            is_diff = true;
            path = Some(new_path(written)?);
        } else if header.starts_with("@@ ")
            && let Some(path) = &path
        {
            let mut deleted = FileDiff::default();
            let file = match path {
                Some(path) => files.entry(path.clone()).or_default(),
                None => &mut deleted,
            };
            read_hunk(header, &mut lines, file)?;
        }
        previous = header;
    }
    if !is_diff && !diff.trim().is_empty() {
        bail!("this is not a unified diff (a colored one cannot be read)");
    }
    Ok(files)
}

/// Reads the lines of a hunk after its header, `@@ -1,2 +1,3 @@`.
fn read_hunk<'a>(
    header: &str,
    lines: &mut impl Iterator<Item = &'a str>,
    file: &mut FileDiff<'a>,
) -> Result<()> {
    let malformed = || anyhow!("the diff has a malformed hunk: `{header}`");
    let mut ranges = header.split(' ').skip(1);
    let mut range = |sign: char| {
        let written = ranges.next()?.strip_prefix(sign)?;
        let (start, count) = written.split_once(',').unwrap_or((written, "1"));
        Some((start.parse::<usize>().ok()?, count.parse::<usize>().ok()?))
    };
    let (_, mut old_left) = range('-').ok_or_else(malformed)?;
    let (start, mut new_left) = range('+').ok_or_else(malformed)?;
    // Without a line of the new version, it is the line before the removed ones.
    let mut number = start.saturating_add(usize::from(new_left == 0));
    while old_left > 0 || new_left > 0 {
        let line = lines.next().ok_or_else(malformed)?;
        let (is_old, is_new) = match line.as_bytes().first() {
            Some(b'-') => (true, false),
            Some(b'+') => (false, true),
            // Some tools remove the blank of an empty line.
            Some(b' ') | None => (true, true),
            // `\ No newline at end of file`
            Some(b'\\') => continue,
            Some(_) => return Err(malformed()),
        };
        old_left = old_left
            .checked_sub(usize::from(is_old))
            .ok_or_else(malformed)?;
        new_left = new_left
            .checked_sub(usize::from(is_new))
            .ok_or_else(malformed)?;
        if !is_new {
            file.changes.after_removed.insert(number);
            continue;
        }
        if !is_old {
            file.changes.added.insert(number);
        }
        file.shown.push((number, line.get(1..).unwrap_or_default()));
        number = number.saturating_add(1);
    }
    Ok(())
}

/// The path after a `+++ `, without the `b/` of `git`. `None`: the file was deleted.
fn new_path(written: &str) -> Result<Option<String>> {
    let path = match written.strip_prefix('"') {
        Some(quoted) => unquoted(quoted)
            .ok_or_else(|| anyhow!("the diff has a malformed file name: `{written}`"))?,
        // `diff -u` writes a time after a tab.
        None => written.split('\t').next().unwrap_or_default().to_string(),
    };
    if path == "/dev/null" {
        return Ok(None);
    }
    Ok(Some(path.strip_prefix("b/").unwrap_or(&path).to_string()))
}

/// The path that `git` quotes as a string of C, from after its opening quote. `None`: it has no
/// closing quote, or an escape that is none of C or not of a byte.
fn unquoted(quoted: &str) -> Option<String> {
    let mut bytes = Vec::new();
    let mut rest = quoted.bytes().peekable();
    loop {
        let byte = rest.next()?;
        let escaped = match byte {
            b'"' => return Some(String::from_utf8_lossy(&bytes).into_owned()),
            b'\\' => rest.next()?,
            byte => {
                bytes.push(byte);
                continue;
            }
        };
        bytes.push(match escaped {
            digit @ b'0'..=b'7' => {
                let mut value = u32::from(digit - b'0');
                for _ in 0..2 {
                    if let Some(digit) = rest.next_if(|byte| (b'0'..=b'7').contains(byte)) {
                        value = value * 8 + u32::from(digit - b'0');
                    }
                }
                u8::try_from(value).ok()?
            }
            b'a' => 7,
            b'b' => 8,
            b't' => b'\t',
            b'n' => b'\n',
            b'v' => 11,
            b'f' => 12,
            b'r' => b'\r',
            b'"' | b'\\' => escaped,
            _ => return None,
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sources(files: &[(&str, &str)]) -> BTreeMap<String, String> {
        let files = files.iter();
        files
            .map(|(file, text)| (file.to_string(), text.to_string()))
            .collect()
    }

    /// The changes of the program with these files in the directory `/r/src`. `others`: the paths
    /// in it of files that are not part of the program.
    fn found(
        diff: &str,
        files: &[(&str, &str)],
        others: &[&str],
    ) -> Result<BTreeMap<String, FileChanges>> {
        let dir = Path::new("/r/src");
        let there = files.iter().map(|(file, _)| file).chain(others);
        let there: BTreeSet<String> = there
            .map(|file| folded(dir.join(file).to_str().unwrap()))
            .collect();
        let diff = UnifiedDiff::parse(diff)?;
        let paths = diff.paths();
        let existing = paths
            .filter(|path| there.contains(&folded(dir.join(path).to_str().unwrap())))
            .collect();
        diff.changes_of(&sources(files), dir, &existing)
    }

    /// The changed files, each with its added lines and the lines after removed ones.
    fn changes(diff: &str, files: &[(&str, &str)]) -> Vec<(String, Vec<usize>, Vec<usize>)> {
        let all = found(diff, files, &[]).unwrap().into_iter();
        all.map(|(file, changes)| {
            let [added, after] =
                [changes.added, changes.after_removed].map(|lines| lines.into_iter().collect());
            (file, added, after)
        })
        .collect()
    }

    fn error(diff: &str, files: &[(&str, &str)]) -> String {
        found(diff, files, &[]).unwrap_err().to_string()
    }

    const TWO_HUNKS: &str = "diff --git a/lib.rsfx b/lib.rsfx
index 1..2 100644
--- a/lib.rsfx
+++ b/lib.rsfx
@@ -1,2 +1,3 @@ fn f()
 one
-old
+--- two
+++ three
@@ -8,2 +9 @@
 nine
-gone
\\ No newline at end of file
";
    const LIB: &str = "one\n--- two\n++ three\n4\n5\n6\n7\n8\nnine";

    #[test]
    fn the_lines_of_the_new_version_are_found() {
        assert_eq!(
            changes(TWO_HUNKS, &[("lib.rsfx", LIB)]),
            [("lib.rsfx".to_string(), vec![2, 3], vec![2, 10])]
        );
        // Removed lines only, without lines around them.
        let removed =
            "--- lib.rsfx\t2026-01-01\n+++ lib.rsfx\t2026-01-02\n@@ -4,2 +3,0 @@\n-a\n-b\n";
        assert_eq!(
            changes(removed, &[("lib.rsfx", LIB)]),
            [("lib.rsfx".to_string(), vec![], vec![4])]
        );
        assert!(changes("", &[("lib.rsfx", LIB)]).is_empty());
        // Only the mode changed.
        let mode = "diff --git a/lib.rsfx b/lib.rsfx\nold mode 100644\nnew mode 100755\n";
        assert!(changes(mode, &[("lib.rsfx", LIB)]).is_empty());
    }

    #[test]
    fn line_ends_are_not_compared() {
        let diff = "--- a/f\n+++ b/f\n@@ -1 +1 @@\n-a\n+b\n";
        assert_eq!(changes(diff, &[("f", "b\r\n")]).len(), 1);
        assert_eq!(
            changes(&diff.replace('\n', "\r\n"), &[("f", "b\n")]).len(),
            1
        );
    }

    #[test]
    fn a_diff_of_another_version_is_an_error() {
        let changed = LIB.replace("nine", "9");
        assert_eq!(
            error(TWO_HUNKS, &[("lib.rsfx", &changed)]),
            format!(
                "the diff is of another version of `lib.rsfx`: its line 9 is `nine` in the diff, and `9` in the file; if it is of another file with this path, {OTHER_DIRECTORY}"
            )
        );
        assert!(error(TWO_HUNKS, &[("lib.rsfx", "one\n")]).contains("and the file is shorter;"));
    }

    #[test]
    fn a_path_refers_to_the_existing_file_or_to_the_one_that_ends_with_it() {
        let diff = |path: &str| format!("--- a/x\n+++ {path}\n@@ -0,0 +1 @@\n+a\n");
        let file = |path: &str, files: &[&str]| -> Vec<String> {
            let files: Vec<(&str, &str)> = files.iter().map(|file| (*file, "a")).collect();
            let found = changes(&diff(path), &files).into_iter();
            found.map(|(file, ..)| file).collect()
        };
        assert_eq!(file("b/src/lib.rsfx", &["lib.rsfx"]), ["lib.rsfx"]);
        assert_eq!(file("b/lib.rsfx", &["../lib.rsfx"]), ["../lib.rsfx"]);
        assert_eq!(file("b/a/f", &["/r/a/f", "/r/b/f"]), ["/r/a/f"]);
        assert_eq!(file("\"b/a \\303\\251\\\"\"", &["a é\""]), ["a é\""]);
        assert!(file("b/other/lib.rsfx", &["src/lib.rsfx"]).is_empty());
        assert!(file("/dev/null", &["lib.rsfx"]).is_empty());
        // An equal path is not compared with those that only end with it.
        assert_eq!(file("b/f", &["f", "sub/f"]), ["f"]);
        assert_eq!(
            error(&diff("b/f"), &[("/r/f", "a"), ("/r/sub/f", "a")]),
            format!("`f` of the diff may be `/r/f` or `/r/sub/f`: {OTHER_DIRECTORY}")
        );
        let two = format!("{}{}", diff("b/r/src/f"), diff("b/src/f"));
        assert_eq!(
            error(&two, &[("f", "a")]),
            format!("`f` may be `r/src/f` or `src/f` of the diff: {OTHER_DIRECTORY}")
        );
        // Files of other directories with the same name.
        let two = format!("{}{}", diff("b/one/f"), diff("b/two/f"));
        assert!(changes(&two, &[("f", "a")]).is_empty());
        // `/r/src/f` exists, and is not the file of the program.
        let of_program = [("sub/f", "other")];
        assert!(found(&diff("b/f"), &of_program, &["f"]).unwrap().is_empty());
        assert!(
            found(&diff("b/./sub/../f"), &of_program, &["f"])
                .unwrap()
                .is_empty()
        );
        assert!(found(&diff("b/f"), &of_program, &[]).is_err());
        let two = format!("{}{}", diff("b/f"), diff("b/two/f"));
        assert_eq!(changes(&two, &[("f", "a")]).len(), 1);
    }

    #[test]
    fn text_that_cannot_be_read_as_a_diff_is_an_error() {
        let files = [("f", "a\n")];
        assert!(error("fn f() {}\n", &files).starts_with("this is not a unified diff"));
        assert!(error("diff --cc f\n", &files).contains("a combined diff"));
        for name in [r#""b/\777""#, r#""b/f"#, r#""b/f\"#, r#""b/\x66""#] {
            assert_eq!(
                error(
                    &format!("--- a/f\n+++ {name}\n@@ -1 +1 @@\n-b\n+a\n"),
                    &files
                ),
                format!("the diff has a malformed file name: `{name}`")
            );
        }
        for hunk in ["@@ -1 +x @@\n", "@@ -1 +1 @@\n-a\n", "@@ -1 +1 @@\nzz\n"] {
            let text = error(&format!("--- a/f\n+++ b/f\n{hunk}"), &files);
            assert!(
                text.contains("a malformed hunk") || text.contains("another version"),
                "{text}"
            );
        }
    }
}
