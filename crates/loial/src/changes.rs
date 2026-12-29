//! What Git says about the changes in a project.

use crate::settings::project_root;
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Files that differ from a commit.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Changes {
    /// Lean files, without lakefiles.
    pub files: Vec<PathBuf>,
    /// Files that were deleted or renamed, as they were called. What imports them is wrong now.
    pub gone: Vec<PathBuf>,
    /// Everything that isn't a Lean file, and lakefiles, also if they are gone.
    pub not_lean: Vec<PathBuf>,
    /// Folders with a Git repository of their own. Git doesn't say what has changed there.
    pub repositories: Vec<PathBuf>,
}

impl Changes {
    /// Everything that differs from `commit`, or without one from the last commit. New files count, but not those that Git ignores.
    pub fn since(root: &Path, commit: Option<&str>) -> Result<Changes, String> {
        let git = |arguments: &[&str]| -> Result<Vec<PathBuf>, String> {
            let output = Command::new("git").args(arguments).current_dir(root).output();
            let output = output.map_err(|problem| format!("can't run git: {problem}"))?;
            if !output.status.success() {
                let problem = String::from_utf8_lossy(&output.stderr).trim().to_string();
                return Err(format!("can't ask Git what has changed: {problem}"));
            }
            let names = output.stdout.split(|&byte| byte == 0).filter(|name| !name.is_empty());
            Ok(names.map(|name| root.join(OsStr::from_bytes(name))).collect())
        };
        if git(&["rev-parse", "--git-dir"]).is_err() {
            let advice = "Name the files: `loial check FILE...`. `loial build` builds the whole project";
            return Err(format!(
                "{} isn't in a Git repository, so it isn't known what has changed. {advice}",
                root.display()
            ));
        }
        let has_commit = commit.is_some() || git(&["rev-parse", "--verify", "--quiet", "HEAD"]).is_ok();
        // A renamed file would count only with its new name.
        let options = ["--no-renames", "--name-only", "--relative", "-z"];
        let changed = [&["diff", commit.unwrap_or("HEAD")], &options[..], &["--"]].concat();
        // Before the first commit, everything is new.
        let mut all = git(if has_commit { &changed } else { &["ls-files", "-z"] })?;
        all.extend(git(&["ls-files", "--others", "--exclude-standard", "-z"])?);
        all.sort_unstable();
        all.dedup();
        let (repositories, all): (Vec<PathBuf>, Vec<PathBuf>) = all.into_iter().partition(|file| file.is_dir());
        let is_lean =
            |file: &PathBuf| file.extension().is_some_and(|end| end == "lean") && !file.ends_with("lakefile.lean");
        let (lean, not_lean): (Vec<PathBuf>, Vec<PathBuf>) = all.into_iter().partition(is_lean);
        let (files, gone) = lean.into_iter().partition(|file| file.is_file());
        Ok(Changes { files, gone, not_lean, repositories })
    }

    /// Takes out the files of other projects in folders of this one.
    pub fn take_others(&mut self, root: &Path) -> Vec<PathBuf> {
        let is_own = |file: &PathBuf| project_root(file).is_ok_and(|other| other == root);
        let (own, others) = std::mem::take(&mut self.files).into_iter().partition(is_own);
        self.files = own;
        others
    }
}

/// Says that some files aren't looked at.
pub fn others_text(others: &[PathBuf]) -> Option<String> {
    let first = others.first()?.display();
    Some(match others.len() {
        1 => format!("{first} differs, too, but it belongs to another project. Use `loial` in its folder"),
        count => format!(
            "{count} more files differ, such as {first}, but they belong to other projects. Use `loial` in their folders"
        ),
    })
}

/// Says what of the changes that aren't in Lean files doesn't count.
pub fn not_lean_text(files: &[PathBuf], repositories: &[PathBuf]) -> Option<String> {
    let files = files.first().map(|first| match files.len() {
        1 => format!("{} differs, but it isn't a Lean file. It counts only where `include_str` can read it", first.display()),
        count => format!(
            "{count} files that aren't Lean files differ, such as {}. They count only where `include_str` can read them",
            first.display()
        ),
    });
    let repositories = repositories.first().map(|first| match repositories.len() {
        1 => format!("{} is a Git repository of its own, and changes in it weren't considered", first.display()),
        count => format!(
            "{count} folders, such as {}, are Git repositories of their own, and changes in them weren't considered",
            first.display()
        ),
    });
    let parts: Vec<String> = files.into_iter().chain(repositories).collect();
    (!parts.is_empty()).then(|| parts.join(". "))
}
