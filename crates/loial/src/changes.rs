//! What Git says about the changes in a project.

use crate::settings::project_root;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Lean files that differ from a commit, without lakefiles.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Changes {
    pub files: Vec<PathBuf>,
    /// Files that were deleted or renamed, as they were called. What imports them is wrong now.
    pub gone: Vec<PathBuf>,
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
            let names = String::from_utf8(output.stdout).map_err(|problem| problem.to_string())?;
            Ok(names.split('\0').filter(|name| !name.is_empty()).map(|name| root.join(name)).collect())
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
        let changed = [&["diff", commit.unwrap_or("HEAD")], &options[..], &["--", "*.lean"]].concat();
        // Before the first commit, everything is new.
        let mut all = git(if has_commit { &changed } else { &["ls-files", "-z", "--", "*.lean"] })?;
        all.extend(git(&["ls-files", "--others", "--exclude-standard", "-z", "--", "*.lean"])?);
        all.retain(|file| !file.ends_with("lakefile.lean"));
        all.sort_unstable();
        all.dedup();
        let (files, gone) = all.into_iter().partition(|file| file.is_file());
        Ok(Changes { files, gone })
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
