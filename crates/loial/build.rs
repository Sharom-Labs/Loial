//! Notes the commit that Loial is built from, for `loial --version`.

use std::process::Command;

fn main() {
    // A package from a registry isn't in a repository, or in one that isn't Loial's.
    let commit = git(&["ls-files", "--error-unmatch", "Cargo.toml"]).and_then(|_| {
        let commit = git(&["rev-parse", "--short=7", "HEAD"])?;
        for path in ["src", "../../worker/LoialWorker", "../../worker/Main.lean"] {
            println!("cargo::rerun-if-changed={path}");
        }
        // It has a new line after each commit and checkout.
        println!("cargo::rerun-if-changed={}", git(&["rev-parse", "--git-path", "logs/HEAD"])?);
        let is_changed = !git(&["status", "--porcelain", "--untracked-files=no", "--", "../.."])?.is_empty();
        Some(format!(" ({commit}{})", if is_changed { ", with changes" } else { "" }))
    });
    println!("cargo::rustc-env=LOIAL_COMMIT={}", commit.unwrap_or_default());
    println!("cargo::rerun-if-changed=build.rs");
}

/// What git prints. Cargo runs this in the folder of the package.
fn git(arguments: &[&str]) -> Option<String> {
    let output = Command::new("git").args(arguments).output().ok()?;
    output.status.success().then(|| String::from_utf8_lossy(&output.stdout).trim().to_string())
}
