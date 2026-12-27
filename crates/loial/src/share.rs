//! How much memory a build may have when other builds run on the same machine.
//!
//! Each build has a file that it keeps locked, with the amount that it uses at the moment. The system unlocks the file when the
//! process ends, however that happens, so a build that was killed has no share anymore. Nobody waits for anybody here: with a
//! small share, a build checks fewer files at once.

use crate::build::at;
use std::fs::{File, OpenOptions, TryLockError};
use std::os::unix::fs::FileExt;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

/// Files on their way to a locked one have names like this.
const UNFINISHED: &str = "new-";

/// The numbers in the files have this many digits, so that a new one covers the old one.
const DIGITS: usize = 20;

pub struct Share {
    folder: PathBuf,
    path: PathBuf,
    /// Locked for as long as it is open.
    file: File,
    /// For all builds together, in bytes.
    total: u64,
    written: u64,
    /// What it needs for one more file. The others see it, so whoever has something idle gives that back.
    pub wanted: u64,
}

impl Share {
    pub fn claim(folder: &Path, total: u64) -> Result<Share, String> {
        at(std::fs::create_dir_all(folder), folder)?;
        let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default().as_nanos();
        let name = format!("{}-{now}", std::process::id());
        // Others remove files that nobody has locked. So it gets its name when it is locked.
        let new = folder.join(format!("{UNFINISHED}{name}"));
        let file = at(OpenOptions::new().write(true).create_new(true).open(&new), &new)?;
        file.try_lock().map_err(|problem| format!("{}: {problem}", new.display()))?;
        let path = folder.join(name);
        at(std::fs::rename(&new, &path), &path)?;
        let mut share = Share { folder: folder.into(), path, file, total, written: u64::MAX, wanted: 0 };
        share.write(0);
        Ok(share)
    }

    fn write(&mut self, used: u64) {
        let used = used + self.wanted;
        if std::mem::replace(&mut self.written, used) != used {
            let _ = self.file.write_all_at(format!("{used:0DIGITS$}").as_bytes(), 0);
        }
    }

    /// The limit for all together can change while somebody works.
    pub fn set_total(&mut self, total: u64) {
        self.total = total;
    }

    /// What the build may have now, given what it uses: an equal part, or more if the others leave more.
    pub fn limit(&mut self, used: u64) -> u64 {
        self.write(used);
        let others = self.others();
        let equal = self.total / (others.len() as u64 + 1);
        equal.max(self.total.saturating_sub(others.iter().sum()))
    }

    /// What all others use or need, for someone whose own memory is mostly idle.
    pub fn used_by_others(&mut self, used: u64) -> u64 {
        self.write(used);
        self.others().iter().sum()
    }

    /// What each of the other builds uses. Files of builds that have ended are removed.
    fn others(&self) -> Vec<u64> {
        let mut found = Vec::new();
        for entry in std::fs::read_dir(&self.folder).into_iter().flatten().flatten() {
            let path = entry.path();
            if path == self.path {
                continue;
            }
            let Ok(file) = File::open(&path) else { continue };
            let is_unfinished = entry.file_name().to_string_lossy().starts_with(UNFINISHED);
            match file.try_lock() {
                Err(TryLockError::WouldBlock) if !is_unfinished => {
                    // Without a number, it has just begun.
                    found.push(std::fs::read_to_string(&path).ok().and_then(|text| text.parse().ok()).unwrap_or(0));
                }
                Ok(()) if !is_unfinished || is_old(&file) => {
                    let _ = std::fs::remove_file(&path);
                }
                _ => {}
            }
        }
        found
    }
}

impl Drop for Share {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

fn is_old(file: &File) -> bool {
    let age = file.metadata().and_then(|data| data.modified()).ok().and_then(|time| time.elapsed().ok());
    age.is_some_and(|age| age > Duration::from_secs(60))
}

/// Half of the machine's memory, in megabytes.
pub fn half_of_memory() -> Option<u64> {
    // SAFETY: these only read constants of the system.
    let (pages, size) = unsafe { (libc::sysconf(libc::_SC_PHYS_PAGES), libc::sysconf(libc::_SC_PAGESIZE)) };
    let bytes = u64::try_from(pages).ok()?.checked_mul(u64::try_from(size).ok()?)?;
    (bytes > 0).then_some(bytes >> 21)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn folder(name: &str) -> PathBuf {
        let folder = std::env::temp_dir().join(format!("loial-share-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&folder);
        folder
    }

    #[test]
    fn a_build_gets_an_equal_part_or_what_others_leave() {
        let folder = folder("parts");
        let mut one = Share::claim(&folder, 1200).unwrap();
        assert_eq!(one.limit(1000), 1200);
        let mut two = Share::claim(&folder, 1200).unwrap();
        // The first one has more than its part and gives some back, and the second one can count on its part.
        assert_eq!((one.limit(1000), two.limit(0)), (1200, 600));
        assert_eq!((two.limit(500), one.limit(1000)), (600, 700));
        assert_eq!((one.limit(100), two.limit(500)), (700, 1100));
        let mut three = Share::claim(&folder, 1200).unwrap();
        assert_eq!((one.limit(600), two.limit(600), three.limit(0)), (700, 600, 400));
        drop(two);
        assert_eq!(three.limit(0), 600);
        drop((one, three));
        assert_eq!(std::fs::read_dir(&folder).unwrap().count(), 0);
        std::fs::remove_dir_all(folder).unwrap();
    }

    #[test]
    fn a_build_that_was_killed_has_no_part() {
        let folder = folder("killed");
        let mut one = Share::claim(&folder, 1000).unwrap();
        // What a killed process leaves behind: a file that nobody has locked.
        std::fs::write(folder.join("1-1"), format!("{:0DIGITS$}", 900)).unwrap();
        std::fs::write(folder.join("new-1-2"), "").unwrap();
        assert_eq!(one.limit(0), 1000);
        assert!(!folder.join("1-1").exists());
        // Somebody could be about to lock this one.
        assert!(folder.join("new-1-2").exists());
        drop(one);
        std::fs::remove_dir_all(folder).unwrap();
    }
}
