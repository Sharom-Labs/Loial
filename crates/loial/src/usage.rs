//! Processor time and memory of other processes, as the operating system counts them.

use std::io;
use std::os::unix::process::ExitStatusExt;
use std::process::{Child, ExitStatus};
use std::time::Duration;

#[derive(Clone, Copy, Debug, Default)]
pub struct Usage {
    /// User and system time of all threads.
    pub processor_time: Duration,
    /// The largest amount of memory in use, with mapped files. Processes share the pages of files that they map.
    pub peak_resident_bytes: u64,
    /// The largest amount of memory that belongs to this process alone. Linux doesn't count that. There, it is the largest amount
    /// of all memory without the files that are mapped now, and zero once the process has ended.
    pub peak_private_bytes: u64,
    /// As it is now, while the process runs.
    pub private_bytes: u64,
}

/// Waits for a process and returns what it used, without the processes that it started itself and didn't wait for.
pub fn wait_with_usage(child: &mut Child) -> io::Result<(ExitStatus, Usage)> {
    let process = child.id();
    loop {
        // SAFETY: a zeroed `siginfo_t` is valid, and the call writes only to it. `WNOWAIT` leaves the process to be
        // collected below: its private memory can only be asked for before that.
        let result = unsafe {
            let mut information: libc::siginfo_t = std::mem::zeroed();
            libc::waitid(libc::P_PID, process, &mut information, libc::WEXITED | libc::WNOWAIT)
        };
        if result == 0 {
            break;
        }
        let problem = io::Error::last_os_error();
        if problem.kind() != io::ErrorKind::Interrupted {
            return Err(problem);
        }
    }
    let before_collection = usage_of(process).unwrap_or_default();
    let mut status = 0;
    // SAFETY: a zeroed `rusage` is valid, and the call writes only to the two places it is given.
    let resources = unsafe {
        let mut resources: libc::rusage = std::mem::zeroed();
        if libc::wait4(process as libc::pid_t, &mut status, 0, &mut resources) < 0 {
            return Err(io::Error::last_os_error());
        }
        resources
    };
    // macOS counts bytes here, Linux kilobytes.
    let resident_unit = if cfg!(target_os = "macos") { 1 } else { 1024 };
    let usage = Usage {
        processor_time: time_value(resources.ru_utime) + time_value(resources.ru_stime),
        peak_resident_bytes: resources.ru_maxrss as u64 * resident_unit,
        peak_private_bytes: before_collection.peak_private_bytes,
        private_bytes: 0,
    };
    Ok((ExitStatus::from_raw(status), usage))
}

fn time_value(time: libc::timeval) -> Duration {
    Duration::from_secs(time.tv_sec as u64) + Duration::from_micros(time.tv_usec as u64)
}

/// What a running process has used so far.
#[cfg(target_os = "macos")]
pub fn usage_of(process: u32) -> io::Result<Usage> {
    // SAFETY: a zeroed `rusage_info_v4` is valid, and it is the type that belongs to this flavor.
    let information = unsafe {
        let mut information: libc::rusage_info_v4 = std::mem::zeroed();
        let buffer = (&raw mut information).cast::<libc::rusage_info_t>();
        if libc::proc_pid_rusage(process as libc::c_int, libc::RUSAGE_INFO_V4, buffer) != 0 {
            return Err(io::Error::last_os_error());
        }
        information
    };
    Ok(Usage {
        processor_time: duration_of_ticks(information.ri_user_time + information.ri_system_time),
        peak_resident_bytes: information.ri_resident_size,
        peak_private_bytes: information.ri_lifetime_max_phys_footprint,
        private_bytes: information.ri_phys_footprint,
    })
}

#[cfg(target_os = "macos")]
#[allow(deprecated)] // The replacement is a crate of its own, for one function.
fn duration_of_ticks(ticks: u64) -> Duration {
    let mut base = libc::mach_timebase_info { numer: 1, denom: 1 };
    // SAFETY: the call writes only to `base`.
    unsafe { libc::mach_timebase_info(&mut base) };
    Duration::from_nanos((u128::from(ticks) * u128::from(base.numer) / u128::from(base.denom)) as u64)
}

/// What a running process has used so far.
#[cfg(target_os = "linux")]
pub fn usage_of(process: u32) -> io::Result<Usage> {
    let broken = || io::Error::new(io::ErrorKind::InvalidData, "unexpected text in /proc");
    let statistics = std::fs::read_to_string(format!("/proc/{process}/stat"))?;
    // The second field is the program's name in parentheses and can contain spaces.
    let fields: Vec<&str> = statistics.rsplit_once(')').ok_or_else(broken)?.1.split_whitespace().collect();
    let field = |index: usize| fields.get(index).and_then(|text| text.parse::<u64>().ok()).ok_or_else(broken);
    let ticks = field(11)? + field(12)?;
    // SAFETY: this only reads a constant of the system.
    let ticks_per_second = unsafe { libc::sysconf(libc::_SC_CLK_TCK) } as f64;
    let status = std::fs::read_to_string(format!("/proc/{process}/status"))?;
    let status_field = |name: &str| {
        let kilobytes = |line: &str| line.strip_prefix(name)?.trim().strip_suffix(" kB")?.parse::<u64>().ok();
        status.lines().find_map(kilobytes).unwrap_or(0) * 1024
    };
    let peak = status_field("VmHWM:");
    let files = status_field("RssFile:") + status_field("RssShmem:");
    Ok(Usage {
        processor_time: Duration::from_secs_f64(ticks as f64 / ticks_per_second),
        peak_resident_bytes: peak,
        peak_private_bytes: peak.saturating_sub(files),
        private_bytes: status_field("RssAnon:"),
    })
}

/// How many threads of a running process are busy: running, or ready to run and waiting for a core.
#[cfg(target_os = "macos")]
pub fn busy_threads(process: u32) -> io::Result<usize> {
    let size = size_of::<libc::proc_taskinfo>() as libc::c_int;
    // SAFETY: a zeroed `proc_taskinfo` is valid, and the call writes at most `size` bytes to it.
    unsafe {
        let mut information: libc::proc_taskinfo = std::mem::zeroed();
        let buffer = (&raw mut information).cast::<libc::c_void>();
        if libc::proc_pidinfo(process as libc::c_int, libc::PROC_PIDTASKINFO, 0, buffer, size) != size {
            return Err(io::Error::last_os_error());
        }
        Ok(information.pti_numrunning as usize)
    }
}

/// How many threads of a running process are busy: running, or ready to run and waiting for a core.
#[cfg(target_os = "linux")]
pub fn busy_threads(process: u32) -> io::Result<usize> {
    let mut count = 0;
    for thread in std::fs::read_dir(format!("/proc/{process}/task"))? {
        // A thread can end in the meantime.
        let statistics = std::fs::read_to_string(thread?.path().join("stat")).unwrap_or_default();
        count += usize::from(statistics.rsplit_once(')').is_some_and(|(_, rest)| rest.trim_start().starts_with('R')));
    }
    Ok(count)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::{Command, Stdio};

    /// A shell that uses the processor for a while and then does something else.
    fn busy_then(after: &str) -> Command {
        let mut command = Command::new("sh");
        command.args(["-c", &format!("i=0; while [ $i -lt 200000 ]; do i=$((i+1)); done; {after}")]);
        command
    }

    #[test]
    fn a_finished_process_reports_its_usage_and_status() {
        let (status, usage) = wait_with_usage(&mut busy_then("exit 3").spawn().unwrap()).unwrap();
        assert_eq!(status.code(), Some(3));
        assert!(usage.processor_time > Duration::from_millis(5), "{usage:?}");
        assert!(usage.peak_resident_bytes > 100_000, "{usage:?}");
    }

    #[test]
    fn both_ways_of_measuring_agree() {
        let mut child = busy_then("echo; read line").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        // The shell writes a line when the loop has ended.
        io::Read::read_exact(child.stdout.as_mut().unwrap(), &mut [0]).unwrap();
        let running = usage_of(child.id()).unwrap().processor_time;
        drop(child.stdin.take());
        let finished = wait_with_usage(&mut child).unwrap().1.processor_time;
        assert!(finished.abs_diff(running) < finished / 5 + Duration::from_millis(20), "{running:?}, {finished:?}");
    }
}
