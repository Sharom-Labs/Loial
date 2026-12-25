//! Talking to a resident Lean worker.
//!
//! The protocol has one JSON object per line in each direction. A worker marks its answers with `ANSWER_MARK`; any
//! other line that it prints is a message about the file that it is checking, as `lean --json` prints them.

use crate::usage::{Usage, usage_of, wait_with_usage};
use serde_json::Value;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{Receiver, RecvTimeoutError, channel};
use std::time::{Duration, Instant};

const ANSWER_MARK: &str = "\u{1e}loial ";

pub struct Answer {
    pub value: Value,
    pub messages: Vec<String>,
    pub elapsed: Duration,
    /// Everything since the answer before, or since the start of the process.
    pub processor_time: Duration,
}

pub struct Worker {
    process: Child,
    input: ChildStdin,
    lines: Receiver<String>,
    /// The part of its processor time that is in earlier answers.
    reported: Duration,
    is_collected: bool,
}

impl Worker {
    pub fn start(mut command: Command) -> Result<Worker, String> {
        let program = command.get_program().to_string_lossy().into_owned();
        let mut process = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .map_err(|problem| format!("can't start {program}: {problem}"))?;
        let input = process.stdin.take().expect("the input is piped");
        let output = process.stdout.take().expect("the output is piped");
        let (sender, lines) = channel();
        std::thread::spawn(move || {
            for line in BufReader::new(output).split(b'\n').map_while(Result::ok) {
                if sender.send(String::from_utf8_lossy(&line).into_owned()).is_err() {
                    break;
                }
            }
        });
        Ok(Worker { process, input, lines, reported: Duration::ZERO, is_collected: false })
    }

    /// Sends a request and waits for its answer. After an error, the worker can't be used anymore.
    pub fn ask(&mut self, request: &Value, time_limit: Duration) -> Result<Answer, String> {
        let start = Instant::now();
        writeln!(self.input, "{request}").and_then(|()| self.input.flush()).map_err(|_| "the worker has ended")?;
        let mut messages = Vec::new();
        loop {
            let line = match self.lines.recv_timeout(time_limit.saturating_sub(start.elapsed())) {
                Ok(line) => line,
                Err(RecvTimeoutError::Timeout) => return Err(format!("no answer within {time_limit:?}")),
                Err(RecvTimeoutError::Disconnected) => return Err("the worker ended without an answer".into()),
            };
            // Code that a file runs can print without a line end, so the mark needn't start the line.
            let Some((before, answer)) = line.split_once(ANSWER_MARK) else {
                messages.push(line);
                continue;
            };
            if !before.is_empty() {
                messages.push(before.to_string());
            }
            let elapsed = start.elapsed();
            let total = usage_of(self.process.id()).unwrap_or_default().processor_time;
            let processor_time = total.saturating_sub(std::mem::replace(&mut self.reported, total));
            let value = serde_json::from_str(answer).map_err(|problem| format!("unreadable answer: {problem}"))?;
            return Ok(Answer { value, messages, elapsed, processor_time });
        }
    }

    /// Ends the worker. Returns its memory, and the processor time since the last answer. A worker keeps nothing that
    /// is worth saving, so it needn't end by itself.
    pub fn stop(mut self) -> Usage {
        let _ = self.process.kill();
        let usage = wait_with_usage(&mut self.process);
        self.is_collected = usage.is_ok();
        let usage = usage.map(|(_, usage)| usage).unwrap_or_default();
        Usage { processor_time: usage.processor_time.saturating_sub(self.reported), ..usage }
    }
}

impl Drop for Worker {
    fn drop(&mut self) {
        // Once the process is collected, its number can belong to another process.
        if !self.is_collected {
            let _ = self.process.kill();
            let _ = self.process.wait();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    /// Asks a shell script that reads one request and then runs `reaction`.
    fn ask_shell(reaction: &str) -> Result<Answer, String> {
        let mut command = Command::new("sh");
        command.args(["-c", &format!("read request; {reaction}")]);
        Worker::start(command)?.ask(&json!({"command": "check"}), Duration::from_millis(1500))
    }

    #[test]
    fn answers_are_separated_from_messages() {
        let answer = ask_shell(r#"echo '{"severity":"warning"}'; printf 'printed\036loial {"ok":true}\n'"#).unwrap();
        assert_eq!(answer.value, json!({"ok": true}));
        assert_eq!(answer.messages, [r#"{"severity":"warning"}"#, "printed"]);
    }

    #[test]
    fn silent_and_broken_workers_are_errors() {
        assert!(ask_shell("exec sleep 5").err().unwrap().contains("no answer"));
        assert!(ask_shell("exit 1").err().unwrap().contains("ended"));
        assert!(ask_shell(r"printf '\036loial nonsense\n'").err().unwrap().contains("unreadable"));
    }
}
