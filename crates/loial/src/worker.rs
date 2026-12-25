//! Talking to a resident Lean worker.
//!
//! The protocol has one JSON object per line in each direction. Answers come in any order, so each has the `id` of its
//! request. A worker marks them with `ANSWER_MARK`; any other line was printed by code that a file runs.

use crate::usage::{Usage, usage_of, wait_with_usage};
use serde_json::Value;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{Receiver, RecvTimeoutError, channel};
use std::time::{Duration, Instant};

const ANSWER_MARK: &str = "\u{1e}loial ";

/// Marks what a quick check says about one command, before its answer.
const COMMAND_MARK: &str = "\u{1e}loial-command ";

pub enum Event {
    Answer(Value),
    Command(Value),
    /// Printed by code that a file runs.
    Printed(String),
}

pub struct Answer {
    pub value: Value,
    /// Lines that were printed since the answer before, by any of the files.
    pub printed: Vec<String>,
}

impl Answer {
    pub fn id(&self) -> Option<u64> {
        self.value["id"].as_u64()
    }

    pub fn error(&self) -> Option<&str> {
        self.value["error"].as_str()
    }
}

pub struct Worker {
    process: Child,
    input: ChildStdin,
    lines: Receiver<String>,
    /// Came in the same line as something else.
    next: Option<Event>,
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
        Ok(Worker { process, input, lines, next: None, is_collected: false })
    }

    /// Sends a request, and doesn't wait. After an error here or in `receive`, the worker can't be used anymore.
    pub fn send(&mut self, request: &Value) -> Result<(), String> {
        writeln!(self.input, "{request}").and_then(|()| self.input.flush()).map_err(|_| "the worker has ended".into())
    }

    /// Waits for whatever comes next. `None` if nothing came in time.
    pub fn next_event(&mut self, time_limit: Duration) -> Result<Option<Event>, String> {
        if let Some(event) = self.next.take() {
            return Ok(Some(event));
        }
        let line = match self.lines.recv_timeout(time_limit) {
            Ok(line) => line,
            Err(RecvTimeoutError::Timeout) => return Ok(None),
            Err(RecvTimeoutError::Disconnected) => return Err("the worker ended without an answer".into()),
        };
        // Code that a file runs can print without a line end, so a mark needn't start the line.
        let (before, event) = if let Some((before, value)) = line.split_once(ANSWER_MARK) {
            (before, Event::Answer(read_value(value)?))
        } else if let Some((before, value)) = line.split_once(COMMAND_MARK) {
            (before, Event::Command(read_value(value)?))
        } else {
            return Ok(Some(Event::Printed(line)));
        };
        if before.is_empty() {
            return Ok(Some(event));
        }
        self.next = Some(event);
        Ok(Some(Event::Printed(before.into())))
    }

    /// Waits for the next answer.
    pub fn receive(&mut self, time_limit: Duration) -> Result<Answer, String> {
        let start = Instant::now();
        let mut printed = Vec::new();
        loop {
            match self.next_event(time_limit.saturating_sub(start.elapsed()))? {
                Some(Event::Answer(value)) => return Ok(Answer { value, printed }),
                Some(Event::Printed(line)) => printed.push(line),
                Some(Event::Command(_)) => {}
                None => return Err("the worker didn't answer in time".into()),
            }
        }
    }

    /// Sends a request and waits for its answer, when nothing else is running.
    pub fn ask(&mut self, request: &Value, time_limit: Duration) -> Result<Answer, String> {
        self.send(request)?;
        let answer = self.receive(time_limit)?;
        match answer.error() {
            Some(problem) => Err(problem.into()),
            None => Ok(answer),
        }
    }

    pub fn process_id(&self) -> u32 {
        self.process.id()
    }

    /// What the process has used so far.
    pub fn usage(&self) -> Usage {
        usage_of(self.process.id()).unwrap_or_default()
    }

    /// Ends the worker and returns what it used. It keeps nothing that is worth saving, so it needn't end by itself.
    pub fn stop(mut self) -> Usage {
        let _ = self.process.kill();
        let usage = wait_with_usage(&mut self.process);
        self.is_collected = usage.is_ok();
        usage.map(|(_, usage)| usage).unwrap_or_default()
    }
}

fn read_value(text: &str) -> Result<Value, String> {
    serde_json::from_str(text).map_err(|problem| format!("unreadable answer: {problem}"))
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
        let reaction = r#"echo '{"severity":"warning"}'; printf 'printed\036loial {"ok":true}\n'"#;
        let answer = ask_shell(reaction).unwrap();
        assert_eq!(answer.value, json!({"ok": true}));
        assert_eq!(answer.printed, [r#"{"severity":"warning"}"#, "printed"]);
    }

    #[test]
    fn silent_and_broken_workers_are_errors() {
        assert!(ask_shell("exec sleep 5").err().unwrap().contains("in time"));
        assert!(ask_shell("exit 1").err().unwrap().contains("ended"));
        assert!(ask_shell(r#"printf '\036loial {"error":"broken"}\n'"#).err().unwrap().contains("broken"));
        assert!(ask_shell(r"printf '\036loial nonsense\n'").err().unwrap().contains("unreadable"));
    }
}
