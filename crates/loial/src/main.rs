use loial::answer::Style;
use loial::build::{Asker, BuildRequest, Kept, Targets, build, recordings_folder};
use loial::experiment::{Configuration, Experiment, Method, Recorded};
use loial::facts::write_facts;
use loial::jobs::take_argument;
use loial::limits::describe_limits;
use loial::machine_settings::MachineSettings;
use loial::recordings::RecordingFile;
use loial::report::report;
use loial::resident::{self, Question};
use loial::settings::{Settings, project_root};
use loial::summary::{summary_to_json, summary_to_text};
use loial_decide::schedule::Machine;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Duration;

const USAGE: &str = "\
Loial checks and builds Lean 4 projects that use Lake.

usage:
  loial check [OPTIONS] [FILE...]    check files that are being edited, and everything that they import.
                                     Without files: all that differ from the last commit.
      --importers                    also check the files that import the given ones and see a change
      --fresh                        run the text of every proof, and reuse none
      --strict                       reject `sorry` and axioms that aren't allowed
      --limit SECONDS                for each command of a file (default 60)
      --full                         show long messages completely, and warnings
      --json                         for programs
  loial build [OPTIONS] [FILE...]    build the project, or only these files and what they import.
                                     It writes the compiled files that Lake expects.
      --since COMMIT                 build the files that differ from a commit, and what they import
      --importers                    also build what imports the files
      --fresh                        replay no proofs, and build files again that have replayed ones
      --strict                       fail if anything has `sorry` or an axiom that isn't allowed
      --recordings proofs|searches   record finished proofs (default), which replay fastest, or only what searches
                                     found, which takes little room
      --recordings-from FOLDER       also replay what another checkout of the project has recorded
      --json                         for programs
  loial stop [FOLDER | --all]        end what runs in the background for a project, or everything
  loial settings                     print the settings that count, as a file with comments
  loial help development             show the commands for work on Loial itself
options:
  -j N, --jobs N                     use at most N cores. Otherwise the variable LOIAL_JOBS counts, then `jobs` in the
                                     project's loial.toml, and then the machine's cores
  -V, --version                      show the version of Loial, and the commit that it was built from
  -h, --help                         show this
exit codes:
  0  no errors. Only with --strict does this also mean proved. Otherwise, the output names what has `sorry` or an axiom
     that isn't allowed
  1  rejected by Lean, or, with --strict, not proved
  2  not checked";

const DEVELOPMENT_USAGE: &str = "\
Commands for work on Loial itself. They can change at any time.

usage:
  loial experiment CONFIGURATION RUN standard | loial [--recordings proofs | searches]
                                     check the files, and write the results to OUTPUT/RUN. Without the option,
                                     \"recordings\" in the configuration counts.
  loial facts CONFIGURATION RUN...   write down what the compiled files of runs say
  loial report CONFIGURATION REFERENCE RUN...
                                     compare what runs cost and, after `facts`, what they have proved.
                                     Exit code: 1 if that isn't the same
  loial limits CONFIGURATION COSTS CORES MEGABYTES
                                     show how long a build takes at least, and what limits it
  loial show FILE                    print a file of recordings";

/// What to say about a command that isn't there.
fn unknown(arguments: &[&str]) -> String {
    let command =
        arguments.first().map_or(String::new(), |command| format!("there is no command {command} of this form. "));
    format!("{command}`loial --help` shows all commands")
}

fn main() -> ExitCode {
    let mut arguments: Vec<String> = std::env::args().skip(1).collect();
    if arguments == ["help", "development"] {
        println!("{DEVELOPMENT_USAGE}");
        return ExitCode::SUCCESS;
    }
    let asks_for_help = |argument: &String| ["-h", "--help"].contains(&argument.as_str());
    if arguments.iter().any(asks_for_help) || arguments.is_empty() || arguments == ["help"] {
        println!("{USAGE}");
        return ExitCode::SUCCESS;
    }
    if arguments.iter().any(|argument| ["-V", "--version"].contains(&argument.as_str())) {
        println!("loial {}{}", env!("CARGO_PKG_VERSION"), env!("LOIAL_COMMIT"));
        return ExitCode::SUCCESS;
    }
    let result = take_argument(&mut arguments).and_then(|jobs| {
        let arguments: Vec<&str> = arguments.iter().map(String::as_str).collect();
        run(&arguments, jobs.as_deref())
    });
    match result {
        Ok(code) => ExitCode::from(code),
        Err(problem) => {
            eprintln!("loial: {problem}");
            // No result. 1 would say that a file is wrong.
            ExitCode::from(2)
        }
    }
}

/// Where the checkout to which a folder belongs has its recordings.
fn recordings_of(folder: &Path) -> Result<PathBuf, String> {
    let folder = folder.canonicalize().map_err(|problem| format!("{}: {problem}", folder.display()))?;
    let recordings = recordings_folder(&project_root(&folder.join("file"))?);
    if recordings.is_dir() { Ok(recordings) } else { Err(format!("there are no recordings in {}", folder.display())) }
}

fn build_command(arguments: &[&str], jobs: Option<&str>) -> Result<u8, String> {
    let (mut files, mut since, mut importers, mut recordings) = (Vec::new(), None, false, None);
    let (mut json, mut fresh, mut strict, mut other) = (false, false, false, None);
    let mut arguments = arguments.iter();
    while let Some(&argument) = arguments.next() {
        let mut value = || arguments.next().copied().ok_or_else(|| format!("{argument} needs a value"));
        match argument {
            "--since" => since = Some(value()?.to_string()),
            "--recordings" => recordings = Some(value()?),
            "--recordings-from" => other = Some(value()?),
            "--importers" => importers = true,
            "--fresh" => fresh = true,
            "--strict" => strict = true,
            "--json" => json = true,
            _ if argument.starts_with('-') => {
                return Err(format!("unknown option {argument}. `loial --help` shows all"));
            }
            _ => files.push(PathBuf::from(argument)),
        }
    }
    let here = std::env::current_dir().map_err(|problem| problem.to_string())?;
    // A given file says which project is meant.
    let start = files.first().map_or_else(|| here.join("file"), |file| here.join(file));
    let root = project_root(&start)?.canonicalize().map_err(|problem| problem.to_string())?;
    let targets = match (since, files.is_empty()) {
        (Some(_), false) => return Err("name files or a commit, not both".into()),
        (Some(commit), true) => Targets::Since(commit),
        (None, false) => Targets::Files(files),
        (None, true) => Targets::Default,
    };
    if fresh && other.is_some() {
        return Err("--fresh replays nothing, so --recordings-from can't be used with it".into());
    }
    let recordings_from = other.map(|folder| recordings_of(&here.join(folder))).transpose()?;
    let mut settings = Settings::read(&root, jobs)?;
    settings.strict |= strict;
    let recorded = Recorded::choose(recordings)?;
    let request = BuildRequest { root, targets, importers, recordings: recorded, recordings_from, fresh, settings };
    // A build of everything can need all the memory that it may have, and nobody waits for the next one.
    if !importers && !matches!(request.targets, Targets::Default) {
        return resident::build(&request, recordings, &here, json);
    }
    let asker = Asker { say: &|line| eprintln!("loial: {line}"), stop_reason: &|| None };
    let summary = build(&request, &mut Kept::default(), &asker)?;
    let text = if json { summary_to_json(&summary) } else { summary_to_text(&summary, &here) };
    println!("{text}");
    Ok(summary.exit_code())
}

fn run(arguments: &[&str], jobs: Option<&str>) -> Result<u8, String> {
    match arguments {
        ["check", arguments @ ..] => Ok(resident::check(&question(arguments, jobs)?)),
        ["build", arguments @ ..] => build_command(arguments, jobs),
        ["settings"] => {
            print!("{}", MachineSettings::read()?);
            Ok(0)
        }
        ["stop"] => run(&["stop", "."], jobs),
        ["stop", "--all"] => {
            if resident::stop_servers()? == 0 {
                eprintln!("loial: no server is running");
            }
            Ok(0)
        }
        ["stop", folder] => {
            let folder = Path::new(folder).canonicalize().map_err(|problem| format!("{folder}: {problem}"))?;
            resident::stop(&project_root(&folder.join("file"))?).map(|()| 0)
        }
        ["report", configuration, reference, others @ ..] => {
            let others: Vec<String> = others.iter().map(|name| name.to_string()).collect();
            let configuration = Configuration::read(Path::new(configuration), jobs, None)?;
            let (text, is_same) = report(&configuration.output, reference, &others)?;
            print!("{text}");
            Ok(u8::from(!is_same))
        }
        // For `loial check` itself.
        ["serve", root] => resident::serve(Some(Path::new(root))).map(|()| 0),
        ["serve"] => resident::serve(None).map(|()| 0),
        _ => {
            print!("{}", report_on(arguments, jobs)?);
            Ok(0)
        }
    }
}

fn question(arguments: &[&str], jobs: Option<&str>) -> Result<Question, String> {
    let mut question = Question {
        files: Vec::new(),
        limit: Duration::from_secs(60),
        fresh: false,
        strict: false,
        importers: false,
        jobs: jobs.map(String::from),
        style: Style::default(),
    };
    let mut arguments = arguments.iter();
    while let Some(&argument) = arguments.next() {
        match argument {
            "--fresh" => question.fresh = true,
            "--strict" => question.strict = true,
            "--importers" => question.importers = true,
            "--full" => question.style.full = true,
            "--json" => question.style.json = true,
            "--limit" => {
                let seconds = arguments.next().and_then(|text| text.parse().ok()).filter(|seconds| *seconds > 0);
                question.limit = Duration::from_secs(seconds.ok_or("--limit needs a number of seconds")?);
            }
            _ if argument.starts_with('-') => {
                return Err(format!("unknown option {argument}. `loial --help` shows all"));
            }
            file => question.files.push(file.into()),
        }
    }
    Ok(question)
}

fn report_on(arguments: &[&str], jobs: Option<&str>) -> Result<String, String> {
    match arguments {
        ["limits", configuration, costs, cores, megabytes] => {
            let number = |text: &str| text.parse::<u64>().map_err(|_| format!("{text} is not a number"));
            let machine = Machine { cores: number(cores)?, megabytes: number(megabytes)? };
            describe_limits(&Configuration::read(Path::new(configuration), jobs, None)?, Path::new(costs), machine)
        }
        ["experiment", configuration, name, method, options @ ..] => {
            let recordings = match options {
                [] => None,
                ["--recordings", recordings] => Some(*recordings),
                _ => return Err(DEVELOPMENT_USAGE.into()),
            };
            let method =
                Method::from_name(method).ok_or_else(|| format!("there is no method {method}\n{DEVELOPMENT_USAGE}"))?;
            Experiment::run(&Configuration::read(Path::new(configuration), jobs, recordings)?, name, method)?;
            Ok(String::new())
        }
        ["facts", configuration, runs @ ..] => {
            let runs: Vec<String> = runs.iter().map(|name| name.to_string()).collect();
            write_facts(&Configuration::read(Path::new(configuration), jobs, None)?, &runs)?;
            Ok(String::new())
        }
        ["show", file] => Ok(RecordingFile::read(Path::new(file))?.to_string()),
        _ => Err(unknown(arguments)),
    }
}
