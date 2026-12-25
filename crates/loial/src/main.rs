use loial::experiment::{Configuration, Experiment, Method};
use loial::facts::write_facts;
use loial::jobs::take_argument;
use loial::limits::describe_limits;
use loial::recordings::RecordingFile;
use loial::report::report;
use loial::resident::{self, Question};
use loial::settings::project_root;
use loial_decide::schedule::Machine;
use std::path::Path;
use std::process::ExitCode;
use std::time::Duration;

const USAGE: &str = "\
usage:
  loial check [--fresh] [--only] [--limit SECONDS] FILE...
                                               check files while you edit them, and then the files that import them.
                                               --fresh reuses no proofs, --only leaves out the other files, and --limit
                                               is for each command of a file (default 60).
                                               The exit code is 0 if everything passed, 1 if something is wrong, and
                                               2 if there is no result
  loial stop [FOLDER]                          end the resident process of a project
  loial limits CONFIGURATION COSTS CORES MEGABYTES
                                               show how long a build takes at least, and what limits it
  loial experiment CONFIGURATION RUN standard | loial
                                               check the files, and write the results to OUTPUT/RUN
  loial facts CONFIGURATION RUN...             write down what the compiled files of runs say
  loial report CONFIGURATION REFERENCE RUN...  compare what runs cost and, after `facts`, what they have proved
  loial show FILE                              print a file of recordings
options:
  -j N, --jobs N                               use at most N cores in total. Otherwise the variable LOIAL_JOBS counts,
                                               then \"jobs\" in the configuration, and then the machine's cores";

fn main() -> ExitCode {
    let mut arguments: Vec<String> = std::env::args().skip(1).collect();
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

fn run(arguments: &[&str], jobs: Option<&str>) -> Result<u8, String> {
    match arguments {
        ["check", arguments @ ..] => resident::check(&question(arguments, jobs)?),
        ["stop"] => run(&["stop", "."], jobs),
        ["stop", folder] => {
            let folder = Path::new(folder).canonicalize().map_err(|problem| format!("{folder}: {problem}"))?;
            resident::stop(&project_root(&folder.join("file"))?).map(|()| 0)
        }
        // For `loial check` itself.
        ["serve", root] => resident::serve(Path::new(root)).map(|()| 0),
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
        dependents: true,
        jobs: jobs.map(String::from),
    };
    let mut arguments = arguments.iter();
    while let Some(&argument) = arguments.next() {
        match argument {
            "--fresh" => question.fresh = true,
            "--only" => question.dependents = false,
            "--limit" => {
                let seconds = arguments.next().and_then(|text| text.parse().ok()).filter(|seconds| *seconds > 0);
                question.limit = Duration::from_secs(seconds.ok_or("--limit needs a number of seconds")?);
            }
            _ if argument.starts_with('-') => return Err(format!("there is no option {argument}\n{USAGE}")),
            file => question.files.push(file.into()),
        }
    }
    if question.files.is_empty() { Err(USAGE.into()) } else { Ok(question) }
}

fn report_on(arguments: &[&str], jobs: Option<&str>) -> Result<String, String> {
    match arguments {
        ["limits", configuration, costs, cores, megabytes] => {
            let number = |text: &str| text.parse::<u64>().map_err(|_| format!("{text} is not a number"));
            let machine = Machine { cores: number(cores)?, megabytes: number(megabytes)? };
            describe_limits(&Configuration::read(Path::new(configuration), jobs)?, Path::new(costs), machine)
        }
        ["experiment", configuration, name, method] => {
            let method = Method::from_name(method).ok_or_else(|| format!("there is no method {method}\n{USAGE}"))?;
            Experiment::run(&Configuration::read(Path::new(configuration), jobs)?, name, method)?;
            Ok(String::new())
        }
        ["facts", configuration, runs @ ..] => {
            let runs: Vec<String> = runs.iter().map(|name| name.to_string()).collect();
            write_facts(&Configuration::read(Path::new(configuration), jobs)?, &runs)?;
            Ok(String::new())
        }
        ["report", configuration, reference, others @ ..] => {
            let others: Vec<String> = others.iter().map(|name| name.to_string()).collect();
            report(&Configuration::read(Path::new(configuration), jobs)?.output, reference, &others)
        }
        ["show", file] => Ok(RecordingFile::read(Path::new(file))?.to_string()),
        _ => Err(USAGE.into()),
    }
}
