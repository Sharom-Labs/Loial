use loial::answer::Style;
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
  loial check [OPTIONS] [FILE...]              check files that are being edited, and the files that import them and name
                                               something that has changed. Without files: all that differ from the
                                               last commit.
      --limit SECONDS                          for each command of a file (default 60)
      --fresh                                  reuse no proofs
      --only                                   leave out the files that import the given ones
      --full                                   show long messages completely, and warnings
      --json                                   for programs
                                               Exit code: 0 checked, 1 rejected by Lean, 2 not checked
  loial stop [FOLDER]                          end the resident process of a project
  loial limits CONFIGURATION COSTS CORES MEGABYTES
                                               show how long a build takes at least, and what limits it
  loial experiment CONFIGURATION RUN standard | loial
                                               check the files, and write the results to OUTPUT/RUN
      --recordings proofs | searches           record finished proofs (default), which replay fastest, or only what
                                               searches found, which takes little room. Without the option,
                                               \"recordings\" in the configuration counts.
  loial facts CONFIGURATION RUN...             write down what the compiled files of runs say
  loial report CONFIGURATION REFERENCE RUN...  compare what runs cost and, after `facts`, what they have proved
                                               Exit code: 1 if that isn't the same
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
        ["check", arguments @ ..] => Ok(resident::check(&question(arguments, jobs)?)),
        ["stop"] => run(&["stop", "."], jobs),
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
        style: Style::default(),
    };
    let mut arguments = arguments.iter();
    while let Some(&argument) = arguments.next() {
        match argument {
            "--fresh" => question.fresh = true,
            "--only" => question.dependents = false,
            "--full" => question.style.full = true,
            "--json" => question.style.json = true,
            "--limit" => {
                let seconds = arguments.next().and_then(|text| text.parse().ok()).filter(|seconds| *seconds > 0);
                question.limit = Duration::from_secs(seconds.ok_or("--limit needs a number of seconds")?);
            }
            _ if argument.starts_with('-') => return Err(format!("there is no option {argument}\n{USAGE}")),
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
                _ => return Err(USAGE.into()),
            };
            let method = Method::from_name(method).ok_or_else(|| format!("there is no method {method}\n{USAGE}"))?;
            Experiment::run(&Configuration::read(Path::new(configuration), jobs, recordings)?, name, method)?;
            Ok(String::new())
        }
        ["facts", configuration, runs @ ..] => {
            let runs: Vec<String> = runs.iter().map(|name| name.to_string()).collect();
            write_facts(&Configuration::read(Path::new(configuration), jobs, None)?, &runs)?;
            Ok(String::new())
        }
        ["show", file] => Ok(RecordingFile::read(Path::new(file))?.to_string()),
        _ => Err(USAGE.into()),
    }
}
