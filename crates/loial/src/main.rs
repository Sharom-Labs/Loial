use loial::experiment::{Configuration, Experiment, Method, Recordings};
use loial::facts::write_facts;
use loial::limits::describe_limits;
use loial::module_graph::{ModuleGraph, ModuleIndex};
use loial::plan::{Rounds, count_loaded, plan_same_imports, plan_shared_superset, visible_with};
use loial::recordings::RecordingFile;
use loial::report::report;
use loial_decide::schedule::Machine;
use std::path::Path;
use std::process::ExitCode;

const USAGE: &str = "\
usage:
  loial plan CONFIGURATION                     show how files could share loaded imports
  loial limits CONFIGURATION COSTS CORES MEGABYTES
                                               show how long a build takes at least, and what limits it
  loial experiment CONFIGURATION RUN METHOD [record | replay]
                                               check the files in one way, and write the results to OUTPUT/RUN
  loial facts CONFIGURATION RUN...             write down what the compiled files of runs say
  loial report CONFIGURATION REFERENCE RUN...  compare what runs cost and, after `facts`, what they have proved
  loial show FILE                              print a file of recordings

methods: standard, saved-header, worker-per-file, same-imports, shared-superset, exact-imports, kept-states";

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let arguments: Vec<&str> = arguments.iter().map(String::as_str).collect();
    match run(&arguments) {
        Ok(text) => {
            print!("{text}");
            ExitCode::SUCCESS
        }
        Err(problem) => {
            eprintln!("loial: {problem}");
            ExitCode::FAILURE
        }
    }
}

fn run(arguments: &[&str]) -> Result<String, String> {
    match arguments {
        ["plan", configuration] => describe_plans(&Configuration::read(Path::new(configuration))?),
        ["limits", configuration, costs, cores, megabytes] => {
            let number = |text: &str| text.parse::<u64>().map_err(|_| format!("{text} is not a number"));
            let machine = Machine { cores: number(cores)?, megabytes: number(megabytes)? };
            describe_limits(&Configuration::read(Path::new(configuration))?, Path::new(costs), machine)
        }
        ["experiment", configuration, name, method, recordings @ ..] => {
            let method = Method::from_name(method).ok_or_else(|| format!("there is no method {method}\n{USAGE}"))?;
            let recordings = match recordings {
                [] => Recordings::Off,
                ["record"] => Recordings::Record,
                ["replay"] => Recordings::Replay,
                _ => return Err(USAGE.into()),
            };
            Experiment::run(&Configuration::read(Path::new(configuration))?, name, method, recordings)?;
            Ok(String::new())
        }
        ["facts", configuration, runs @ ..] => {
            let runs: Vec<String> = runs.iter().map(|name| name.to_string()).collect();
            write_facts(&Configuration::read(Path::new(configuration))?, &runs)?;
            Ok(String::new())
        }
        ["report", configuration, reference, others @ ..] => {
            let others: Vec<String> = others.iter().map(|name| name.to_string()).collect();
            report(&Configuration::read(Path::new(configuration))?.output, reference, &others)
        }
        ["show", file] => Ok(RecordingFile::read(Path::new(file))?.to_string()),
        _ => Err(USAGE.into()),
    }
}

fn describe_plans(configuration: &Configuration) -> Result<String, String> {
    let graph = ModuleGraph::read(&configuration.source_roots, &configuration.modules)?;
    let files: Vec<ModuleIndex> = configuration.modules.iter().filter_map(|module| graph.find(module)).collect();
    let mut text = format!("{} files, {} modules with everything they import\n", files.len(), graph.modules.len());
    text.push_str(&describe(&graph, "same imports", &plan_same_imports(&graph, &files)));
    let shared = plan_shared_superset(&graph, &files, configuration.extra_modules);
    text.push_str(&describe(&graph, &format!("up to {} extra modules", configuration.extra_modules), &shared));
    Ok(text)
}

fn describe(graph: &ModuleGraph, name: &str, rounds: &Rounds) -> String {
    let groups: Vec<_> = rounds.iter().flatten().collect();
    let loaded: usize = groups.iter().map(|group| count_loaded(&visible_with(graph, &group.header))).sum();
    let largest = groups.iter().map(|group| group.files.len()).max().unwrap_or(0);
    let alone = groups.iter().filter(|group| group.files.len() == 1).count();
    format!(
        "{name}: {} rounds, {} loads of {loaded} modules in total, {alone} files alone, largest group {largest}\n",
        rounds.len(),
        groups.len(),
    )
}
