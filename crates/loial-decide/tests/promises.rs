//! The promises of the crate, checked on random projects.

use loial_decide::{Build, File, State, rounds_before};

mod random;
use random::Random;

const FACTS: usize = 12;

struct Project {
    imports: Vec<Vec<usize>>,
    uses: Vec<Vec<usize>>,
    is_new: Vec<bool>,
}

fn random_project(random: &mut Random) -> Project {
    let size = 1 + random.below(15);
    Project {
        imports: (0..size).map(|file| random.some_below(file, 3)).collect(),
        uses: (0..size).map(|_| random.some_below(FACTS, 4)).collect(),
        is_new: (0..size).map(|_| random.below(5) == 0).collect(),
    }
}

/// Everything that each file imports, directly or not.
fn all_imports(imports: &[Vec<usize>]) -> Vec<Vec<bool>> {
    let mut reached: Vec<Vec<bool>> = Vec::new();
    for direct in imports {
        let mut row = vec![false; imports.len()];
        for &import in direct {
            row[import] = true;
            (0..imports.len()).filter(|&further| reached[import][further]).for_each(|further| row[further] = true);
        }
        reached.push(row);
    }
    reached
}

/// Runs a build to its end. The running files finish in random order, and each reports random changes.
/// Returns the final states, and the changes that each file reported.
fn run(project: &Project, random: &mut Random, failures: bool) -> (Vec<State>, Vec<Vec<usize>>) {
    let size = project.imports.len();
    let files = (0..size).map(|file| File {
        imports: project.imports[file].clone(),
        is_new: project.is_new[file],
        uses: project.uses[file].clone(),
    });
    let mut build = Build::new(files.collect(), FACTS).unwrap();
    let needed = all_imports(&project.imports);
    let mut reported = vec![Vec::new(); size];
    let mut running = Vec::new();
    loop {
        build.update();
        for file in (0..size).filter(|&file| build.state(file) == State::Ready).collect::<Vec<_>>() {
            assert!(build.start(file));
            assert!(!build.start(file), "a file starts only once");
            // The second promise: nothing starts before what it needs is done.
            for import in (0..size).filter(|&import| needed[file][import]) {
                assert!(matches!(build.state(import), State::Kept | State::Checked), "{file} started before {import}");
            }
            running.push(file);
        }
        if running.is_empty() {
            break;
        }
        let file = running.swap_remove(random.below(running.len()));
        reported[file] = random.some_below(FACTS, 2);
        assert!(build.finish(file, !failures || random.below(6) > 0, &reported[file]));
    }
    ((0..size).map(|file| build.state(file)).collect(), reported)
}

#[test]
fn a_file_is_rechecked_if_anything_that_it_used_has_changed() {
    for seed in 1..=5000 {
        let mut random = Random(seed);
        let project = random_project(&mut random);
        let (states, reported) = run(&project, &mut random, false);
        let needed = all_imports(&project.imports);
        for file in 0..states.len() {
            let has_changed_use = (0..states.len())
                .any(|import| needed[file][import] && reported[import].iter().any(|f| project.uses[file].contains(f)));
            if has_changed_use || project.is_new[file] {
                assert_eq!(states[file], State::Checked, "file {file}, seed {seed}");
            }
        }
    }
}

#[test]
fn nothing_is_rechecked_without_a_reason() {
    for seed in 1..=5000 {
        let mut random = Random(seed);
        let project = random_project(&mut random);
        let (states, reported) = run(&project, &mut random, false);
        for file in (0..states.len()).filter(|&file| states[file] == State::Checked) {
            let has_reason = reported.iter().flatten().any(|fact| project.uses[file].contains(fact));
            assert!(has_reason || project.is_new[file], "file {file}, seed {seed}");
        }
    }
}

#[test]
fn every_build_ends_also_with_failures() {
    for seed in 1..=5000 {
        let mut random = Random(seed);
        let project = random_project(&mut random);
        // `run` checks the order of the starts, too.
        let (states, _) = run(&project, &mut random, true);
        let is_done = |state: &State| matches!(state, State::Kept | State::Checked | State::Failed);
        assert!(states.iter().all(is_done), "seed {seed}");
        for (file, imports) in project.imports.iter().enumerate() {
            if imports.iter().any(|&import| states[import] == State::Failed) {
                assert_eq!(states[file], State::Failed, "file {file}, seed {seed}");
            }
        }
    }
}

#[test]
fn a_file_comes_in_a_later_round_than_the_requested_files_that_it_needs() {
    for seed in 1..=5000 {
        let mut random = Random(seed);
        let project = random_project(&mut random);
        let rounds = rounds_before(&project.imports, &project.is_new);
        for (file, needed) in all_imports(&project.imports).iter().enumerate() {
            for import in (0..rounds.len()).filter(|&import| needed[import] && project.is_new[import]) {
                assert!(rounds[import] < rounds[file], "file {file} and {import}, seed {seed}");
            }
        }
    }
}

#[test]
fn wrong_input_is_refused() {
    let file = |imports: &[usize], uses: &[usize]| File { imports: imports.into(), is_new: true, uses: uses.into() };
    assert!(Build::new(vec![file(&[0], &[])], 1).is_none());
    assert!(Build::new(vec![file(&[], &[1])], 1).is_none());
    let mut build = Build::new(vec![file(&[], &[0])], 1).unwrap();
    assert!(!build.finish(0, true, &[]), "it hasn't started");
    assert!(!build.start(0), "nothing is decided yet");
    build.update();
    assert!(build.start(0));
    assert!(!build.finish(0, true, &[1]), "there is no such fact");
    assert!(build.finish(0, true, &[0]));
}
