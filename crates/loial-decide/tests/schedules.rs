//! What a schedule promises, checked on random projects.

use loial_decide::schedule::{
    Cost, Machine, critical_chain, guess_cost, lower_bounds, remaining_chains, saved_by_split, simulate,
};

mod random;
use random::Random;

struct Case {
    imports: Vec<Vec<usize>>,
    costs: Vec<Cost>,
    machine: Machine,
}

fn random_case(random: &mut Random) -> Case {
    let size = 1 + random.below(25);
    let cost = |random: &mut Random| Cost {
        milliseconds: random.below(100) as u64,
        cores: 1 + random.below(6) as u64,
        megabytes: random.below(3000) as u64,
    };
    Case {
        imports: (0..size).map(|file| random.some_below(file, 3)).collect(),
        costs: (0..size).map(|_| cost(random)).collect(),
        machine: Machine { cores: 1 + random.below(8) as u64, megabytes: 1000 + random.below(4000) as u64 },
    }
}

fn for_random_cases(check: impl Fn(Case)) {
    for seed in 1..=3000 {
        check(random_case(&mut Random(seed)));
    }
}

#[test]
fn every_file_runs_once_after_its_imports_and_within_the_limits() {
    for_random_cases(|case| {
        let timeline = simulate(&case.imports, &case.costs, case.machine).unwrap();
        for (file, imports) in case.imports.iter().enumerate() {
            let cost = case.costs[file].on(case.machine);
            assert_eq!(timeline.ends[file], timeline.starts[file] + cost.milliseconds);
            assert!(imports.iter().all(|&import| timeline.ends[import] <= timeline.starts[file]));
            // The use can only grow when a file starts, so these are the only moments to look at.
            let now = timeline.starts[file];
            let running = (0..case.costs.len()).filter(|&f| timeline.starts[f] <= now && now < timeline.ends[f]);
            let running: Vec<Cost> = running.map(|f| case.costs[f].on(case.machine)).collect();
            assert!(running.iter().map(|cost| cost.cores).sum::<u64>() <= case.machine.cores);
            assert!(running.iter().map(|cost| cost.megabytes).sum::<u64>() <= case.machine.megabytes);
        }
        assert_eq!(timeline.total, timeline.ends.iter().copied().max().unwrap());
    });
}

#[test]
fn no_schedule_beats_the_lower_bounds() {
    for_random_cases(|case| {
        let total = simulate(&case.imports, &case.costs, case.machine).unwrap().total;
        let (chain, work) = lower_bounds(&case.imports, &case.costs, case.machine);
        assert!(total >= chain && total >= work);
    });
}

/// With one core per file and enough memory, starting whatever is ready can't take longer than both bounds together.
#[test]
fn simple_files_stay_below_the_sum_of_the_bounds() {
    for_random_cases(|mut case| {
        for cost in &mut case.costs {
            *cost = Cost { cores: 1, megabytes: 0, ..*cost };
        }
        let total = simulate(&case.imports, &case.costs, case.machine).unwrap().total;
        let (chain, work) = lower_bounds(&case.imports, &case.costs, case.machine);
        assert!(total <= chain + work + 1);
    });
}

#[test]
fn the_critical_chain_is_a_chain_with_the_longest_time() {
    for_random_cases(|case| {
        let milliseconds: Vec<u64> = case.costs.iter().map(|cost| cost.milliseconds).collect();
        let chain = critical_chain(&case.imports, &milliseconds);
        assert!(chain.windows(2).all(|pair| case.imports[pair[1]].contains(&pair[0])));
        let longest = remaining_chains(&case.imports, &milliseconds).into_iter().max().unwrap();
        assert_eq!(chain.iter().map(|&file| milliseconds[file]).sum::<u64>(), longest);
        for file in 0..milliseconds.len() {
            let saved = saved_by_split(&case.imports, &milliseconds, file);
            assert!(saved <= milliseconds[file] / 2);
            assert!(saved == 0 || chain.contains(&file), "only files on every longest chain can shorten it");
        }
    });
}

#[test]
fn guesses_follow_the_middle_of_similar_files() {
    assert_eq!(guess_cost(10, &[]), None);
    assert_eq!(guess_cost(10, &[(1, 2)]), Some(20));
    assert_eq!(guess_cost(10, &[(1, 1), (1, 3), (1, 1000)]), Some(30));
    assert_eq!(guess_cost(10, &[(0, 5), (2, 4), (4, 8), (100, 100)]), Some(20));
}
