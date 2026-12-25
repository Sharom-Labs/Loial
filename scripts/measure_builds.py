#!/usr/bin/env python3
"""Measures the commands that people run, on chosen files: `lake build`, and `loial build` without and with recordings.

    python3 scripts/measure_builds.py LIST --folder PROJECT [-j CORES] [--loial PROGRAM] [--runs lake,search,replay]

LIST is as for `compare_with_lake.py`. Lake must have built the project. For each run, the compiled files of exactly these
modules are taken away, and the command gets their names. Afterward, Lake's files are put back, also after an interruption.

- lake: `lake build MODULE...`, without the artifact cache. Lake has no limit for cores. `LEAN_NUM_THREADS`, here
  `--lake-threads`, is for Lake itself and for each `lean` that it starts, so neither 1 nor 4 means that many cores. The
  result has the cores that were really used.
- search: `loial build --fresh FILE...`, in a new process. It also writes the recordings for the next run.
- replay: `loial build FILE...`, in a new process, too, so that starting costs the same.

The first run has to read more from the disk than the others. `--runs lake,search,replay,lake` shows how much that matters.

Memory is what the processes have for themselves, all together, every half second. A run counts only if exactly the chosen
files were built, in the way that it is about. Otherwise the program ends with an error.
"""

import argparse
import ctypes
import json
import os
import pathlib
import re
import signal
import subprocess
import sys
import threading
import time

from compare_with_lake import Project, read_list

INTERVAL = 0.5
PERIOD = 5.0
system = ctypes.CDLL("/usr/lib/libproc.dylib" if sys.platform == "darwin" else None)


class Timebase(ctypes.Structure):
    _fields_ = [("numerator", ctypes.c_uint32), ("denominator", ctypes.c_uint32)]


def seconds_per_tick():
    base = Timebase()
    ctypes.CDLL(None).mach_timebase_info(ctypes.byref(base))
    return base.numerator / base.denominator / 1e9


def usage(process, tick):
    """Processor time in seconds, and the memory that no other process shares."""
    # `rusage_info_v2`: a name of two words, user, system, wakeups (2), pageins, wired, resident, footprint
    found = (ctypes.c_uint64 * 64)()
    if system.proc_pid_rusage(process, 2, ctypes.byref(found)):
        return None
    return (found[2] + found[3]) * tick, found[9]


def descendants(roots):
    """These processes and all that they have started, each with the name of its program."""
    children, programs = {}, {}
    listed = subprocess.run(["ps", "-axo", "pid=,ppid=,comm="], capture_output=True, text=True, check=True).stdout
    for line in listed.splitlines():
        process, parent, program = line.split(maxsplit=2)
        children.setdefault(int(parent), []).append(int(process))
        programs[int(process)] = program.rsplit("/", 1)[-1]
    found, waiting = set(), list(roots)
    while waiting:
        process = waiting.pop()
        if process not in found:
            found.add(process)
            waiting += children.get(process, [])
    return {process: programs.get(process, "") for process in found}


def resident_of(program, folder):
    """The processes that stay after a command of this program. They belong to no process of ours."""
    found = subprocess.run(["pgrep", "-f", f"{program} serve"], capture_output=True, text=True, check=False).stdout
    return [int(process) for process in found.split() if is_in(int(process), folder)]


def is_in(process, folder):
    found = subprocess.run(["lsof", "-a", "-p", str(process), "-d", "cwd", "-Fn"], capture_output=True, text=True, check=False)
    line = subprocess.run(["ps", "-o", "command=", "-p", str(process)], capture_output=True, text=True, check=False).stdout
    return str(folder) in line or f"n{folder}\n" in found.stdout


def stop_resident(program, folder, environment):
    """Ends the processes of earlier commands, and waits until they are gone, so that the next run doesn't count them."""
    processes = descendants(resident_of(program, folder))
    subprocess.run([program, "stop"], cwd=folder, env=environment, check=False, capture_output=True)
    for _ in range(120):
        if not any(is_running(process) for process in processes) and not resident_of(program, folder):
            return
        time.sleep(0.5)
    sys.exit("the resident process of an earlier command doesn't end")


def is_running(process):
    return subprocess.run(["ps", "-p", str(process)], capture_output=True, check=False).returncode == 0


def measure(command, folder, environment, output, find_others):
    tick = seconds_per_tick()
    used, samples, peak, most_lean, others = {}, [], 0, 0, []
    staying_processes = set()
    done = threading.Event()
    start = time.monotonic()
    with output.open("w") as printed:
        process = subprocess.Popen(command, cwd=folder, env=environment, stdout=printed, stderr=subprocess.STDOUT)

        def sample():
            nonlocal peak, most_lean, others
            while True:
                others = others or find_others()
                memory = 0
                processes = descendants([process.pid, *others])
                most_lean = max(most_lean, sum(program == "lean" for program in processes.values()))
                staying_processes.update(descendants(others))
                for each in processes:
                    if found := usage(each, tick):
                        used[each] = found[0]
                        memory += found[1]
                peak = max(peak, memory)
                samples.append((time.monotonic() - start, sum(used.values())))
                if done.wait(INTERVAL):
                    return

        sampler = threading.Thread(target=sample)
        sampler.start()
        # This includes what the command has started and waited for, however short it was.
        try:
            _, status, own = os.wait4(process.pid, 0)
            code = process.returncode = os.waitstatus_to_exitcode(status)
        except KeyboardInterrupt:
            process.send_signal(signal.SIGINT)
            raise
        finally:
            elapsed = time.monotonic() - start
            done.set()
            sampler.join()
    # A resident process and its worker are nobody's children.
    staying = sum(time for each, time in used.items() if each in staying_processes)
    processor = max(samples[-1][1], own.ru_utime + own.ru_stime + staying)
    most = 0.0
    for place, (moment, before) in enumerate(samples):
        later = next((sample for sample in samples[place:] if sample[0] >= moment + PERIOD), None)
        if later:
            most = max(most, (later[1] - before) / (later[0] - moment))
    return {
        "code": code,
        "elapsedSeconds": round(elapsed, 1),
        "processorSeconds": round(processor, 1),
        "averageCores": round(processor / elapsed, 2),
        "mostCoresOver5Seconds": round(most, 2),
        "peakOwnGigabytes": round(peak / 1e9, 2),
        "mostLeanProcesses": most_lean,
    }


def built_by_lake(output, modules):
    built = set(re.findall(r"^\S+ \[\d+/\d+\] Built (\S+)", output, re.MULTILINE))
    return {module for module in modules if module in built}, {name for name in built if name not in modules}


def check_run(name, log, output, modules):
    """What is wrong with a run, if anything."""
    if name == "lake":
        built, others = built_by_lake(output.read_text(), modules)
        others = {other for other in others if ":" not in other}
        problems = []
        if built != set(modules):
            missing = sorted(set(modules) - built)
            problems.append(f"Lake didn't build {len(missing)} files, such as {missing[0]}")
        return problems + ([f"Lake also built {sorted(others)[:3]}"] if others else [])
    answer = json.loads(next(line for line in output.read_text().splitlines() if line.startswith("{")))
    problems = []
    if not answer["ok"] or answer["built"] != len(modules):
        problems.append(f"{answer['built']} files were built, and not {len(modules)}")
    if answer["checkedByLean"]:
        problems.append(f"{answer['checkedByLean']} files went to lean: {answer['checkedByLeanBecause']}")
    checks = [entry for entry in map(json.loads, log.read_text().splitlines()) if entry["step"] == "check"]
    if {check["module"] for check in checks} != set(modules):
        problems.append("the log has other files")
    searched, replayed = (sum(check[kind] for check in checks) for kind in ("searched", "replayed"))
    print(f"  {searched} proofs searched and recorded, {replayed} replayed")
    if name == "search" and replayed:
        problems.append("proofs were replayed")
    if name == "replay" and (not replayed or searched > replayed / 20):
        problems.append("too many proofs were searched")
    return problems


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("list", type=pathlib.Path)
    parser.add_argument("--folder", type=pathlib.Path, required=True)
    parser.add_argument("--loial", default="loial")
    parser.add_argument("--lake-threads", default="2")
    parser.add_argument("-j", dest="cores", default="4")
    parser.add_argument("--runs", default="lake,search,replay")
    parser.add_argument("--output", type=pathlib.Path, help="a folder for what the commands print, and the results")
    options = parser.parse_args()
    if sys.platform != "darwin":
        sys.exit("the memory and the processor time of all processes are read in macOS's way")
    folder = options.folder.resolve()
    sources = read_list(options.list)
    modules = [source.removesuffix(".lean").replace("/", ".") for source in sources]
    project = Project(folder, sources)
    project.put_back()
    outputs = (options.output or folder / ".lake/build/measure-builds").resolve()
    outputs.mkdir(parents=True, exist_ok=True)
    # Lake may neither read finished files from its cache nor write there.
    environment = os.environ | {"LAKE_ARTIFACT_CACHE": "false", "LAKE_CACHE_DIR": str(outputs / "empty-cache")}
    log = folder / ".lake/build/loial/log.jsonl"
    results, problems = {}, []
    try:
        project.save()
        for number, name in enumerate(options.runs.split(","), 1):
            project.remove()
            stop_resident(options.loial, folder, environment)
            fresh = ["--fresh"] if name == "search" else []
            command = [options.loial, "build", "--json", "-j", options.cores, *fresh, *sources]
            run_environment = environment
            if name == "lake":
                command = ["lake", "build", *modules]
                run_environment = environment | {"LEAN_NUM_THREADS": options.lake_threads}
            log.unlink(missing_ok=True)
            others = (lambda: []) if name == "lake" else (lambda: resident_of(options.loial, folder))
            key = f"{number}-{name}"
            output = outputs / f"{key}.txt"
            results[key] = measure(command, folder, run_environment, output, others)
            print(f"{key}: {json.dumps(results[key])}", flush=True)
            found = check_run(name, log, output, modules)
            if results[key]["averageCores"] > results[key]["mostCoresOver5Seconds"] > 0:
                found.append("the processor time can't be right")
            if results[key]["code"]:
                found.append(f"exit code {results[key]['code']}")
            problems += [f"{name}: {problem}" for problem in found]
            if problems:
                break
    finally:
        project.remove()
        project.put_back()
        stop_resident(options.loial, folder, environment)
    (outputs / "results.json").write_text(json.dumps({"files": len(modules), "results": results, "problems": problems}, indent=1))
    if problems:
        sys.exit("NOT VALID\n" + "\n".join(problems))


if __name__ == "__main__":
    main()
