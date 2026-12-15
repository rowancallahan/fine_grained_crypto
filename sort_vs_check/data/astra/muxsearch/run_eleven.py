"""Resume the 36 exact-seven size-eleven cubes with one solver at a time."""

import argparse
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
from itertools import combinations
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from time import monotonic

import pysat


BASE_FLAGS = ("11", "--projections", "--single-readers", "--exact-seven")
CUBES = tuple(combinations(range(1, 10), 2))
RESULT = re.compile(r"^(True|False|None) \{.*\}$", re.MULTILINE)


def timestamp():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def append_record(log, record):
    with log.open("a", encoding="utf-8") as stream:
        stream.write(json.dumps(record, sort_keys=True) + "\n")
        stream.flush()
        os.fsync(stream.fileno())


def prior_results(log, configuration):
    if not log.exists():
        return set(), False, Counter()
    done = set()
    found = False
    attempts = Counter()
    for line in log.read_text(encoding="utf-8").splitlines():
        record = json.loads(line)
        if record.get("configuration") != configuration:
            continue
        if record.get("event") == "cube":
            attempts[tuple(record["cube"])] += 1
        if record.get("result") == "unsat":
            done.add(tuple(record["cube"]))
        elif record.get("result") == "sat":
            found = True
    return done, found, attempts


def run_parser(description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--log", type=Path, required=True)
    parser.add_argument("--seconds", type=float, default=360)
    parser.add_argument("--budget", type=int, default=500000)
    return parser


def run_cubes(base_flags, cubes, args, parser, cube_flags=None):
    if cube_flags is None:
        cube_flags = lambda cube: ("--nonfresh-slots", *map(str, cube))
    if args.seconds <= 0 or args.budget <= 0:
        parser.error("The time and conflict budgets must be positive.")

    assert len(cubes) == len(set(cubes))
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    script = Path(__file__).with_name("five.py").resolve()
    configuration = {
        "encoder_sha256": sha256(script.read_bytes()).hexdigest(),
        "flags": list(base_flags),
        "python_sat": pysat.__version__,
        "solver": "cadical195",
    }
    done, found, attempts = prior_results(args.log, configuration)
    if found:
        print("A checked SAT witness is already recorded.", flush=True)
        return
    remaining = sorted((cube for cube in cubes if cube not in done), key=attempts.__getitem__)
    append_record(args.log, {
        "event": "start", "configuration": configuration, "cpu": cpu,
        "started_utc": timestamp(), "seconds": args.seconds, "conflict_budget": args.budget,
        "coverage": len(cubes), "previous_unsat": len(done),
        "certificate_status": "No UNSAT certificates emitted or checked.",
    })
    deadline = monotonic() + args.seconds
    for cube in remaining:
        available = deadline - monotonic()
        if available <= 0:
            break
        flags = [*base_flags, *cube_flags(cube), "--budget", str(args.budget)]
        started, start_utc = monotonic(), timestamp()
        returncode = None
        try:
            run = subprocess.run([sys.executable, "-B", str(script), *flags],
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 text=True, timeout=available, check=False)
            stdout, returncode = run.stdout, run.returncode
            match = RESULT.search(stdout) if returncode == 0 else None
            result = {"True": "sat", "False": "unsat", "None": "unknown"}.get(
                match[1] if match else None, "error"
            )
            if result == "sat" and "witness:" not in stdout:
                result = "error"
        except subprocess.TimeoutExpired as error:
            stdout = error.stdout or ""
            if isinstance(stdout, bytes):
                stdout = stdout.decode(errors="replace")
            result = "timeout"
        elapsed = round(monotonic() - started, 3)
        append_record(args.log, {
            "event": "cube", "configuration": configuration, "cube": list(cube),
            "flags": flags, "started_utc": start_utc, "elapsed_seconds": elapsed,
            "result": result, "returncode": returncode, "output": stdout,
            "certificate_status": "No UNSAT certificate." if result == "unsat" else None,
        })
        print(f"{cube}: {result} in {elapsed:.3f}s", flush=True)
        if result == "unsat":
            done.add(cube)
        elif result == "sat":
            print(stdout, end="", flush=True)
            found = True
            break
        elif result in ("error", "timeout"):
            break

    append_record(args.log, {
        "event": "finish", "configuration": configuration,
        "finished_utc": timestamp(), "unsat": len(done), "sat": found,
        "unresolved": len(cubes) - len(done) - int(found),
    })
    print(f"Coverage: {len(done)}/{len(cubes)} UNSAT; checked SAT witness: {found}.", flush=True)


if __name__ == "__main__":
    parser = run_parser(__doc__)
    assert len(CUBES) == 36
    run_cubes(BASE_FLAGS, CUBES, parser.parse_args(), parser)
