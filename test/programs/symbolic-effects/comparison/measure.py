#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Run the pinned comparison on preprocessed inputs, one independent process per cell."""

import argparse
import hashlib
import json
import os
import re
import signal
import subprocess
import time
from pathlib import Path


def execute(cmd, dest, cpu):
    # Keep one process per cell. GNU time accounts for startup and descendants.
    env = os.environ.copy()
    for k in (
        "JAVA_TOOL_OPTIONS",
        "JDK_JAVA_OPTIONS",
        "_JAVA_OPTIONS",
        "CPACHECKER_ARGUMENTS",
        "CLASSPATH",
    ):
        env.pop(k, None)
    (dest / "command.json").write_text(json.dumps(cmd, indent=2))
    start = time.monotonic()
    with (dest / "run.log").open("wb") as log:
        proc = subprocess.Popen(
            [
                "/usr/bin/time",
                "-f",
                "%U %S %M",
                "-o",
                "usage",
                "prlimit",
                f"--cpu={cpu}:{cpu + 1}",
                "--",
                *cmd,
            ],
            cwd=dest,
            env=env,
            stdout=log,
            stderr=subprocess.STDOUT,
            start_new_session=True,
        )
        try:
            rc = proc.wait(timeout=cpu * 3)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
            rc = 124
    wall = round(time.monotonic() - start, 3)
    usage = (dest / "usage").read_text().splitlines()
    user, system, rss = map(float, usage[-1].split()) if usage else (0, 0, 0)
    return dict(rc=rc, wall=wall, cpu=round(user + system, 2), rss_kib=int(rss)), (
        dest / "run.log"
    ).read_text(errors="replace")


def command(args, mode, task, source):
    if mode == "cbmc":
        return [
            args.cbmc,
            "--arch",
            "i386",
            "--32",
            "--mm",
            "sc",
            "--unwind",
            str(args.unwind or task["unwind"]),
            "--unwinding-assertions",
            "--verbosity",
            "8",
            "--no-standard-checks",
            *args.include,
            str(source),
        ]
    return cpa_command(args, mode, task, source)


def classify(mode, task, result, log):
    a = re.search(r"^Time for Analysis:\s*([\d.]+)", log, re.M)
    result["analysis"] = float(a[1]) if a else None
    if (
        result["rc"] in (124, 152)
        or (result["rc"] == 137 and result["cpu"] >= task["cpu"] - 1)
        or "Analysis interrupted (The CPU-time limit" in log
    ):
        return "TL"
    if mode == "cbmc":
        result["failures"] = re.findall(r"^\[.*?\].*FAILURE.*$", log, re.M)
        if result["rc"] == 0 and "VERIFICATION SUCCESSFUL" in log:
            return "TRUE" if re.search(r"^\[reach_error\.assertion\.", log, re.M) else "CHECK"
        if result["rc"] == 10 and any(
            x.startswith("[reach_error.assertion.") for x in result["failures"]
        ):
            return "FALSE"
        if any("unwind" in x for x in result["failures"]):
            return "BOUND"
        if "pointer handling for concurrency" in log.lower():
            return "PTR"
        return "ERROR"
    return classify_cpa(mode, result, log)


def cpa_command(args, mode, task, source):
    stock = mode in ("raw", "cons")
    root = (args.base if stock else args.new).resolve()
    cfg = {
        "raw": "predicateAnalysis-threadmodular-refinement",
        "cons": "predicateAnalysis-threadmodular-refinement",
        "exact": "symbolicThreadBnB",
        "cegar": "symbolicThreadBnBRefinement",
    }[mode]
    opts = [
        "analysis.machineModel=Linux32",
        f"limits.time.cpu={task['cpu']}s",
        "solver.solver=MATHSAT5",
        "cpa.predicate.encodeBitvectorAs=BITVECTOR",
        "cpa.predicate.encodeFloatAs=FLOAT",
    ]
    cmd = []
    if stock:
        opts += [
            "specification=" + str(root / "config/specification/sv-comp-reachability.spc"),
            "counterexample.export.enabled=false",
            "cpa.arg.errorPath.export=false",
            "cpa.arg.export=false",
            "cpa.arg.proofWitness=",
            "report.export=false",
            "cpa.reportFalseAsUnknown=" + str(mode == "cons").lower(),
        ]
    else:
        props = [
            "symbolic.experiment=indexed",
            "symbolic.historyAbstraction=none",
            "symbolic.forwardChecks=history",
            "symbolic.projectValueQueries=false",
        ]
        if mode == "cegar":
            opts += [
                "cpa.symbolicThread.coarsePrecision=BATCH",
                "cpa.symbolicThread.batchSize=4",
                "cpa.symbolicThread.coarseBlockSize=8",
            ]
            opts += [
                "cpa.symbolicThread.persistentBlocks=true",
                "cpa.symbolicThread.writeCatalogue=CELL",
            ]
        else:
            props.append("symbolic.pruning=none")
        if task["group"] in ("restricted", "pthread-driver-races", "ldv-linux-3.14-races"):
            opts += [
                "cpa.symbolicThread.maxSteps=5000",
                "cpa.symbolicThread.maxEvents=10000",
                "cpa.symbolicThread.reuseSolver=false",
            ]
        cmd = ["env", "JAVA_TOOL_OPTIONS=" + " ".join("-D" + s for s in props)]
    cmd += [str(root / "bin/cpachecker"), "--config", str(root / "config" / (cfg + ".properties"))]
    for opt in opts:
        cmd += ["--option", opt]
    return cmd + ["--stats", "--output-path", "output", str(source)]


def classify_cpa(mode, result, log):
    m = re.search(r"^Verification result: (TRUE|FALSE|UNKNOWN)", log, re.M)
    if not m or result["rc"]:
        return "ERROR"
    verdict = m[1]
    result["passes"] = len(re.findall(r"^Symbolic CEGAR pass:", log, re.M))
    reasons = re.search(r"Incomplete reasons:\s*(.*)", log)
    if reasons:
        result["reason"] = reasons[1][:500]
    if mode not in ("raw", "cons"):
        if verdict == "TRUE" and result.get("reason") != "[]":
            return "CHECK"
        if verdict == "FALSE" and (
            "Concurrent execution from SMT model:" not in log
            or (mode == "cegar" and not re.search(r"Recovered concrete bugs:\s*[1-9]", log))
        ):
            return "CHECK"
    return verdict


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--unwind", type=int)
    parser.add_argument("--cpu", type=int, help="Override the per-case CPU budget in seconds")
    parser.add_argument("--cbmc", default="cbmc")
    parser.add_argument("--include", action="append", default=[])
    parser.add_argument("--base", type=Path)
    parser.add_argument("--new", type=Path)
    parser.add_argument("--out", type=Path, default=Path("runs"))
    parser.add_argument(
        "--modes", nargs="+", required=True, choices=["cbmc", "cons", "raw", "exact", "cegar"]
    )
    parser.add_argument("--cases", nargs="+")
    args = parser.parse_args()
    if {"cons", "raw"}.intersection(args.modes) and not args.base:
        parser.error("Stock modes require --base pointing to the built upstream checkout")
    if {"exact", "cegar"}.intersection(args.modes) and not args.new:
        parser.error("Symbolic modes require --new pointing to the built PR checkout")
    if args.unwind is not None and (args.unwind < 1 or args.modes != ["cbmc"]):
        parser.error("Use a positive --unwind with --modes cbmc")
    if args.cpu is not None and args.cpu <= 0:
        parser.error("--cpu must be positive")
    tasks = json.loads(Path("tasks.json").read_text())
    for mode in args.modes:
        for case in args.cases or tasks:
            task = tasks[case]
            if args.cpu:
                task = dict(task, cpu=args.cpu)
            source = Path("inputs", case + ".i").resolve()
            if hashlib.sha256(source.read_bytes()).hexdigest() != task["sha256"]:
                raise ValueError(f"Input checksum mismatch for {case}")
            dest = (args.out / mode / case).resolve()
            dest.mkdir(exist_ok=True, parents=True)
            saved = dest / "result.json"
            cmd = command(args, mode, task, source)
            if saved.exists():
                if (
                    json.loads((dest / "command.json").read_text()) != cmd
                    or json.loads(saved.read_text())["sha256"] != task["sha256"]
                    or json.loads(saved.read_text()).get("cpu_limit") != task["cpu"]
                ):
                    raise ValueError(
                        f"Existing results in {dest} use different arguments or inputs. Use a fresh --out."
                    )
                continue
            result, log = execute(cmd, dest, task["cpu"])
            result.update(
                cpu_limit=task["cpu"],
                mode=mode,
                case=case,
                sha256=task["sha256"],
                expected=task["expected"],
            )
            result["verdict"] = classify(mode, task, result, log)
            saved.write_text(json.dumps(result, indent=2) + "\n")
            print(
                time.strftime("%T"),
                mode,
                case,
                result["verdict"],
                result["wall"],
                result["cpu"],
                flush=True,
            )


if __name__ == "__main__":
    main()
