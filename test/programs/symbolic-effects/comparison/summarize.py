#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Audit the main comparison and write portable CSV and Markdown result tables."""

import argparse
import csv
import json
from pathlib import Path
import re
from measure import classify

MODES = ("cbmc", "raw", "cons", "exact", "cegar")
GROUPS = {
    "prepared": "Prepared pthread cases and controls",
    "stress": "Three-worker variants",
    "memory": "Shared-pointer regression tests",
    "ldv-races": "Original LDV race harnesses",
    "ldv-linux-3.14-races": "Original Linux camera driver",
    "pthread-driver-races": "Original NVRAM and GPIO drivers",
    "pthread-complex": "Original work-stealing queue",
    "pthread": "Original triangular cases",
    "static": "LDV with a static mutex and unused join result removed",
    "restricted": "NVRAM with additional assumptions",
}


def read(folder, case, mode, task):
    path = folder / mode / case
    row = json.loads((path / "result.json").read_text())
    for key, value in dict(
        case=case, mode=mode, sha256=task["sha256"], expected=task["expected"]
    ).items():
        if row[key] != value:
            raise ValueError(f"{path} mismatched {key}")
    log = (path / "run.log").read_text(errors="replace")
    verdict = classify(mode, task, row, log)
    if verdict != row["verdict"] or verdict in ("CHECK", "ERROR"):
        raise ValueError(f"Inspect result for {path}: {verdict}")
    if (
        verdict in ("TRUE", "FALSE")
        and not (mode == "raw" and verdict == "FALSE")
        and verdict != task["expected"]
    ):
        raise ValueError(f"Unexpected answer at {path}: {verdict}")
    detail = row.get("reason", "")
    if mode == "cbmc":
        detail = " | ".join(row.get("failures", []))
        if verdict == "PTR":
            detail = "pointer handling for concurrency is unsound"
    if verdict == "TL":
        detail = "wall timeout" if row["rc"] == 124 else "CPU limit"
    if mode in ("raw", "cons") and "Ignoring function call through function pointer" in log:
        detail += " ignored indirect call"
    if "Inline assembler ignored" in log:
        detail += " ignored inline assembly"
    if "soundness may be lost" in log:
        detail += " possible loss of soundness"
    return dict(
        case=case,
        group=task["group"],
        expected=task["expected"],
        mode=mode,
        verdict=verdict,
        cpu_s=row["cpu"],
        wall_s=row["wall"],
        analysis_s=row["analysis"],
        max_rss_kib=row["rss_kib"],
        passes=len(re.findall(r"^Symbolic CEGAR pass:", log, re.M)) if mode == "cegar" else "",
        exit_code=row["rc"],
        detail=detail.strip(),
        sha256=task["sha256"],
    )


def label(row, metric):
    code = {"TRUE": "T", "FALSE": "F", "UNKNOWN": "U", "BOUND": "B", "PTR": "P", "TL": "TL"}[
        row["verdict"]
    ]
    if row["mode"] == "raw" and code == "F":
        code = "A" if row["expected"] == "FALSE" else "FA"
    return f"{code} {row[metric]:.2f}"


def short(case):
    return (
        case.replace("char_pc8736x_gpio_pc8736x_gpio_", "gpio-")
        .replace("_pc8736x_gpio_", "/")
        .replace("char_generic_nvram_", "")
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=Path, default=Path("runs"))
    parser.add_argument("--csv", type=Path, default=Path("results.csv"))
    parser.add_argument("--wall", action="store_true")
    args = parser.parse_args()
    tasks = json.loads(Path("tasks.json").read_text())
    matrix = {case: [read(args.runs, case, m, t) for m in MODES] for case, t in tasks.items()}
    with args.csv.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=next(iter(matrix.values()))[0], lineterminator="\n")
        writer.writeheader()
        for row in matrix.values():
            writer.writerows(row)
    for group, title in GROUPS.items():
        print(f"\n### {title}\n")
        print("| Input | Expected | CBMC | Raw | Conservative | Exact | CEGAR |")
        print("|---|:---:|---:|---:|---:|---:|---:|")
        for case, rows in matrix.items():
            if tasks[case]["group"] == group:
                cells = [f"`{short(case)}`", tasks[case]["expected"][0]]
                cells.extend(label(r, "wall_s" if args.wall else "cpu_s") for r in rows)
                print("| " + " | ".join(cells) + " |")


if __name__ == "__main__":
    main()
