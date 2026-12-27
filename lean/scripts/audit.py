#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Check the compared declarations and report their Lean kernel dependencies."""

import argparse
import csv
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
BAD = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|native_decide|unsafe|extern|implemented_by|"
    r"csimp|debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b|\bdecide\s+\+native\b"
)
NAME = re.compile(r"[\w']+(?:\.[\w']+)+")
PRINTED = re.compile(
    r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",
    re.MULTILINE,
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def mapped():
    by_name = {}
    compared = []
    with (ROOT / "CLAIM_MAP.tsv").open(encoding="utf-8", newline="") as infile:
        for row in csv.DictReader(infile, delimiter="\t", strict=True):
            require(None not in row, "Extra field in claim map")
            names = row["lean_declaration"].split(";")
            for name in names:
                require(NAME.fullmatch(name), f"Invalid declaration {name!r}")
                by_name.setdefault(name, []).append(row["paper_claim"])
            if row["comparator"] == "yes":
                compared.extend(names)
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    require(compared == config["theorem_names"] and len(set(compared)) == 7,
            "Expected the same seven distinct statements in the map and comparator")
    require(set(config["permitted_axioms"]) == STANDARD, "Unexpected permission list")
    return by_name, compared


def scan(compared):
    for path in sorted(ROOT.rglob("*.lean")):
        relative = path.relative_to(ROOT)
        if any(part in {".git", ".lake"} for part in relative.parts):
            continue
        source = path.read_text(encoding="utf-8")
        if str(relative) == "RegistryChallenge.lean":
            source, count = re.subn(r":= by\s+sorry[ \t]*$", "", source, flags=re.MULTILINE)
            require(count == len(compared), "Unexpected challenge proof count")
        match = BAD.search(source)
        if match:
            line = source.count("\n", 0, match.start()) + 1
            raise ValueError(f"{relative} line {line} contains {match.group()!r}")


def parse(output, expected):
    result = {}
    for name, listing in PRINTED.findall(output):
        require(name not in result, f"Repeated result for {name}")
        deps = {item.strip() for item in listing.split(",") if item.strip()}
        require(deps <= STANDARD, f"{name} uses {sorted(deps - STANDARD)}")
        result[name] = sorted(deps)
    require(set(result) == set(expected), f"Missing or extra results {set(expected) ^ set(result)}")
    return result


def report(names):
    modules = ["SharpSlicing"]
    for source in sorted((ROOT / "SharpSlicing").rglob("*.lean")):
        module = ".".join(source.relative_to(ROOT).with_suffix("").parts)
        require(NAME.fullmatch(module), f"Invalid module {module!r}")
        modules.append(module)
    query = "".join(f"import {module}\n" for module in modules)
    query += "".join(f"#print axioms {key}\n" for key in names)
    run = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, text=True,
                         input=query, capture_output=True)
    if run.returncode:
        sys.stderr.write(run.stdout + run.stderr)
        run.check_returncode()
    rows = parse(run.stdout, names)
    lines = ["# Kernel axiom audit", "",
             "These are kernel dependencies. The theorem arguments are separate and are described in the claim map.",
             "", "| Result | Declaration | Kernel axioms |", "| --- | --- | --- |"]
    for name, labels in names.items():
        axioms = ", ".join(f"`{dep}`" for dep in rows[name]) or "None"
        lines.append(f"| {', '.join(labels)} | `{name}` | {axioms} |")
    return "\n".join(lines) + "\n"


def test():
    parse("'a.b' depends on axioms: [propext, Quot.sound]\n", ["a.b"])
    for bad in ["", "'a.b' depends on axioms: [sorryAx]", "'a.c' does not depend on any axioms"]:
        try:
            parse(bad, ["a.b"])
        except ValueError:
            continue
        raise ValueError("The negative audit test failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    for mode in ("scan", "test", "print-report"):
        group.add_argument("--" + mode, action="store_true")
    args = parser.parse_args()
    names, compared = mapped()
    scan(compared)
    if args.test:
        test()
    elif not args.scan:
        observed = report(names)
        if args.print_report:
            sys.stdout.write(observed)
        else:
            require(observed == (ROOT / "AUDIT.md").read_text(encoding="utf-8"),
                    "Kernel audit differs from AUDIT.md")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, csv.Error, subprocess.CalledProcessError) as problem:
        sys.exit(f"Audit failed: {problem}")
