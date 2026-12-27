#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Audit the kernel axioms of every declaration in CLAIM_MAP.tsv."""

import argparse
import csv
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
HEADER = "paper_claim paper_section lean_declaration scope_class scope_notes comparator".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PART = r"[^\W\d][\w']*"
NAME = rf"{PART}(?:\.{PART})+"
CHALLENGE = "RegistryChallenge.lean"
BANNED = re.compile(
    r"\b(?:admit|sorry|sorryAx|axiom|unsafe|native_decide|decide\s+\+native|extern|"
    r"implemented_by|csimp|debug\.skipKernelTC|Lean\.(?:trustCompiler|ofReduceBool))\b"
)
REPORT = re.compile(
    rf"'({NAME})' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])"
)


def compared_names():
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    names = config.get("theorem_names") if isinstance(config, dict) else None
    if not isinstance(names, list) or not names or not all(isinstance(n, str) for n in names):
        raise ValueError("Expected a nonempty theorem_names list in comparator.json")
    if len(set(names)) != len(names):
        raise ValueError("Duplicate theorem_names in comparator.json")
    return set(names)


def read_map(stream, compared):
    rows = csv.reader(stream, delimiter="\t", strict=True)
    if next(rows, None) != HEADER:
        raise ValueError("CLAIM_MAP.tsv needs columns " + ", ".join(HEADER))
    lines = {}
    for row in rows:
        where = f"CLAIM_MAP.tsv:{rows.line_num}"
        if len(row) != len(HEADER):
            raise ValueError(f"{where} expected six fields")
        name, flag = row[2], row[5]
        if not re.fullmatch(NAME, name):
            raise ValueError(f"{where} invalid qualified declaration {name!r}")
        if flag != ("yes" if name in compared else "no"):
            raise ValueError(f"{where} invalid comparator flag for {name}")
        lines.setdefault(name, []).append(rows.line_num)
    missing = compared - lines.keys()
    if missing:
        raise ValueError(f"Missing compared declarations in CLAIM_MAP.tsv {sorted(missing)}")
    return lines


def mask_literals(source):
    """Hide strings and nested comments without changing source offsets."""
    token = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"')
    delimiter = re.compile(r'/-|-/')
    code = list(source)
    pos = depth = 0
    while match := (delimiter if depth else token).search(source, pos):
        start = pos if depth else match.start()
        pos = match.end()
        code[start:pos] = " " * (pos - start)
        depth += (match[0] == "/-") - (match[0] == "-/")
    if depth:
        raise ValueError(f"{CHALLENGE} unclosed comment")
    return "".join(code)


def challenge_slots(source, compared):
    """Locate exact proof holes in the challenge's unindented theorem commands."""
    code = mask_literals(source)
    scope, slots, pending = [], set(), set(compared)
    for cmd in re.finditer(r"^\S.*(?:\n[ \t].*)*", code, re.M):
        words = cmd[0].split()
        if words[0] == "namespace" and len(words) > 1:
            scope.append(words[1])
        elif words[0] == "end" and scope:
            scope.pop()
        elif words[0] == "theorem" and len(words) > 1:
            name = ".".join(scope + [words[1].rstrip(":")])
            if name not in pending:
                continue
            hole = re.search(r":=\s*by\s+(sorry)\s*$", cmd[0])
            # Named arguments such as (m:=d+k) can occur in the type.
            if not hole or ":=" in re.sub(r"\(\w+\s*:=", "(", cmd[0][:hole.start()]):
                raise ValueError(f"{CHALLENGE} expected exactly ':= by sorry' for {name}")
            slots.add(cmd.start() + hole.start(1))
            pending.remove(name)
    if pending:
        raise ValueError(f"{CHALLENGE} missing theorem holes for {sorted(pending)}")
    return slots


def scan_text(rel, source, compared):
    slots = challenge_slots(source, compared) if rel == CHALLENGE else set()
    # Scan even comments and strings, except for the approved proof positions.
    for match in BANNED.finditer(source):
        if match.start() not in slots:
            line = 1 + source.count("\n", 0, match.start())
            raise ValueError(f"{rel}:{line} forbidden token {match[0]!r}")


def scan(compared):
    def on_error(error):
        raise error

    if not (ROOT / CHALLENGE).is_file():
        raise ValueError(f"Missing {CHALLENGE}")
    for folder, dirs, files in os.walk(ROOT, onerror=on_error):
        dirs[:] = sorted(set(dirs) - {".git", ".lake"})
        for file in sorted(files):
            if not file.endswith(".lean"):
                continue
            path = Path(folder, file)
            rel = path.relative_to(ROOT).as_posix()
            source = path.read_text(encoding="utf-8")
            scan_text(rel, source, compared)


def parse_reports(names, output):
    result = {}
    for block in re.split(r"\n(?=')", output.strip()):
        match = REPORT.fullmatch(block.strip())
        if not match:
            raise ValueError(f"Invalid Lean axiom report {block!r}")
        name, listing = match.groups()
        if name not in names or name in result:
            raise ValueError(f"Unexpected or duplicate report for {name}")
        deps = {item.strip() for item in listing.split(",")} if listing else set()
        if deps - ALLOWED:
            raise ValueError(f"{name} uses unapproved axioms {sorted(deps - ALLOWED)}")
        result[name] = sorted(deps)
    if result.keys() != set(names):
        raise ValueError(f"Missing axiom reports for {sorted(set(names) - result.keys())}")
    return result


def probe(names):
    # Build both registry modules, but import only the proved side into the probe.
    subprocess.run(["lake", "--no-cache", "build", "Gauges", "RegistrySolution", "RegistryChallenge"],
                   cwd=ROOT, stdout=sys.stderr, check=True)
    query = "module\nimport RegistrySolution\n" + "".join(f"#print axioms {n}\n" for n in sorted(names))
    run = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, input=query,
                         encoding="utf-8", stdout=subprocess.PIPE)
    if run.returncode:
        sys.stderr.write(run.stdout)
        run.check_returncode()
    return parse_reports(names, run.stdout)


def markdown(lines, reports):
    table = ["# Kernel axiom audit", "",
             f"Lean checked {len(lines)} distinct declarations from `CLAIM_MAP.tsv` with `#print axioms`. "
             "See the map for each claim's scope.", "",
             "Only `propext`, `Classical.choice` and `Quot.sound` are permitted.", "",
             "| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |", "| --- | --- | --- |"]
    for name in sorted(lines):
        refs = ", ".join(map(str, lines[name]))
        deps = ", ".join(f"`{a}`" for a in reports[name]) or "None"
        table.append(f"| `{name}` | {refs} | {deps} |")
    return ("\n".join(table) + "\n").encode("utf-8")


def self_test():
    from io import StringIO

    def reject(fn, *args):
        try:
            fn(*args)
        except ValueError:
            return
        raise ValueError(f"{fn.__name__} accepted invalid input {args!r}")

    names = {"Gauges.demo"}
    data = "\t".join(HEADER) + "\nA\t1\tGauges.demo\tresult\t\tyes\n"
    read_map(StringIO(data), names)
    for bad in ("", "demo", "Gauges.demo;Gauges.other", "Gauges.demo #check Nat"):
        reject(read_map, StringIO(data.replace("Gauges.demo", bad)), names)
    challenge = "namespace Gauges\ntheorem demo : True := by sorry\nend Gauges"
    scan_text(CHALLENGE, challenge, names)
    reject(scan_text, "Proof.lean", challenge, names)
    reject(scan_text, CHALLENGE, "/- /- nested -/\n" + challenge + "\n-/", names)
    reject(scan_text, CHALLENGE, challenge + "\nexample : True := by sorry", names)
    reject(scan_text, CHALLENGE, challenge.replace("demo", "other"), names)
    reject(scan_text, CHALLENGE, challenge.replace("by sorry", "by exact True.intro"), names)
    text = "'Gauges.demo' depends on axioms: [propext,\n Quot.sound]"
    if parse_reports(names, text)["Gauges.demo"] != ["Quot.sound", "propext"]:
        raise ValueError("Incorrect wrapped axiom report")
    parse_reports(names, "'Gauges.demo' does not depend on any axioms")
    reject(parse_reports, names | {"Gauges.other"}, text)
    for bad in ("", text + "\n" + text, text.replace("demo", "other"),
                text.replace("propext", "sorryAx"), text.replace("propext", "Other.ax")):
        reject(parse_reports, names, bad)
    print("PASS Claim map, challenge holes and axiom reports.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--test", action="store_true", help="run unit tests without Lean")
    modes.add_argument("--scan", action="store_true", help="check the map and sources without Lean")
    modes.add_argument("--markdown", action="store_true", help="write verified Markdown to stdout")
    args = parser.parse_args()
    if args.test:
        return self_test()
    compared = compared_names()
    with (ROOT / "CLAIM_MAP.tsv").open(encoding="utf-8-sig", newline="") as stream:
        lines = read_map(stream, compared)
    if args.scan:
        scan(compared)
        print("PASS Claim map and Lean sources.")
        return
    document = markdown(lines, probe(lines))
    if args.markdown:
        sys.stdout.buffer.write(document)
    elif (ROOT / "AUDIT.md").read_bytes() != document:
        raise ValueError("AUDIT.md differs from the verified output of scripts/audit.py --markdown")
    else:
        print(f"PASS AUDIT.md matches Lean for {len(lines)} distinct declarations.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, csv.Error, subprocess.CalledProcessError) as exc:
        sys.exit(f"Audit failed: {exc}")
