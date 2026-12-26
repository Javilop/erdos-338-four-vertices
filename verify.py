#!/usr/bin/env python3
"""Offline source comparison and extended Lean audit for Four vertices.

Adapted from Javilop/erdos-338-restricted-order at f5c7e87e000cfc99524b47696b660060d33a0c69.
The original axiom-report parser and independent mutation checks are retained.
The source comparison now inverts the module headers and needs no network.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import tempfile

ROOT = Path(__file__).resolve().parent
PROJECT = json.loads((ROOT / "project.json").read_bytes())
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
ORDER = PROJECT["imports"] + PROJECT["order"] + ["ExplicitBasis", "Solution", "Challenge"]
GOALS = ["Erdos338.erdos_338.variants.eq_order", "Erdos338.fourCliqueSharp"]


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def filename(m):
    require(re.fullmatch(r"[A-Za-z0-9_.]+", m), "Invalid module")
    return Path(*m.split(".")).with_suffix(".lean")


def original(body):
    """Undo exactly the header-only transformation, retaining the entire body."""
    prefix = b"module\n\n"
    marker = b"\n@[expose] public section\n"
    require(body.startswith(prefix) and marker in body, "Wrong header")
    block, rest = body[len(prefix):].split(marker, 1)
    lines = block.splitlines(keepends=True)
    require(lines and all(l == b"\n" or re.fullmatch(rb"public import [\w.]+\n", l)
                          for l in lines), "Unexpected import syntax")
    return b"".join(l.removeprefix(b"public ") for l in lines) + rest


def check_sources():
    require(digest((ROOT / "project.json").read_bytes()) ==
            "b16f12cafff5a94d560738875e8fd386d6a4db336e6b753b77e546453bc48ad8", "Project pin")
    pins = (ROOT / "provenance/port.json").read_bytes()
    require(digest(pins) == "d0c069db0ff4ba7ac045282e70ef776fa34c055d201415a3ae0b37d380326fad",
            "Source pins")
    rows = json.loads(pins)["modules"]
    require(len(ORDER) == len(set(ORDER)) == 136 and set(rows) == set(ORDER[:-2]), "Module list")
    iq = (ROOT / "provenance/iqbal.sha256").read_bytes()
    require(digest(iq) == "443bbd5020f0857d8909c60eb437a413163c3405a54633c52780a91bf88b9a9a",
            "Upstream pins")
    for line in iq.decode().splitlines():
        sha, f = line.split("  ")
        if f not in {"CITATION.cff", "lakefile.toml"}:
            require(digest((ROOT / f).read_bytes()) == sha, "Upstream mismatch in " + f)
    files = {f.relative_to(ROOT) for f in ROOT.rglob("*.lean")
             if not {".git", ".lake"}.intersection(f.relative_to(ROOT).parts)}
    require(files == set(map(filename, ORDER)), "Unexpected Lean source list")
    graph = {}
    for m in ORDER:
        f = ROOT / filename(m)
        require(f.is_file() and not f.is_symlink(), "Invalid source " + m)
        data = f.read_bytes()
        if m in rows:
            row = rows[m]
            orig = data if row["header"] == "unchanged" else original(data)
            require(digest(orig) == row["sha256"], "Source drift in " + m)
        s = data.decode()
        code = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", s, flags=re.S))
        require(code.lstrip().startswith("module\n") and len(s.splitlines()) <= 10000, "Module " + m)
        if m == "Challenge":
            require(len(data) <= 32768 and len(s.splitlines()) <= 300, "Challenge size")
            require(code.count("\n  sorry\n") == 2, "Unexpected challenge holes")
            code = code.replace("\n  sorry\n", "\n")
        require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|run_cmd)\b", code),
                "Unexpected token in " + m)
        deps = re.findall(r"^(?:(?:public|meta|private) )*import ([\w.]+)\s*$", s, re.M)
        graph[m] = [d for d in deps if not d.startswith("Mathlib.")]
        require(all(d in graph and d != m for d in graph[m]), "Dependency order in " + m)
    def closure(m):
        seen, todo = set(), [m]
        while todo:
            item = todo.pop()
            if item not in seen:
                seen.add(item)
                todo.extend(graph[item])
        return seen
    require(closure("Audit") == set(ORDER[:-3]), "Audit closure")
    require(closure("Challenge") == {"Challenge"}, "Challenge imports a local proof")
    sol = closure("Solution")
    require(len(sol) == 16 and sol.isdisjoint({"Audit", "Decision", "Challenge"}) and
            sol.intersection(PROJECT["imports"]) == {"Erdos338.Defs"}, "Solution closure")
    config = json.loads((ROOT / "comparator.json").read_text())
    require(config == dict(challenge_module="Challenge", solution_module="Solution",
                           theorem_names=GOALS, definition_names=[],
                           permitted_axioms=["propext", "Quot.sound", "Classical.choice"]),
            "Comparator config")
    audit = (ROOT / "Audit.lean").read_text()
    require(audit.count("  fail_if_success\n    have _changed : _target") == PROJECT["controls"] ==
            audit.count("  let _target : Prop") == 307, "Control count")
    require(re.findall(r"^#print axioms ([\w.]+)$", audit, re.M) == PROJECT["reports"]
            and len(PROJECT["reports"]) == 627, "Report list")
    print("PASS 134 original sources, 136 module headers, independent Challenge and Solution")


def reports(text, expected):
    rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text)
    require([name for name, _ in rows] == expected and len(set(expected)) == len(expected),
            "Missing, duplicate or unexpected axiom report")
    for name, value in rows:
        actual = {v.strip() for v in value.split(",")} if value else set()
        require(actual <= STANDARD, f"Unexpected dependency for {name}: {actual}")


def separate_controls(folder):
    raw = (ROOT / "Audit.lean").read_text()
    out = ["import Audit", "open Filter Erdos338 Erdos338.Hausdorff Erdos338.Overlap Erdos338.Overlap.Scales Erdos338.Overlap.Stencil"]
    lines = []
    example = ""
    for line in raw.splitlines():
        if line.startswith("example "):
            example = line
            continue
        if example and not example.endswith(":= by"):
            example += " " + line.strip()
            continue
        if not example:
            continue
        if line.startswith("  let _target : Prop"):
            out.extend(["set_option maxHeartbeats 2400000 in", example])
        if line.startswith("    have _changed"):
            out.append(line[2:])
            lines.append(len(out))
            out.append("  trivial")
        elif line.startswith("  ") and "fail_if_success" not in line and "trivial" not in line:
            out.append(line)
    require(len(lines) == PROJECT["controls"], "Incorrect number of separate controls")
    (folder / "Altered.lean").write_text("\n".join(out) + "\n")
    trial = sp.run(["lean", "-j1", "-s65520", "-DmaxErrors=400", "-E", "hasSorry", "Altered.lean"], cwd=folder,
                   text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
    (folder / "altered.log").write_text(trial.stdout)
    errors = re.findall(r"^Altered\.lean:(\d+):\d+: error: (.*)$", trial.stdout, re.M)
    ok = [int(i) for i, err in errors if err.startswith("Type mismatch")]
    if trial.returncode != 1 or ok != lines or len(errors) != len(ok) or trial.stdout.count("error:") != len(lines):
        print(trial.stdout)
        raise RuntimeError("Incorrect failures in altered target checks")
    print("PASS", len(ok), "isolated type mismatches at predicted locations")


def compile_all(folder):
    paths = [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    # Keep only dependency directories. Imported project modules must come from this run.
    deps = [p for p in paths if p != (ROOT / ".lake/build/lib/lean").resolve()
            and p != ROOT and not (p / "Audit.olean").exists()]
    require(any((p / "Mathlib/Data/ENat/Lattice.olean").exists() for p in deps),
            "Build the dependencies and use lake env python3 verify.py")
    version = sp.check_output(["lean", "--version"], text=True)
    require(PROJECT["lean_commit"] in version, "Different Lean revision")
    print(version.strip())
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [folder, *deps]))
    for mod in ORDER:
        f = filename(mod)
        dst = folder / f
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / f, dst)
        flags = [] if mod == "Challenge" else ["-E", "hasSorry"]
        if mod not in PROJECT["imports"] and mod != "Challenge":
            flags.append("-DwarningAsError=true")
        result = sp.run(["lean", "-j1", "-s65520", *flags, "-Dformat.width=1000000",
                         "-o", str(f.with_suffix(".olean")), str(f)], cwd=folder,
                        text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
        if result.returncode:
            print(result.stdout)
            raise RuntimeError("Compile " + mod)
        print("PASS source compilation", mod, flush=True)
        if mod == "Audit":
            reports(result.stdout, PROJECT["reports"])
            for bad in ["", result.stdout.replace("propext", "sorryAx", 1)]:
                try:
                    reports(bad, PROJECT["reports"])
                except RuntimeError:
                    continue
                raise RuntimeError("Accepted a bad axiom report")
            print("PASS 627 axiom reports and two negative report checks")
    probe = ("module\npublic import Solution\n@[expose] public section\nopen Erdos338\n"
             "example : erdos_338.variants.eq_order.answer = Four.answer := rfl\n"
             "example : SharpBasis338 = Four.Sharp.B := rfl\n"
             "example : HasJoinedThree = Four.triangle := rfl\n"
             + "".join("#print axioms " + n + "\n" for n in GOALS))
    (folder / "Probe.lean").write_text(probe)
    out = sp.check_output(["lean", "-j1", "-s65520", "-E", "hasSorry",
                           "-DwarningAsError=true", "Probe.lean"], cwd=folder, text=True)
    reports(out, GOALS)
    print(out.strip(), flush=True)
    separate_controls(folder)
    for m in ("Audit", "Solution"):
        sp.run(["leanchecker", "--fresh", "-v", m], cwd=folder, check=True)
        print("PASS fresh kernel replay including all imports of", m, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", action="store_true", help="source comparison only")
    opt = parser.parse_args()
    check_sources()
    if not opt.sources:
        with tempfile.TemporaryDirectory(prefix="four-vertices-") as work:
            compile_all(Path(work))
