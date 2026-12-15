"""Compile a local proof family against an existing prepared Lean environment.

Examples from this repository
    python3 tools/lean_replay.py arithmetic --list
    (cd work && lake env python3 ../tools/lean_replay.py arithmetic)

No Lake builds or downloads are started by this helper. All newly produced
oleans and auxiliary Lean files live in a fresh temporary directory.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SPRINT = ROOT / "sprint"
ARITH = SPRINT / "Arithmetic"
GROUPS = {
    "arithmetic": ("4.24.0", [ARITH], ["AP", "Cap", "EndToEnd", "BMM", "Signed", "Wire"]),
    "robust": ("4.24.0", [ARITH], ["RobustNet", "TriangleAP", "RankOne"]),
    "decoder": ("4.24.0", [ARITH], ["Parity", "TickWords"]),
    "triadic": ("4.24.0", [SPRINT / "Triadic"], None),
    "columns": ("4.24.0", [SPRINT / "Columns", SPRINT / "AB/B8"], None),
    "simultaneous": ("4.24.0", [SPRINT / "AB/Simultaneous", ARITH / "BMM"], None),
    "valiant": ("4.24.0", [SPRINT / "Valiant"], None),
    "quartic": ("4.24.0", [SPRINT], None),
    "rank": ("4.34.1", [ARITH], ["Checked"]),
    "rank-premise": ("4.34.1", [ARITH], ["Upstream"]),
    "multi": ("4.34.1", [SPRINT / "MultiTarget"], ["StarMatch", "StarSingle", "StarRead"]),
    "multi-all": ("4.34.1", [SPRINT / "MultiTarget"], None),
    "signed-errors": ("4.24.0", [ROOT / "beyond/BMM", SPRINT / "AB/Simultaneous",
                                 ARITH / "BMM"], ["Sharp"]),
    "count3": ("4.24.0", [ROOT / "beyond/Count3"], ["CountAxioms"]),
    "prefix-count": ("4.24.0", [ROOT / "beyond/Count3"], ["CountFourier", "CountReadout"]),
    "inverse-grid": ("4.24.0", [ROOT / "beyond/Inference", SPRINT], ["InverseGrid"]),
    "nested-hash": ("4.24.0", [ROOT / "beyond/Inference"], ["NestedHash"]),
    "unpaired": ("4.24.0", [ROOT / "beyond/BMM", SPRINT / "AB/Simultaneous",
                             ARITH / "BMM"], ["Unpaired"]),
    "swap-line": ("4.24.0", [ROOT / "beyond/Indexing", ROOT / "beyond/Inference", SPRINT], ["SwapLine"]),
    "switching": ("4.24.0", [ROOT / "beyond/Indexing", ROOT / "beyond/Inference", SPRINT], ["Switching"]),
    "orbit": ("4.24.0", [ROOT / "beyond/Indexing"], ["Orbit"]),
    "buckets": ("4.24.0", [ROOT / "beyond/Indexing"], ["BucketCode"]),
    "geometry-probes": ("4.34.1", [SPRINT / "Geometry", SPRINT / "Geometry/probes"], ["DegreeTest"]),
}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def plan(group):
    version, directories, roots = GROUPS[group]
    modules = {}
    for directory in directories:
        for f in sorted(directory.glob("**/*.lean" if directory == ARITH else "*.lean")):
            if f.stem in modules:
                raise ValueError(f"Ambiguous module {f.stem}")
            modules[f.stem] = f
    ordered = {}
    pending = set()

    def add(name):
        if name in ordered:
            return
        if name in pending:
            raise ValueError(f"Import cycle at {name}")
        pending.add(name)
        f = modules[name]
        for dep in re.findall(r"^(?:public )?import (\S+)", f.read_text(), re.M):
            if dep in modules:
                add(dep)
            elif dep.startswith("Mathlib.") or (version == "4.34.1" and dep.startswith("OAI.")):
                continue
            elif version != "4.24.0" or not (ROOT / "work" / (dep + ".lean")).is_file():
                raise ValueError(f"{f.name} has unresolved import {dep}")
        ordered[name] = f
        pending.remove(name)

    for name in roots or sorted(modules):
        add(name)
    if not ordered:
        raise ValueError("Empty proof group")
    return version, ordered


def audit(output, f):
    if re.search(r"\bsorryAx\b|uses .sorry.|^.*\berror:", output, re.M):
        raise RuntimeError(f"Check failed in {f.name}")
    n = 0
    for deps in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output):
        used = {a.strip() for a in deps.split(",") if a.strip()}
        if used - STANDARD:
            raise RuntimeError(f"Unexpected axioms in {f.name} {used - STANDARD}")
        n += 1
    n += output.count("does not depend on any axioms")
    expected = len(re.findall(r"^#print axioms\s+\S+", f.read_text(), re.M))
    if n < expected:
        raise RuntimeError(f"Missing axiom reports in {f.name}, saw {n} of {expected}")
    return n


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", choices=GROUPS)
    parser.add_argument("--list", action="store_true", help="List the local dependency closure only")
    args = parser.parse_args()
    version, ordered = plan(args.group)
    if args.list:
        print(f"Lean {version}, {len(ordered)} modules")
        for f in ordered.values():
            print(f.relative_to(ROOT))
        return

    lean = os.environ.get("LEAN", "lean")
    actual = subprocess.check_output([lean, "--version"], text=True)
    if not re.search(r"\bversion " + re.escape(version) + r"(?:\s|,|$)", actual):
        raise SystemExit(f"Need Lean {version}, got {actual.strip()}")
    print(actual.strip(), flush=True)
    count = 0
    with tempfile.TemporaryDirectory(prefix="match3-lean-") as out:
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (out, env.get("LEAN_PATH", ""))))
        for name, f in ordered.items():
            print("Checking", f.relative_to(ROOT), flush=True)
            cmd = [lean, "-j1", "--root=" + str(f.parent)]
            if version == "4.34.1" and not args.group.startswith("rank"):
                cmd.append("-DautoImplicit=false")
            cmd += ["-o", str(Path(out) / (name + ".olean")), str(f)]
            proc = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            print(proc.stdout, end="", flush=True)
            proc.check_returncode()
            count += audit(proc.stdout, f)
    print(f"PASS {args.group} • {len(ordered)} modules • {count} explicit axiom reports")


if __name__ == "__main__":
    main()
