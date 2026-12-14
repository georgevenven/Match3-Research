"""Rebuild the Lean proof or run the independent numerical checks."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def run(*command: str, capture: bool = False) -> str:
    print("+", *command, flush=True)
    env = os.environ.copy()
    env.pop("PYTHONOPTIMIZE", None)
    outcome = subprocess.run(command, cwd=(ROOT.parents[1] / "work" if command[0] == "lake" else ROOT), check=True, text=True, env=env,
                             stdout=subprocess.PIPE if capture else None)
    return outcome.stdout or ""


def check_lean() -> None:
    run("lake", "build")
    report = run("lake", "env", "lean", "Verify.lean", capture=True)
    print(report)
    expected = set(re.findall(r"^#print axioms (\S+)", (ROOT.parents[1] / "work" / "Verify.lean").read_text(), re.M))
    found = {}
    for name, ax in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report):
        used = {a.strip() for a in ax.split(",") if a.strip()}
        if not used <= STANDARD:
            raise RuntimeError(f"{name} uses additional axioms {used - STANDARD}")
        found[name] = used
    for name in re.findall(r"'([^']+)' does not depend on any axioms", report):
        found[name] = set()
    if not expected or expected != set(found):
        raise RuntimeError(f"Incomplete axiom audit. Missing {expected - set(found)}")
    print(f"Lean verification passed for {len(found)} axiom reports.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", nargs="?", default="quick",
                        choices=("quick", "lean", "numeric", "all"))
    suite = parser.parse_args().suite
    if suite in ("lean", "all"):
        check_lean()
    if suite in ("quick", "numeric", "all"):
        scripts = ["match3_oracle.py", "match3_fixed.py", "sweep.py"]
        if suite != "quick":
            scripts.extend(["check_floor.py", "check_fixed.py", "certify_constants.py"])
        for name in scripts:
            run(sys.executable, "-B", name)


if __name__ == "__main__":
    main()
