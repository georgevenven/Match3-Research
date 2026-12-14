"""Validate the distribution, compile proofs, and run optional numerical checks."""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

BASE = Path(__file__).resolve().parent
PROJECT = BASE.parents[1] / "work"
SINGLE = PROJECT / "standalone" / "AdditiveMatching.lean"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def audit(text: str, source: Path) -> int:
    expected = set(re.findall(r"^#print axioms (\S+)", source.read_text(), re.M))
    found = {}
    for name, group in re.findall(r"'(\S+)' depends on axioms:\s*\[([^\]]*)\]", text):
        names = {a.strip() for a in group.split(",") if a.strip()}
        if not names <= STANDARD:
            raise RuntimeError(f"Unexpected axioms for {name} {names - STANDARD}")
        found[name] = names
    for name in re.findall(r"'(\S+)' does not depend on any axioms", text):
        found[name] = set()
    if not expected or expected != set(found) or re.search(r"error:|sorryAx", text):
        raise RuntimeError(f"Unexpected audit output. Missing {expected - set(found)}")
    return len(found)


def manifest() -> None:
    lines = (BASE / "SHA256SUMS").read_text().splitlines()
    for line in lines:
        expected, filename = line.split("  ", 1)
        file = (BASE / filename).resolve()
        if not (file.is_relative_to(BASE) or file.is_relative_to(PROJECT)) or not file.is_file():
            raise RuntimeError(f"Missing or invalid path {filename}")
        if hashlib.sha256(file.read_bytes()).hexdigest() != expected:
            raise RuntimeError(f"Content changed in {filename}")
    print(f"Verified {len(lines)} SHA-256 file digests.", flush=True)
    cfg = tomllib.loads((PROJECT / "lakefile.toml").read_text())
    modules = {p.stem for p in PROJECT.glob("*.lean")}
    if set(cfg["lean_lib"][0]["roots"]) != modules:
        raise RuntimeError("Lean module list disagrees with the Lake configuration.")
    for path in [*PROJECT.glob("*.lean"), SINGLE]:
        if re.search(r"\b(?:sorry|admit|axiom|sorryAx)\b", path.read_text()):
            raise RuntimeError(f"Review the source of {path.name} for proof gaps.")
    counts = [audit((BASE / "verification" / (name + ".log")).read_text(), source)
              for name, source in (("single", SINGLE), ("modular", PROJECT / "Verify.lean"))]
    if counts[0] != counts[1]:
        raise RuntimeError(f"Different report counts {counts}.")
    print(f"Archived logs passed the audit for {len(modules)} modules and {counts[0]} reports per edition.")
    print("Use 'standalone' or 'modular' to recompile the proofs.", flush=True)


def lean(edition: str) -> None:
    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "1")
    if edition == "modular":
        subprocess.run(["lake", "build"], cwd=PROJECT, env=env, check=True)
        path = PROJECT / "Verify.lean"
    else:
        path = SINGLE
    process = subprocess.run(["lake", "env", "lean", str(path.relative_to(PROJECT))],
                             cwd=PROJECT, text=True, check=False, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, env=env)
    print(process.stdout)
    process.check_returncode()
    total = audit(process.stdout, path)
    print(f"Lean {edition} build passed with {total} axiom reports.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=("manifest", "standalone", "modular", "numeric", "all"),
                        nargs="?", default="manifest")
    parser.add_argument("--jobs", type=int, default=1, help="Simultaneous Python checks")
    args = parser.parse_args()
    if args.suite in {"manifest", "all"}:
        manifest()
    for edition in ("standalone", "modular"):
        if args.suite in {edition, "all"}:
            lean(edition)
    if args.suite in {"numeric", "all"}:
        subprocess.run([sys.executable, "-B", "run_tests.py", "--jobs", str(args.jobs)],
                       cwd=BASE / "checks", check=True)


if __name__ == "__main__":
    main()

