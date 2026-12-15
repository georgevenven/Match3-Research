"""Replay a deterministic, standard-library subset in disposable directories."""
from difflib import unified_diff
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
EXACT = [
    ("experiments/summary.py", "summary.txt"),
    ("sprint/Triadic/check.py", "check.txt"),
    ("sprint/Arithmetic/check.py", "check.txt"),
    ("sprint/Arithmetic/robust_check.py", "robust_check.txt"),
    ("sprint/Arithmetic/syndrome_check.py", "syndrome_check.txt"),
    ("sprint/Arithmetic/Decoder/check.py", "check.txt"),
    ("sprint/AB/Simultaneous/check.py", "check.txt"),
    *[(f"sprint/AB/LiuProjection/{name}.py", name+".txt") for name in
      ("check", "filter", "small")],
    ("sprint/AB/Spread/verify_spread.py", "tests.txt"),
    ("sprint/AB/Spread/batch.py", "batch.txt"),
    ("sprint/AB/Tomar/verify_tomar.py", "verify_tomar.txt"),
    ("sprint/AB/CubeRoot/verify_cuberoot.py", "tests.txt"),
    ("sprint/AB/CubeRoot/cover.py", "cover.txt"),
    *[(f"sprint/Columns/{name}.py", name+".txt") for name in
      ("check", "logarithmic", "approximate", "smoothing", "products", "winner", "adaptive", "shared")],
    ("sprint/AB/RankCompilerAudit/audit_checks.py", "tests.txt"),
    ("sprint/AB/RankVerify/verify_rank_track_a.py", "tests.txt"),
]


def run(source, reference=None, *args):
    directory = ROOT / source
    with tempfile.TemporaryDirectory(prefix="match3-smoke-") as stage:
        temp = Path(stage)
        for f in directory.parent.iterdir():
            if f.is_file() and not f.is_symlink() and f.suffix in {".py", ".csv"}:
                shutil.copyfile(f, temp/f.name)
        # Isolated mode disables user site packages. The positional scripts import siblings.
        flags = ["-B", "-E", "-S"] if source.startswith("foundations/") else ["-B", "-I", "-S"]
        proc = subprocess.run([sys.executable, *flags, directory.name, *args],
                              cwd=temp, capture_output=True, text=True)
        if proc.returncode:
            print(proc.stdout[-2400:], proc.stderr[-2400:], file=sys.stderr)
            raise SystemExit(f"{source} exited with code {proc.returncode}")
        if reference is not None:
            saved = directory.with_name(reference).read_text(encoding="utf-8")
            if saved.splitlines() != proc.stdout.splitlines():
                diff = unified_diff(saved.splitlines(), proc.stdout.splitlines(),
                                    fromfile=reference, tofile="new output", lineterm="")
                print("\n".join(diff)[:2600], file=sys.stderr)
                raise SystemExit(f"{source} produced different output")
        print("PASS", source, *args, flush=True)


def main():
    run("foundations/two-layer-positional/verify.py", None, "quick")
    for script, result in EXACT:
        run(script, result)
    print(f"PASS {len(EXACT)+1} selected suites, including {len(EXACT)} transcript comparisons")


if __name__ == "__main__":
    main()
