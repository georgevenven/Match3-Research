"""Reproduce results without modifying the archive. Default checks need only Python."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def run(*args):
    print("Running", *[Path(a).name if isinstance(a, Path) else a for a in args], flush=True)
    env = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1")
    subprocess.run([sys.executable, "-B", "-E", *args], cwd=HERE, check=True, env=env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--benchmark", action="store_true", help="rerun constructive controls")
    parser.add_argument("--null", action="store_true", help="refit leakage probes with NumPy")
    parser.add_argument("--train", action="store_true", help="refit all 111 CPU models with PyTorch")
    args = parser.parse_args()
    run("audit.py", "--check", "--data")
    run("analyze_views.py", "--check")
    run("contrasts.py", "--check")
    run("certificate.py", "--check")
    run("coverage.py", "--check")
    run("-m", "unittest", "-q", "CacheControl.test_cache_control")
    if args.benchmark:
        run("controls.py", "--check")
        run("key_precision.py", "--check")
        run("-m", "CacheControl.run_benchmark")
    if args.null:
        run("paired_null.py", "--check")
    if args.train:
        run("positive.py")
        run("raw.py", "--check")
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp)/"diagnostics.csv"
            run("diagnose.py", "--out", dest)
            if dest.read_bytes() != (HERE/"results"/dest.name).read_bytes():
                raise ValueError("diagnostic masks differ from archive")
            print("PASS: all 3,528 pairs of prediction masks reproduced")


if __name__ == "__main__":
    main()
