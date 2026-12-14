"""Run selected independent checks without changing the archived reference data.

    python -B run_tests.py --jobs 2
    python -B run_tests.py block_counts dyadic_trials

Only the grid Fourier checks need python-flint. Timings and last-place errors of
the floating point sanity checks depend on Python version and platform.
"""
import argparse
import os
import concurrent.futures
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parents[3] / "work"
NAMES = sorted(f.stem[6:] for f in HERE.glob("check_*.py"))
def run(name):
    env = dict(os.environ, PYTHONOPTIMIZE="0", PYTHONDONTWRITEBYTECODE="1")
    with tempfile.TemporaryDirectory(prefix="additive-") as d:
        root = Path(d)
        for f in HERE.glob("check_*.py"):
            shutil.copy2(f,root)
        p = subprocess.run([sys.executable,"-B","check_"+name+".py"], cwd=root,env=env,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        out=root/(name+"_results.txt")
        report=out.read_text(encoding="utf-8") if out.is_file() else p.stdout
        if p.returncode or not re.search(r"\bPASS\b",report) or "Traceback (most recent" in p.stdout:
            raise RuntimeError(name+" failed\n"+p.stdout[-4000:])
        return name,report

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--jobs",type=int,default=1,help="Maximum simultaneous scripts")
    ap.add_argument("--out",type=Path,help="Write fresh reports here")
    ap.add_argument("tests",nargs="*",help="Names without check_ or .py. Default is all")
    a=ap.parse_args()
    tests=a.tests or sorted(NAMES,key=lambda s:(s!="matchk",s))
    if set(tests)-set(NAMES) or a.jobs<1:
        ap.error("Use a positive --jobs count and tests from "+", ".join(NAMES))
    if a.out is not None:
        a.out.mkdir(parents=True,exist_ok=True)
    completed=0
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
        for future in concurrent.futures.as_completed([ex.submit(run,t) for t in tests]):
            name,result=future.result()
            if a.out is not None:
                (a.out/(name+"_results.txt")).write_text(result,encoding="utf-8")
            print(name,"PASS",flush=True)
            completed+=1
    print(f"Passed {completed} of {len(tests)} checks.")

if __name__=="__main__":
    main()

