"""Compile the pinned spread solution and the five local proof modules.

Run in the upstream project's prepared Lake environment. No network calls.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
LOCAL = ("TensorWitness", "Amplified", "Pairing", "Prices", "SpreadProduct")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sources(project):
    manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf8"))
    if [v["rev"] for v in manifest["packages"] if v["name"] == "mathlib"] != [MATHLIB]:
        raise ValueError("Unexpected upstream mathlib pin")
    pinned = {}
    for row in (HERE / "upstream.sha256").read_text(encoding="utf8").splitlines():
        want, filename = row.split()
        file = project / filename
        if sha256(file.read_bytes()).hexdigest() != want:
            raise ValueError("Upstream source mismatch in " + filename)
        name = ".".join(Path(filename).with_suffix("").parts[1:])
        pinned[name] = file
    files = {**pinned, **{key: HERE / (key + ".lean") for key in LOCAL}}
    order = {}

    def visit(name):
        if name in order or name == "Mathlib":
            return
        f = files[name]
        body = f.read_text(encoding="utf8")
        for dep in re.findall(r"^import (\S+)", body, re.M):
            visit(dep)
        order[name] = f

    visit("Main")
    visit("SpreadProduct")
    if set(order) != set(files) or len(pinned) != 24:
        raise ValueError("Unexpected import closure")
    return order


def check_reports(f, text):
    if re.search(r"\bsorryAx\b|uses .sorry.|^.*\berror:", text, re.M):
        raise ValueError("Proof check failed in " + f.name)
    names = re.findall(r"^#print axioms\s+(\S+)", f.read_text(encoding="utf8"), re.M)
    for name in names:
        row = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", text)
        if not row or set(s.strip() for s in row[1].split(",")) - AXIOMS:
            raise ValueError("Unexpected or missing axiom report for " + name)
        print(row[0])
    return len(names)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("upstream", type=Path, help="post_seth_attention_spread_barrier/lean")
    p.add_argument("--list", action="store_true", help="verify hashes and list the build order")
    opts = p.parse_args()
    upstream = opts.upstream.resolve()
    order = sources(upstream)
    if opts.list:
        print(*order, sep="\n")
        return
    lean = os.environ.get("LEAN", "lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not re.search(r"\bversion 4\.35\.0(?:\s|,|$)", version):
        raise SystemExit("Need Lean 4.35.0, got " + version)
    print(version)
    print("Verified SHA-256 for 24 upstream files, mathlib", MATHLIB)
    with tempfile.TemporaryDirectory(prefix="spread-lean-") as build:
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (build, env.get("LEAN_PATH"))))
        reports = 0
        for name, path in order.items():
            out = Path(build) / (name.replace(".", "/") + ".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            root = HERE if name in LOCAL else upstream / "src"
            cmd = [lean, "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                   "--root=" + str(root), "-o", str(out), str(path)]
            print("Checking", name, flush=True)
            proc = subprocess.run(cmd, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True)
            if proc.returncode or name in LOCAL and "warning:" in proc.stdout:
                print(proc.stdout, flush=True)
                proc.check_returncode()
                raise RuntimeError("Local warning in " + name)
            reports += check_reports(path, proc.stdout)
        if reports != 5:
            raise ValueError("Expected five reports")
    print("PASS spread product, 29 modules, 5 axiom reports")


if __name__ == "__main__":
    main()
