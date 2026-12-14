#!/usr/bin/env python3
"""Static portability and coverage verifier for the Match3 Lean project.

Uses only the Python 3.11+ standard library. Checks lakefile target coverage,
manifest portability, toolchain version alignment, Lean import closure and
acyclicity, forbidden Lean escape hatches, Verify.lean symbol resolution,
Python script syntax and fixture pairing, and absence of local machine paths.
"""

from __future__ import annotations

import argparse
import ast
import json
import re
import sys
import tomllib
from pathlib import Path

STD_PREFIXES = ("Mathlib", "Std", "Init", "Lean")
FORBIDDEN_LEAN_KEYWORDS = (
    "sorry",
    "admit",
    "axiom",
    "unsafe",
    "native_decide",
    "implemented_by",
    "dbg_trace",
)
PRIVATE_PATH_PATTERN = re.compile(
    r"(?:"
    + r"/home/"
    + r"|/Users/"
    + r"|/root/"
    + r"|C:\\\\Users\\\\"
    + r"|file:///"
    + r")"
)


def strip_lean_comments(text: str) -> str:
    """Remove Lean line and nested block comments for static keyword scans."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if ch == '"':
            in_string = True
            i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def check_project(root: Path, strict_clean: bool) -> list[str]:
    errors: list[str] = []

    if strict_clean:
        for forbidden_dir in (".lake", "__pycache__"):
            if (root / forbidden_dir).exists():
                errors.append(f"Build or cache directory present: {forbidden_dir}")

    # Check for stray compiled artifacts outside .lake and __pycache__
    for p in sorted(root.rglob("*")):
        rel_parts = p.relative_to(root).parts
        if ".lake" in rel_parts or "__pycache__" in rel_parts:
            continue
        if p.is_symlink():
            errors.append(f"Symlink found: {p.relative_to(root)}")
        if p.is_file() and p.suffix in {".olean", ".ilean", ".pyc", ".pyo", ".c", ".o"}:
            errors.append(f"Compiled artifact present: {p.relative_to(root)}")

    # 1. Toolchain, lakefile.toml, and lake-manifest.json alignment
    toolchain_path = root / "lean-toolchain"
    lakefile_path = root / "lakefile.toml"
    manifest_path = root / "lake-manifest.json"

    for req in (toolchain_path, lakefile_path, manifest_path):
        if not req.is_file():
            errors.append(f"Missing required project file: {req.name}")
    if errors:
        return errors

    toolchain = toolchain_path.read_text(encoding="utf-8").strip()
    toolchain_ver = toolchain.split(":", 1)[1] if ":" in toolchain else ""

    lakefile = tomllib.loads(lakefile_path.read_text(encoding="utf-8"))
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    # Check mathlib version alignment
    req_mathlib = [r for r in lakefile.get("require", []) if r.get("name") == "mathlib"]
    if len(req_mathlib) != 1:
        errors.append("lakefile.toml must declare exactly one mathlib requirement")
    else:
        lf_rev = req_mathlib[0].get("rev")
        if toolchain_ver and lf_rev != toolchain_ver:
            errors.append(
                f"Version mismatch between lean-toolchain ({toolchain_ver}) and lakefile.toml mathlib rev ({lf_rev})"
            )
        git_url = req_mathlib[0].get("git", "")
        if not git_url.startswith("https://"):
            errors.append(f"Non-HTTPS mathlib git URL in lakefile.toml: {git_url}")

    # Check manifest portability
    if manifest.get("packagesDir") != ".lake/packages":
        errors.append(f"Unexpected packagesDir in lake-manifest.json: {manifest.get('packagesDir')}")
    if manifest.get("lakeDir") != ".lake":
        errors.append(f"Unexpected lakeDir in lake-manifest.json: {manifest.get('lakeDir')}")
    man_mathlib = [pkg for pkg in manifest.get("packages", []) if pkg.get("name") == "mathlib"]
    if len(man_mathlib) != 1:
        errors.append("lake-manifest.json must list exactly one mathlib package")
    elif toolchain_ver and man_mathlib[0].get("inputRev") != toolchain_ver:
        errors.append(
            f"Version mismatch between lean-toolchain ({toolchain_ver}) and lake-manifest.json mathlib inputRev ({man_mathlib[0].get('inputRev')})"
        )
    for pkg in manifest.get("packages", []):
        if pkg.get("type") != "git":
            errors.append(f"Non-git package in lake-manifest.json: {pkg.get('name')} ({pkg.get('type')})")
        url = pkg.get("url", "")
        if not url.startswith("https://"):
            errors.append(f"Non-HTTPS package URL in lake-manifest.json: {pkg.get('name')} ({url})")
        if not pkg.get("rev"):
            errors.append(f"Unpinned package revision in lake-manifest.json: {pkg.get('name')}")

    # 2. Lean files vs lakefile.toml roots
    lean_files = sorted(root.glob("*.lean"))
    lean_mods = {p.stem for p in lean_files}

    libs = lakefile.get("lean_lib", [])
    declared_roots: list[str] = []
    for lib in libs:
        declared_roots.extend(lib.get("roots", [lib["name"]]))
    declared_root_set = set(declared_roots)

    if len(declared_roots) != len(declared_root_set):
        errors.append("Duplicate root entries in lakefile.toml")

    missing_roots = sorted(lean_mods - declared_root_set)
    extra_roots = sorted(declared_root_set - lean_mods)
    if missing_roots:
        errors.append(f"Lean files missing from lakefile.toml roots ({len(missing_roots)}): {missing_roots[:10]}")
    if extra_roots:
        errors.append(f"lakefile.toml roots without matching .lean files ({len(extra_roots)}): {extra_roots[:10]}")

    # 3. Local import graph, acyclicity, reachability from Verify, and keyword scan
    imports: dict[str, list[str]] = {}
    mod_texts: dict[str, str] = {}
    for p in lean_files:
        text = p.read_text(encoding="utf-8")
        mod_texts[p.stem] = text
        mod_imps: list[str] = []
        for line in text.splitlines():
            m = re.match(r"^\s*import\s+([A-Za-z0-9_.]+)", line)
            if m:
                imp = m.group(1)
                mod_imps.append(imp)
                if imp not in lean_mods and not imp.startswith(STD_PREFIXES):
                    errors.append(f"Unresolved import in {p.name}: {imp}")
        imports[p.stem] = mod_imps

        cleaned = strip_lean_comments(text)
        for kw in FORBIDDEN_LEAN_KEYWORDS:
            if re.search(rf"\b{kw}\b", cleaned):
                errors.append(f"Forbidden keyword '{kw}' found in {p.name}")

    # Cycle detection
    visit_state: dict[str, int] = {}
    def dfs(node: str, stack: list[str]) -> None:
        visit_state[node] = 1
        for dep in imports.get(node, []):
            if dep not in lean_mods:
                continue
            st = visit_state.get(dep, 0)
            if st == 1:
                cycle = stack[stack.index(dep):] + [dep]
                errors.append("Import cycle detected: " + " -> ".join(cycle))
            elif st == 0:
                dfs(dep, stack + [dep])
        visit_state[node] = 2

    for mod in sorted(lean_mods):
        if visit_state.get(mod, 0) == 0:
            dfs(mod, [mod])

    # Reachability from Verify
    if "Verify" not in lean_mods:
        errors.append("Entry module Verify.lean is missing")
    else:
        reachable: set[str] = set()
        queue = ["Verify"]
        while queue:
            cur = queue.pop()
            if cur in reachable:
                continue
            reachable.add(cur)
            for dep in imports.get(cur, []):
                if dep in lean_mods:
                    queue.append(dep)
        unreached = sorted(lean_mods - reachable)
        if unreached:
            errors.append(f"Lean modules unreachable from Verify.lean ({len(unreached)}): {unreached[:10]}")

        # 4. Verify.lean #check / #print / #print axioms symbol check
        verify_refs = re.findall(
            r"^\s*#(?:check|print\s+axioms|print)\s+([A-Za-z0-9_.]+)",
            mod_texts["Verify"],
            re.M,
        )
        for ref in verify_refs:
            parts = ref.split(".")
            mod = parts[0]
            tail = parts[-1]
            if mod not in mod_texts:
                errors.append(f"Verify.lean references missing module {mod} in {ref}")
            elif not re.search(rf"\b{re.escape(tail)}\b", mod_texts[mod]):
                errors.append(f"Verify.lean references missing symbol {ref}")

    # 5. Python script syntax and check_* <-> *_results.txt pairing
    py_files = sorted(root.glob("*.py"))
    for p in py_files:
        try:
            ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
        except SyntaxError as exc:
            errors.append(f"Python syntax error in {p.name}: {exc}")

    check_stems = sorted(p.stem.removeprefix("check_") for p in py_files if p.name.startswith("check_"))
    result_stems = sorted(p.stem.removesuffix("_results") for p in root.glob("*_results.txt"))
    if check_stems != result_stems:
        only_py = sorted(set(check_stems) - set(result_stems))
        only_txt = sorted(set(result_stems) - set(check_stems))
        if only_py:
            errors.append(f"check_*.py scripts missing *_results.txt fixture: {only_py}")
        if only_txt:
            errors.append(f"*_results.txt fixtures missing check_*.py script: {only_txt}")

    # 6. Private local path scan across text files (excluding this script's own regex)
    text_suffixes = {".lean", ".py", ".txt", ".toml", ".json", ".md"}
    this_file = Path(__file__).resolve()
    for p in sorted(root.iterdir()):
        if not p.is_file() or p.resolve() == this_file:
            continue
        if p.suffix not in text_suffixes and p.name != "lean-toolchain":
            continue
        content = p.read_text(encoding="utf-8", errors="replace")
        for line_no, line in enumerate(content.splitlines(), 1):
            if PRIVATE_PATH_PATTERN.search(line):
                errors.append(f"Private path pattern in {p.name}:{line_no}")

    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Match3 Lean project coverage and portability.")
    parser.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parent,
        help="Path to the Lean project directory (defaults to script directory).",
    )
    parser.add_argument(
        "--strict-clean",
        action="store_true",
        help="Also fail if .lake or __pycache__ directories exist.",
    )
    args = parser.parse_args()
    root = args.root.resolve()
    errors = check_project(root, strict_clean=args.strict_clean)

    lean_count = len(list(root.glob("*.lean")))
    check_py_count = len(list(root.glob("check_*.py")))
    fixture_count = len(list(root.glob("*_results.txt")))

    if errors:
        print(f"FAIL ({len(errors)} issues found in {root.name}):")
        for err in errors:
            print(f"  - {err}")
        return 1

    print(
        f"PASS: {lean_count} Lean modules (all listed in lakefile.toml and reachable from Verify.lean), "
        f"{check_py_count} Python checks with {fixture_count} result fixtures, portable manifest and toolchain aligned."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
