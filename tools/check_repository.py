"""Offline integrity and navigation checks for the collected research."""
import ast
from collections import Counter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit

import catalog
import lean_replay

ROOT = Path(__file__).resolve().parents[1]
SKIP = {".git", ".lake", ".venv", "__pycache__", ".pytest_cache", ".mypy_cache",
        ".idea", ".vscode", "venv", "dist", "build"}
# GitHub inline relative links, including percent escapes and one level of parentheses.
LINK = re.compile(r"(?<!\\)\]\((<?(?:[^\s()<>]|\([^()\s]*\))+>?)(?:\s+\"[^\"]*\")?\)")
MARKER = re.compile(r"(?m)^(?:private |public )?axiom\s|\b(?:sorryAx|native_decide|sorry)\b|:=\s*(?:by\s+)?admit\b")
LOCAL = re.compile(r"(?:/(?:home|Users)/[\w.-]+/|file:/+" + r"(?:home|Users)/|[A-Z]:\\Users\\\w+\\)")
CREDENTIAL = re.compile(r"(?:-----BEGIN [A-Z ]*PRIVATE KEY-----|gh[pousr]_[A-Za-z0-9]{32,}|"
                        r"github_pat_[A-Za-z0-9_]{60,}|AKIA[0-9A-Z]{16}|https?://[^/\s:]+:[^/\s]+@)")


def sources():
    for base, dirs, names in os.walk(ROOT):
        dirs[:] = [d for d in dirs if d not in SKIP]
        for name in dirs + names:
            p = Path(base)/name
            if p.is_symlink():
                raise ValueError(f"Unreviewed symbolic link {p.relative_to(ROOT)}")
        for name in names:
            if name != ".DS_Store":
                yield Path(base)/name


def check_links(p, s, errors):
    n = 0
    for match in LINK.finditer(s):
        href = match[1].strip("<>")
        if href.startswith(("#", "https://", "http://", "mailto:")):
            continue
        if not re.search(r"[a-zA-Z_/]", href) or "\\" in href:
            continue
        parsed = urlsplit(href)
        if parsed.scheme:
            errors.append(f"{p.relative_to(ROOT)} unsupported link scheme {parsed.scheme}")
            continue
        dest = unquote(parsed.path)
        if not dest or ("/" not in dest and "." not in dest):
            continue
        q = (p.parent/dest).resolve()
        if dest.startswith("/") or not q.is_relative_to(ROOT) or not q.exists():
            line = s[:match.start()].count("\n")+1
            errors.append(f"{p.relative_to(ROOT)}:{line} missing {href}")
        n += 1
    return n


def main():
    if sys.version_info < (3,11):
        raise SystemExit("Python 3.11 or newer required")
    for args in (["work/verify_coverage.py"],
                 ["foundations/additive-matching-i-v/verify.py","manifest"]):
        subprocess.run([sys.executable,"-B",*args],check=True,cwd=ROOT)
    errors = []
    counts = Counter()
    seen = {}
    for p in sources():
        rel = p.relative_to(ROOT)
        key = rel.as_posix().casefold()
        if key in seen:
            errors.append(f"File names differ only in case {seen[key]} and {rel}")
        seen[key] = rel
        counts[p.suffix] += 1
        if p.suffix == ".pdf":
            if not p.read_bytes().startswith(b"%PDF-"):
                errors.append(f"{rel} missing PDF signature")
            continue
        if p.suffix in {".olean", ".ilean", ".pyc", ".pt", ".npz", ".key", ".pem"} or p.name.startswith(".env"):
            errors.append(f"{rel} excluded local artifact")
            continue
        try:
            s = p.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            errors.append(f"{rel} unexpected binary")
            continue
        if LOCAL.search(s) or CREDENTIAL.search(s):
            errors.append(f"{rel} appears to contain a machine path or credential")
        if p.suffix == ".py":
            ast.parse(s,filename=str(rel))
        if p.suffix == ".md":
            counts["links"] += check_links(p,s,errors)
        if p.suffix == ".lean" and MARKER.search(s):
            errors.append(f"{rel} proof marker needs review")
        if p.parent == ROOT/"work"/"standalone" and p.suffix == ".lean":
            digest = hashlib.sha256(p.read_bytes()).hexdigest()
            if digest not in p.with_suffix(".txt").read_text()[:350]:
                errors.append(f"{rel} standalone digest mismatch")
            counts["standalone"] += 1
    if counts["standalone"] != 9:
        errors.append("Expected nine standalone editions")
    for name in lean_replay.GROUPS:
        lean_replay.plan(name)
    if catalog.DOC.read_text(encoding="utf-8") != catalog.render():
        errors.append("Refresh docs/catalog.md with python3 tools/catalog.py --write")
    if errors:
        raise SystemExit("\n".join(errors))
    print("PASS", counts["standalone"], "standalone source digests")
    print("PASS", counts[".py"], "Python syntax checks and", len(lean_replay.GROUPS), "Lean dependency plans")
    print("PASS", counts["links"], "local Markdown file links in", counts[".md"], "documents")
    print("PASS", len(seen), "files including", counts[".lean"], "Lean sources and", counts[".pdf"], "PDFs")
    print("No Lean build or remote URL fetch was performed by this check.")


if __name__ == "__main__":
    main()
