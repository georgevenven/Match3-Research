"""Render a portable directory index from the research files."""
import argparse
from pathlib import Path
import re
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[1]
DOC = ROOT / "docs" / "catalog.md"
S = ROOT / "sprint"
TYPES = {".md", ".lean", ".py", ".cpp", ".sh", ".txt", ".log"}


def natural(s):
    return [int(t) if t.isdigit() else t.casefold() for t in re.split(r"(\d+)", str(s))]


def link(f, title=None):
    address = "../" + quote(f.relative_to(ROOT).as_posix())
    return "[" + (title or f.name) + "](" + address + ")"


def heading(f):
    match = re.search(r"^#\s+(.+)$", f.read_text(encoding="utf-8"), re.M)
    if not match:
        return f.stem.replace("_", " ")
    h = re.sub(r"\[([^]]+)\]\([^)]*\)", r"\1", match[1])
    h = re.sub(r"^Sprint\s+(?:AB/)?\S+?\s*(?:[—:–-])\s+", "", h)
    h = h.strip().replace(r"\(", "$").replace(r"\)", "$")
    h = h.replace("|", r"\|").replace("[", r"\[").replace("]", r"\]")
    return h


def listing(folder, deep=False):
    files = folder.rglob("*") if deep else folder.iterdir()
    return sorted((p for p in files if p.is_file() and p.suffix in TYPES and
                   not any(part.startswith(".") or part == "__pycache__"
                           for part in p.relative_to(S).parts)), key=lambda p: natural(p.relative_to(ROOT)))


def render():
    out = [
        "# Research catalog", "",
        "[Results](results.md) · [Correction register](corrections.md) · "
        "[Reproduction](reproduce.md) · [Papers](../foundations/README.md) · [Lean core](../work/README.md) · "
        "[Experiments](../experiments/README.md)", "",
        "This index links to the drafts by their original titles. Some titles describe attempts that were later "
        "refuted. Check the correction register before relying on an exponent. Folder links include local tests, "
        "captured outputs and companion proofs.", "",
        "[Collections](#collections) · [Second round](#second-round) · [Top-level notes](#top-level-notes) · "
        "[Earlier studies](#earlier-studies) · [Proof files](#proof-files) · [Other checks](#other-checks)", "",
    ]

    def section(title, folders):
        out.extend(["## " + title, "", "| Folder | Reports and notes | Companion files |",
                    "| --- | --- | --- |"])
        for d in folders:
            files = listing(d, deep=True)
            if not files:
                continue
            md = [p for p in files if p.suffix == ".md"]
            entries = [link(p, heading(p)) for p in md]
            sources = [p for p in files if p.suffix in {".py", ".sh", ".cpp"}]
            proofs = [p for p in files if p.suffix == ".lean"]
            logs = [p for p in files if p.suffix in {".txt", ".log"}]
            desc = "<br>".join(entries) if entries else "Checks and sources"
            more = []
            if proofs:
                more.append(link(proofs[0]) if len(proofs) == 1 else f"{len(proofs)} Lean files")
            if sources:
                more.append(" · ".join(link(p) for p in sources) if len(sources) <= 2
                            else f"{len(sources)} programs")
            if logs:
                more.append(link(logs[0]) if len(logs) == 1 else f"{len(logs)} records")
            out.append(f"| {link(d)} | {desc} | {' · '.join(more) or '—'} |")
        out.append("")

    collections = [S / name for name in ("Arithmetic","Columns","DeepUpper","Geometry",
                                          "MultiTarget","Triadic","Valiant")]
    def folders(d, exclude=()):
        return sorted((p for p in d.iterdir() if p.is_dir() and p not in exclude
                       and not p.name.startswith(".") and p.name != "__pycache__"),
                      key=lambda p: natural(p.name))
    section("Collections", collections)
    section("Second round", folders(S / "AB"))
    out.extend(["## Top-level notes", "", "| File | Subject | Same-name check |", "| --- | --- | --- |"])
    for f in listing(S):
        if f.suffix == ".md":
            check = f.with_suffix(".py")
            out.append(f"| {link(f)} | {heading(f)} | {link(check) if check.exists() else '—'} |")
    out.append("")
    section("Earlier studies", folders(S, collections+[S / "AB"]))
    for title, ext in (("Proof files", ".lean"), ("Other checks", ".py")):
        out.extend(["## " + title, "", "Standalone entries in the notebook root. "
                    "The collection links above include their own sources.", ""])
        for f in listing(S):
            if f.suffix != ext or (ext == ".py" and f.with_suffix(".md").exists()):
                continue
            record = f.with_suffix(".txt")
            out.append("- " + link(f) + (" · " + link(record) if record.exists() else ""))
        out.append("")
    return "\n".join(out).rstrip() + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Replace docs/catalog.md")
    args = parser.parse_args()
    result = render()
    if args.write:
        DOC.write_text(result, encoding="utf-8")
    elif not DOC.is_file() or DOC.read_text(encoding="utf-8") != result:
        raise SystemExit("Catalog differs. Run python3 tools/catalog.py --write")
    print("PASS catalog", result.count("]("), "links")
