"""Check public documentation/paths and optionally refresh the file manifest.

This does not compile Lean or establish analytic estimates. Run the separate
lean/verify_remainder.py first. Only files selected by Git's public inventory
(tracked plus non-ignored untracked files) enter this check and manifest.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-manifest", action="store_true")
    args = parser.parse_args()
    supplement = Path(__file__).resolve().parent
    root = supplement.parent.parent
    output = subprocess.check_output(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"], cwd=root)
    names = sorted(set(output.decode("utf-8").split("\0")) - {""})
    issues, links = [], 0
    markdown = [n for n in names if n.endswith(".md")]
    for name in markdown:
        path = root / name
        if not path.is_file():
            issues.append({"file": name, "issue": "missing public file"})
            continue
        for match in re.finditer(r"\[[^\]\n]*\]\(([^)\n]+)\)", path.read_text(encoding="utf-8-sig")):
            target = match[1].strip()
            if target.startswith("<") and ">" in target:
                target = target[1:target.index(">")]
            else:
                target = target.split(' "', 1)[0]
            if not target or target.startswith("#") or urlsplit(target).scheme:
                continue
            target = unquote(target.split("#", 1)[0].split("?", 1)[0])
            candidate = (path.parent / target).resolve()
            links += 1
            if root != candidate and root not in candidate.parents:
                issues.append({"file": name, "target": target, "issue": "link leaves repository"})
            elif not candidate.exists():
                issues.append({"file": name, "target": target, "issue": "missing local link"})
    prefix = supplement.relative_to(root).as_posix() + "/"
    new_files = [n for n in names if n.startswith(prefix)]
    host_pattern = re.compile(r"(?<![\w])(?:[A-Za-z]:[\\/](?=\S)|/Users/|/home/|\\\\Users\\)")
    text_suffixes = {".md", ".py", ".lean", ".json", ".log", ".txt"}
    for name in new_files:
        path = root / name
        if path.suffix in text_suffixes:
            raw = path.read_bytes()
            if re.search(rb"[\x00-\x08\x0b\x0c\x0e-\x1f]|\r(?!\n)", raw):
                issues.append({"file": name, "issue": "unexpected control character or isolated carriage return"})
            text = path.read_text(encoding="utf-8-sig")
            if host_pattern.search(text):
                # The checker itself necessarily contains its search pattern.
                if path != Path(__file__).resolve():
                    issues.append({"file": name, "issue": "host-specific absolute path"})
        if path.stat().st_size >= 100 * 1024 * 1024:
            issues.append({"file": name, "issue": "file exceeds GitHub ordinary-file limit"})
    report = {
        "date": "2026-12-05", "status": "passed" if not issues else "failed",
        "scope": "Public Markdown local links and new remainder-supplement portable text paths; no mathematical or Lean verification is inferred.",
        "checked_public_markdown_files": len(markdown), "checked_local_links": links,
        "new_supplement_files_checked": len(new_files), "issues": issues,
        "lean_verification_record": "supplements/remainder-closure-20261205/verification/verification.json",
        "coverage_record": "supplements/remainder-closure-20261205/paper/R_COVERAGE_AND_GAPS.md",
    }
    report_path = root / "RESEARCH_DOCUMENTATION_CHECK_20261205.json"
    report_path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    if args.write_manifest and not issues:
        inventory = {n: hashlib.sha256((root/n).read_bytes()).hexdigest()
                     for n in names if n != "FILES_SHA256.json"}
        (root/"FILES_SHA256.json").write_text(
            json.dumps(inventory, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2, ensure_ascii=False))
    return bool(issues)


if __name__ == "__main__":
    raise SystemExit(main())
