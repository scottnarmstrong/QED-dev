#!/usr/bin/env python3
"""Check the border between Git and the release archives of group V.

The generated proof files of the 478 diagrams of group V outside set 3 are not in Git.
They come from the release archives that `certificates/group-v-478/manifest.json` lists.
This script reads files only. It does not check any proof. It fails unless

* no Lean file tracked under `QED/` imports a project module that Git does not hold, so that
  `lake build` works in a checkout without the archives;
* no path is both in Git and in the manifest;
* the three final theorem files shown in `certificates/group-v-478/theorems/` have the SHA-256
  written in `SHA256SUMS` there, the manifest lists the archived files with the same SHA-256, and
  installed copies under `QED/`, if there are any, are equal to them.

As long as the archives are not published, the manifest is not in Git. The script then checks the
rest, says so and ends with exit code 2.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
FOLDER = ROOT / "certificates/group-v-478"
IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.«»]+)", re.M)


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def header(path: Path) -> str:
    """The text before the first documentation block or declaration; imports stand only there."""
    lines = []
    depth = 0
    for line in path.read_text(encoding="utf-8").split("\n"):
        opened = line.count("/-")
        if depth == 0 and not opened:
            word = line.split(" ", 1)[0]
            if line.strip() and word not in {"module", "public", "meta", "import", "prelude"}:
                if not line.startswith("--"):
                    break
            lines.append(line)
        depth += opened - line.count("-/")
        if line.startswith("public section"):
            break
    return "\n".join(lines)


def tracked() -> set[str]:
    names = subprocess.run(["git", "ls-files", "-z", "QED.lean", "QED"], cwd=ROOT, check=True,
                           capture_output=True).stdout.decode().split("\0")
    return {name for name in names if name.endswith(".lean")}


def archived() -> dict[str, str] | None:
    """Path and SHA-256 of every archived file, or None as long as the list is not published."""
    if not (FOLDER / "manifest.json").exists():
        return None
    manifest = json.loads((FOLDER / "manifest.json").read_text(encoding="utf-8"))
    return {path: item["sha256"] for archives in manifest["parts"].values()
            for archive in archives for item in archive["files"]
            for path in (item["path"], *item.get("aliases", ()))}


def main() -> int:
    errors = []
    git = tracked()
    for name in sorted(git):
        for module in IMPORT.findall(header(ROOT / name)):
            if module.split(".")[0] == "QED" and module.replace(".", "/") + ".lean" not in git:
                errors.append(f"{name} imports {module}, which is not in Git")
    data = archived()
    if data is not None:
        errors += [f"{name} is in Git and in the archives" for name in sorted(git & data.keys())]
    shown = [line.split() for line in (FOLDER / "theorems/SHA256SUMS").read_text().splitlines()]
    if len(shown) != 3:
        errors.append("SHA256SUMS does not list the three theorem files")
    for value, name in shown:
        if digest(FOLDER / "theorems" / Path(name).name) != value:
            errors.append(f"the shown text of {name} does not have the SHA-256 of SHA256SUMS")
        if data is not None and data.get(name) != value:
            errors.append(f"the archived {name} is not the shown text")
        if (ROOT / name).exists() and digest(ROOT / name) != value:
            errors.append(f"the installed {name} is not the shown text")
    for error in errors[:20]:
        print(error, file=sys.stderr)
    if errors:
        print(f"GROUP V CHECK FAILED: {len(errors)} errors", file=sys.stderr)
        return 1
    if data is None:
        print(f"GROUP V CHECK INCOMPLETE: {len(git)} Lean files in Git need no archived module and "
              "the 3 theorem texts have their SHA-256, but certificates/group-v-478/manifest.json "
              "is not there yet: it comes when the archives are published")
        return 2
    print(f"GROUP V CHECK OK: {len(git)} Lean files in Git need no archived module, "
          f"{len(data)} archived files, 3 theorem texts equal")
    return 0


if __name__ == "__main__":
    sys.exit(main())
