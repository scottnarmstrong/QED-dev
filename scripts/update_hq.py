#!/usr/bin/env python3
"""Render the generated tables of README.md and docs/DEVELOPMENT.md. This is not a Lean proof checker."""

from __future__ import annotations

import argparse
from datetime import date
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEDGER = ROOT / "docs/campaign/progress.json"
README = ROOT / "README.md"
GUIDE = ROOT / "docs/DEVELOPMENT.md"
START = "<!-- HQ:progress:start -->"
END = "<!-- HQ:progress:end -->"
SIZE_START = "<!-- HQ:size:start -->"
SIZE_END = "<!-- HQ:size:end -->"
STATUSES = {"planned", "in_progress", "done"}
FOUR = ROOT / "docs/campaign/four-loops.json"
FOUR_START = "<!-- HQ:fourloops:start -->"
FOUR_END = "<!-- HQ:fourloops:end -->"
KINDS = {"setup", "preparation", "formal", "comparison"}


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def evidence_path(value: str) -> Path:
    require(isinstance(value, str) and bool(value), "Empty evidence path")
    path = (ROOT / value).resolve()
    require(path.is_relative_to(ROOT), f"Evidence leaves repository: {value}")
    require(path.is_file(), f"Missing evidence file: {value}")
    return path


def validate(data: dict) -> None:
    require(data.get("schema_version") == 1, "Unsupported ledger schema")
    date.fromisoformat(data["updated"])
    require(bool(data.get("history")), "A scope history is required")
    require(bool(data.get("tracks")), "No campaign tracks")
    identifiers: set[str] = set()
    for track in data["tracks"]:
        require(track["kind"] in KINDS, f"Unknown track kind: {track['kind']}")
        require(bool(track["items"]), f"Empty track: {track['id']}")
        for entry in [track, *track["items"]]:
            key = entry["id"]
            require(isinstance(key, str) and bool(key), "Missing identifier")
            require(key not in identifiers, f"Duplicate identifier: {key}")
            identifiers.add(key)
            title = entry["title"]
            require(isinstance(title, str) and bool(title), f"Missing title: {key}")
            require("|" not in title and "\n" not in title, f"Invalid title: {key}")
        for item in track["items"]:
            key = item["id"]
            require(item["status"] in STATUSES, f"Unknown status: {key}")
            require(isinstance(item["evidence"], list), f"Invalid evidence: {key}")
            paths = [evidence_path(value) for value in item["evidence"]]
            if item["status"] != "done":
                continue
            require(bool(paths), f"Completed item lacks evidence: {key}")
            if track["kind"] == "formal":
                require(any(path.suffix == ".lean" for path in paths),
                        f"Completed formal item lacks Lean evidence: {key}")
                require(bool(item.get("validation")),
                        f"Completed formal item lacks validation record: {key}")
                evidence_path(item["validation"])


def render(data: dict, four: dict) -> str:
    lines = ["| Part | State |", "| --- | --- |"]
    here = sum(group["here"] for group in four["groups"])
    for track in data["tracks"]:
        if track["id"] == "HIGH":  # shown as four-loop diagrams, from four-loops.json
            total = four["total"]
            state = (f"Complete: {total} of {total} diagrams" if here == total else
                     f"In progress: {here} of {total} diagrams" if here else "Planned")
            if here == total and four.get("still_to_come"):
                state += f" ({four['still_to_come']})"
            lines.append(f"| [Four loops](../README.md#the-891-diagrams-by-group), electron alone | {state} |")
            continue
        items = track["items"]
        done = sum(item["status"] == "done" for item in items)
        state = ("Complete" if done == len(items) else
                 f"In progress: {done} of {len(items)} milestones"
                 if any(item["status"] != "planned" for item in items) else "Planned")
        lines.append(f"| {track['title']} | {state} |")
    return "\n".join(lines)


def render_size() -> str:
    tracked = subprocess.run(
        ["git", "ls-files", "-z", "--", "*.lean"], cwd=ROOT,
        check=True, capture_output=True, text=True,
    ).stdout
    lean_paths = [path for path in tracked.split("\0") if path]
    lean_lines = sum(len((ROOT / path).read_text(encoding="utf-8").splitlines())
                     for path in lean_paths)
    return (f"The repository has {len(lean_paths):,} Lean files with {lean_lines:,} lines, "
            "without the files that are too large for Git.")


def validate_four(data: dict) -> None:
    require(data.get("schema_version") == 1, "Unsupported four-loop schema")
    date.fromisoformat(data["updated"])
    names = [group["id"] for group in data["groups"]]
    require(len(set(names)) == len(names), "Duplicate four-loop group")
    require(sum(group["diagrams"] for group in data["groups"]) == data["total"],
            "Four-loop groups do not add up to the total")
    for group in data["groups"]:
        require(0 <= group["here"] <= group["diagrams"],
                f"Invalid four-loop counts: {group['id']}")
        require(not any("|" in str(value) for value in group.values()),
                f"Invalid four-loop text: {group['id']}")
        evidence_path(group["theorem"])
    evidence_path(data["sum_theorem"])
    tenth = 10 ** 10
    require(sum(round(float(value(group["value"])) * tenth) for group in data["groups"])
            == round(float(value(data["sum"])) * tenth),
            "The rounded contributions do not add up to the sum")
    if any(group["here"] for group in data["groups"]):
        paths = [evidence_path(value) for value in data["evidence"]]
        require(any(path.suffix == ".lean" for path in paths)
                and any(path.suffix == ".md" for path in paths),
                "Merged four-loop results need Lean evidence and an audit record")


def value(text: str) -> str:
    return text.replace("−", "-")


def render_four(data: dict) -> str:
    lines = ["| Group | What the diagrams look like | Diagrams | Proved contribution |",
             "| --- | --- | ---: | ---: |"]
    for group in data["groups"]:
        lines.append(f"| **{group['id']}** | {group['what']} | {group['diagrams']} | "
                     f"[{group['value']}]({group['theorem']}) |")
    lines.append(f"| **Sum** | | **{data['total']}** | "
                 f"**[{data['sum']}]({data['sum_theorem']})** |")
    return "\n".join(lines)


def splice(text: str, start: str, end: str, body: str) -> str:
    require(text.count(start) == text.count(end) == 1, f"Expected one pair of markers: {start}")
    before, rest = text.split(start, 1)
    _, after = rest.split(end, 1)
    return before + start + "\n" + body + "\n" + end + after


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="fail if the ledger is invalid or HQ is stale")
    args = parser.parse_args()
    try:
        data = json.loads(LEDGER.read_text(encoding="utf-8"))
        validate(data)
        four = json.loads(FOUR.read_text(encoding="utf-8"))
        validate_four(four)
        front = README.read_text(encoding="utf-8")
        guide = GUIDE.read_text(encoding="utf-8")
        new_front = splice(front, FOUR_START, FOUR_END, render_four(four))
        new_front = splice(new_front, SIZE_START, SIZE_END, render_size())
        new_guide = splice(guide, START, END, render(data, four))
        if args.check:
            require((front, guide) == (new_front, new_guide),
                    "HQ is stale; run python3 scripts/update_hq.py")
            print("HQ check passed: ledgers, evidence paths, and tables agree.")
        else:
            for path, old, new in ((README, front, new_front), (GUIDE, guide, new_guide)):
                if old != new:
                    path.write_text(new, encoding="utf-8")
            print("HQ tables updated from the campaign ledgers.")
        return 0
    except (KeyError, TypeError, ValueError, OSError,
            subprocess.CalledProcessError) as error:
        print(f"HQ check failed: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
