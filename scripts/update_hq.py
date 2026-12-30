#!/usr/bin/env python3
"""Render campaign milestone meters. This is not a Lean proof checker."""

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
START = "<!-- HQ:progress:start -->"
END = "<!-- HQ:progress:end -->"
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
    lines = [
        f"**Ledger updated:** {data['updated']}. "
        "Only milestones marked `done` contribute to the meters; "
        "the four-loop row counts diagrams.",
        "",
        "| Workstream | Complete | Milestone meter | State |",
        "| --- | ---: | --- | --- |",
    ]
    here = sum(group["here"] for group in four["groups"])
    for track in data["tracks"]:
        if track["id"] == "HIGH":  # shown as four-loop diagrams, from four-loops.json
            total = four["total"]
            done = f"Numbers merged; still to come: {four['still_to_come']}" if four.get("still_to_come") \
                else "Complete"
            state = done if here == total else "In progress" if here else "Planned"
            lines.append(
                f"| [Four loops](#four-loop-progress-the-891-diagrams-by-group) (diagrams) | "
                f"{here}/{total} | `{split_meter(here, here, total)}` {100 * here / total:.0f}% | {state} |")
            continue
        items = track["items"]
        done = sum(item["status"] == "done" for item in items)
        total = len(items)
        filled = 10 * done // total
        meter = "█" * filled + "░" * (10 - filled)
        state = ("Complete" if done == total else
                 "In progress" if any(item["status"] != "planned" for item in items)
                 else "Planned")
        lines.append(
            f"| {track['title']} | {done}/{total} | "
            f"`{meter}` {100 * done / total:.0f}% | {state} |"
        )
    tracked = subprocess.run(
        ["git", "ls-files", "-z", "--", "*.lean"], cwd=ROOT,
        check=True, capture_output=True, text=True,
    ).stdout
    lean_paths = [path for path in tracked.split("\0") if path]
    lean_lines = sum(len((ROOT / path).read_text(encoding="utf-8").splitlines())
                     for path in lean_paths)
    lines.extend(["", f"**Tracked Lean source files:** {len(lean_paths)}. "
                  f"**Total lines of Lean code:** {lean_lines:,}."])
    return "\n".join(lines)


def validate_four(data: dict) -> None:
    require(data.get("schema_version") == 1, "Unsupported four-loop schema")
    date.fromisoformat(data["updated"])
    names = [group["id"] for group in data["groups"]]
    require(len(set(names)) == len(names), "Duplicate four-loop group")
    require(sum(group["diagrams"] for group in data["groups"]) == data["total"],
            "Four-loop groups do not add up to the total")
    for group in data["groups"]:
        require(0 <= group["here"] <= group["study"] <= group["diagrams"],
                f"Invalid four-loop counts: {group['id']}")
        require(not any("|" in str(value) for value in group.values()),
                f"Invalid four-loop text: {group['id']}")
    if any(group["here"] for group in data["groups"]):
        paths = [evidence_path(value) for value in data["evidence"]]
        require(any(path.suffix == ".lean" for path in paths)
                and any(path.suffix == ".md" for path in paths),
                "Merged four-loop results need Lean evidence and an audit record")


def split_meter(here: int, study: int, total: int, width: int = 10) -> str:
    """Solid: merged and audited here. Shaded: proved in the study only. Any progress shows."""
    def cells(count: int) -> int:
        if not count:
            return 0
        return width if count == total else min(width - 1, max(1, round(width * count / total)))
    solid, reached = cells(here), cells(study)
    return "█" * solid + "▒" * (reached - solid) + "░" * (width - reached)


def render_four(data: dict) -> str:
    groups = data["groups"]
    here, study = (sum(group[key] for group in groups) for key in ("here", "study"))
    total = data["total"]
    lines = [
        f"**Updated:** {data['updated']}. **All groups:** `{split_meter(here, study, total, 30)}` "
        f"{study} of {total} diagrams ({100 * study / total:.0f}%) have a proved number in the "
        f"working study; {here} of them are checked and merged here."
        + (f" Still to come: {data['still_to_come']}." if data.get("still_to_come") else ""),
    ]
    # Open groups first, then the finished ones; each part keeps the order of the ledger.
    for title, finished in (("Still open", False), ("Finished", True)):
        part = [group for group in groups if (group["here"] == group["diagrams"]) == finished]
        if not part:
            continue
        # An open group counts only with the diagrams that are not merged yet.
        count = sum(group["diagrams"] - (0 if finished else group["here"]) for group in part)
        lines.extend([
            "",
            f"#### {title}: {count} diagrams in {len(part)} "
            f"group{'s' if len(part) > 1 else ''}",
            "",
            "| Group | What the diagrams look like | Contribution | Difficulty | Diagrams done | Meter | State |",
            "| --- | --- | ---: | --- | ---: | --- | --- |",
        ])
        for group in part:
            count = group["diagrams"]
            lines.append(
                f"| **{group['id']}** | {group['what']} | {group['value']} | {group['difficulty']} | "
                f"{group['study']}/{count} | `{split_meter(group['here'], group['study'], count)}` | "
                f"{group['state']} |")
    lines.extend(["", "`█` checked and merged here · `▒` proved in the working study, not yet "
                  "checked here · `░` open"])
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
        current = README.read_text(encoding="utf-8")
        expected = splice(current, START, END, render(data, four))
        expected = splice(expected, FOUR_START, FOUR_END, render_four(four))
        if args.check:
            require(current == expected,
                    "HQ is stale; run python3 scripts/update_hq.py")
            print("HQ check passed: ledger, evidence paths, and meters agree.")
        else:
            if current != expected:
                README.write_text(expected, encoding="utf-8")
            print("HQ progress meters updated from the campaign ledger.")
        return 0
    except (KeyError, TypeError, ValueError, OSError,
            subprocess.CalledProcessError) as error:
        print(f"HQ check failed: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
