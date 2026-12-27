#!/usr/bin/env python3
"""Reproduce the generated Lean files of group IV(a) and compare them byte for byte.

The scripts run in a temporary directory; no file of the repository is changed. This is not a proof
check: Lean does not trust the scripts.

  regenerate.py                    everything (long: the rows of the grid)
  regenerate.py --no-rows          the files outside SetFourA/Num/Grid/ (a few minutes)
  regenerate.py --rows 1 2 3       these, and the files Grid/Rows1.lean, Rows2.lean, Rows3.lean
  --jobs N                         number of parallel processes for the rows (default 2)
  --work DIR                       keep the work files in DIR; finished rows are not computed again
"""
import argparse
import concurrent.futures
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[3]
NUM = ROOT / "QED/FourLoop/SetFourA/Num"
DIGITS = "20"
STEP = 60  # rows in one process
BLOCK_FILE = "EvalNumbers.lean"  # written by hand except for one block of numbers


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--no-rows", action="store_true")
    parser.add_argument("--rows", nargs="+", type=int)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--work", type=pathlib.Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = args.work.resolve() if args.work else pathlib.Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        return run(args, work)


def run(args, work) -> int:
    for script in HERE.glob("*.py"):
        shutil.copy(script, work)
    env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1", "QED_ROOT": str(ROOT),
           "OMP_NUM_THREADS": "1", "OPENBLAS_NUM_THREADS": "1"}
    out = work / "out"
    out.mkdir(exist_ok=True)

    def step(*cmd):
        print("running", *cmd[:4], flush=True)
        subprocess.run([sys.executable, *map(str, cmd)], cwd=work, env=env, check=True, stdout=subprocess.DEVNULL)

    # the integer table of the closed form
    step("exact_coefficients.py")
    step("weighted_table.py")
    step("write_table_data.py", out / "TableData.lean")
    # the certificates of the reduction
    for kind in "STR":
        step("field_pivots.py", kind, 30)
        step("field_certificates.py", kind)
    step("write_reduction_data.py", out)
    step("write_node_table.py", out / "NodeTableData.lean")
    step("write_tail_table.py", out / "TailTable.lean")
    step("write_bernoulli.py", work / "bernoulli.txt")

    same, differ = [], []

    def compare(made, committed):
        ok = committed.is_file() and made.read_bytes() == committed.read_bytes()
        (same if ok else differ).append(str(committed.relative_to(ROOT)))

    for path in sorted(out.glob("*.lean")):
        compare(path, NUM / path.name)
    block = (work / "bernoulli.txt").read_text(encoding="utf-8")
    block_ok = block in (NUM / BLOCK_FILE).read_text(encoding="utf-8")

    if not args.no_rows:
        step("choose_grid.py", DIGITS)
        grid = ("grid_files.py", DIGITS, work)
        if args.rows:
            members = {str(k): [int(q) for q in re.findall(
                r"^theorem rowBound(\d+) ", (NUM / f"Grid/Rows{k}.lean").read_text(encoding="utf-8"), re.M)]
                for k in args.rows}
            (work / "parts.json").write_text(json.dumps(members))
            wanted = sorted(q for qs in members.values() for q in qs)
            jobs = [("some", *wanted[i:i + STEP]) for i in range(0, len(wanted), STEP)]
        else:
            count = int(subprocess.run([sys.executable, *map(str, grid), "count"], cwd=work, env=env,
                                       check=True, capture_output=True, text=True).stdout.split()[-1])
            jobs = [("rows", a, a + STEP) for a in range(0, count, STEP)
                    if not (work / f"rows/{a:06d}.json").is_file()]
        shutil.rmtree(work / "lean", ignore_errors=True)
        print(f"computing {len(jobs)} jobs of at most {STEP} rows", flush=True)
        with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
            done = 0
            for _ in pool.map(lambda job: subprocess.run(
                    [sys.executable, *map(str, grid), *map(str, job)], cwd=work, env=env, check=True,
                    stdout=subprocess.DEVNULL), jobs):
                done += 1
                if done % 10 == 0:
                    print(f"  {done} of {len(jobs)} jobs done", flush=True)
        if args.rows:
            step(*grid, "part", *args.rows)
        else:
            step(*grid, "files")
            made = {p.name for p in (work / "lean").glob("*.lean")}
            differ.extend(f"not written: Grid/{p.name}" for p in sorted((NUM / "Grid").glob("*.lean"))
                          if p.name not in made)
        for path in sorted((work / "lean").glob("*.lean")):
            compare(path, NUM / "Grid" / path.name)

    print(f"\n{len(same)} whole files agree byte for byte, {len(differ)} differ")
    for name in differ:
        print("  differs:", name)
    print(f"block of numbers in {BLOCK_FILE}:", "agrees" if block_ok else "DIFFERS")
    return 1 if differ or not block_ok else 0


if __name__ == "__main__":
    raise SystemExit(main())
