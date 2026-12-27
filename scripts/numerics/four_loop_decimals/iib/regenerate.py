#!/usr/bin/env python3
"""Regenerate the generated Lean files of group II(b) under QED/FourLoop/SetTwoB/ and compare them with the repository.

The scripts run in a temporary directory and never write into the repository. The comparison is byte for byte, with
two exceptions which this script states openly: one added line in six panel files and the line breaks of one table file.
Usage: regenerate.py [--keep DIR]. This is not a proof check."""
import os, pathlib, shutil, subprocess, sys, tempfile, time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[3]
LEAN = ROOT / "QED/FourLoop/SetTwoB"
P2 = "2305843009213693921"  # second prime


def steps(out):
    """(directory, script, arguments, extra environment), in order of execution"""
    A, T, V, B, U, W = "angular", "telescope", "start_values", "tables", "panels", "start_panels"
    for name in ("graph_numerators angular_coefficients total_coefficients angular_certificates "
                 "ode_certificates master_derivatives flow_certificates").split():
        yield A, name, [], {}
    yield A, "write_flow_data", [out], {}
    yield A, "write_angular_data", [out], {}
    for seed in range(11, 17):
        yield T, "sample_closure", [seed, 40], {}
    yield T, "reconstruct_closure", [], {}
    yield T, "echelon_basis", [], {"TAG": "a"}
    for job in range(1, 7):
        yield T, "sample_system", [job, 25], {"TAG": "a"}
    yield T, "change_basis", [], {"TAG": "a"}
    yield T, "reconstruct_system", [], {"TAG": "a"}
    for job in range(1, 7):
        yield T, "sample_forms", [job, 45], {"TAG": "a"}
        yield T, "sample_forms", [job, 12], {"TAG": "b", "PRIME": P2}
    for name in ("lift_certificates", "boundary_system"):
        yield T, name, [], {}
    yield T, "write_telescope", [out], {}
    yield T, "write_system", [out], {}
    yield T, "write_path_lists", [out + "/TwinSpacePathData.lean"], {}
    yield B, "end_tables", [], {}
    yield B, "write_tables", [out], {}
    yield V, "residue_tables", [], {}
    yield V, "start_values", [], {}
    yield U, "chain", [700, "../start_values/start_u13.json"], {}
    yield U, "weights", [16, 10, 30, 12, "write"], {}
    for k in range(14):
        yield U, "panel", [k, 372, "-", 16, out], {}
    yield W, "sol", [], {}
    yield W, "weights", [], {}
    for k in range(7):
        yield W, "panel", [k, 432, "out"], {}
    yield W, "join", [432], {}


def adjust(name, text):
    """The one edit made after generation: in the files of panels 8 to 13 one attribute line was added before the
    last theorem."""
    if name in {f"TwinPanel{k}Int.lean" for k in range(8, 14)}:
        mark = "/-- **The passage inside the panel**"
        assert text.count(mark) == 1
        text = text.replace(mark, "attribute [local irreducible] scale in\n" + mark)
    return text


def main() -> int:
    keep = sys.argv[sys.argv.index("--keep") + 1] if "--keep" in sys.argv else None
    with tempfile.TemporaryDirectory() as tmp:
        work = pathlib.Path(keep).resolve() if keep else pathlib.Path(tmp)
        for group in ("angular", "telescope", "start_values", "tables", "panels", "start_panels"):
            shutil.copytree(HERE / group, work / group, dirs_exist_ok=True)
        out = work / "out"
        out.mkdir(exist_ok=True)
        (work / "start_panels/out").mkdir(exist_ok=True)
        env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1", "QED_DIR": str(ROOT / "QED"),
               "OMP_NUM_THREADS": "1", "OPENBLAS_NUM_THREADS": "1"}
        start = time.time()
        for group, name, args, extra in steps(str(out)):
            log = work / group / f"log_{name}.txt"
            with open(log, "a") as handle:
                done = subprocess.run([sys.executable, "-W", "ignore", name + ".py", *map(str, args)],
                                      cwd=work / group, env={**env, **extra}, stdout=handle, stderr=subprocess.STDOUT)
            if done.returncode:
                print(log.read_text()[-3000:])
                raise SystemExit(f"{group}/{name}.py failed")
            print(f"{time.time() - start:7.0f} s  {group}/{name}.py", *[a for a in args if a != str(out)], flush=True)
        for path in (work / "start_panels/out").glob("*.lean"):
            shutil.copy(path, out)
        same, breaks, differ = [], [], []
        for path in sorted(out.glob("*.lean")):
            target = LEAN / path.name
            text = adjust(path.name, path.read_text(encoding="utf-8"))
            have = target.read_text(encoding="utf-8") if target.exists() else None
            if have == text:
                same.append(path.name)
            elif path.name == "TwinSpaceTables.lean" and have is not None and have.split() == text.split():
                breaks.append(path.name)
            else:
                differ.append(path.name)
    print(f"{len(same)} files agree byte for byte")
    for name in breaks:
        print(f"agrees up to line breaks and indentation: {name}")
    for name in differ:
        print(f"DIFFERS: {name}")
    print(f"{len(differ)} files differ")
    return 1 if differ else 0


if __name__ == "__main__":
    raise SystemExit(main())
