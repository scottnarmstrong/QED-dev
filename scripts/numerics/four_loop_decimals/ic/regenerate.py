#!/usr/bin/env python3
"""Reproduce the generated Lean files of group I(c) under QED/FourLoop/SetOneC/ and compare them byte for byte.

The generators run in a temporary directory; nothing in the repository is changed. Needs python-flint,
sympy, mpmath, numpy and scipy. Usage: regenerate.py [--keep]. This is not a proof check."""
import json, os, pathlib, shutil, subprocess, sys, tempfile, time

HERE = pathlib.Path(__file__).resolve().parent
TARGET = HERE.parents[3] / "QED/FourLoop/SetOneC"
# every step reads what earlier steps have written into the working directory; Lean files go to out/
STEPS = [
    *(f"sample_system {i} {i + 11} b" for i in (0, 11, 22, 33)),
    "s_certificates", "s_relations", "l_relations",
    "bridge_certificate", "bridge_identity_text", "write_bridge_flux out/BridgeFlux.lean",
    "write_system out/NumSystem.lean",
    "write_relations_outer out",
    "write_relations_main common - out/NumRelCoef.lean",
    "write_relations_main main main out/NumRelMain.lean",
    "gauged_system", "origin_series", "integer_systems", "panel_weights 2", "panel_solutions 280",
    "write_path_data out", "write_path_identities out", "write_origin_panel 252 out",
    "write_regular_panels 240 out", "end_weights", "write_end_panel 240 out 2 out",
]


def main() -> int:
    env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1", "PYTHONHASHSEED": "0", "OMP_NUM_THREADS": "1",
           "OPENBLAS_NUM_THREADS": "1"}
    tmp = pathlib.Path(tempfile.mkdtemp(prefix="ic-regenerate-"))
    try:
        for script in [*HERE.glob("*.py"), *HERE.glob("*.json")]:
            shutil.copy(script, tmp)
        (tmp / "out").mkdir()
        for step in STEPS:
            name, *args = step.split()
            start = time.time()
            with open(tmp / "log.txt", "a") as log:
                code = subprocess.run([sys.executable, "-W", "ignore", name + ".py", *args], cwd=tmp, env=env,
                                      stdout=log, stderr=subprocess.STDOUT).returncode
            print(f"{step}: {time.time() - start:.0f} s", flush=True)
            if code:
                print((tmp / "log.txt").read_text()[-3000:])
                return 2
        same, changed, unknown = [], [], []
        edits = json.loads((HERE / "hand_edits.json").read_text(encoding="utf-8"))
        for out in sorted((tmp / "out").glob("*.lean")):
            have = TARGET / out.name
            if out.name in edits:          # changes made by hand after generation, see hand_edits.json
                text = out.read_text(encoding="utf-8")
                for old, new in edits[out.name]:
                    if text.count(old) != 1:
                        print("hand edit does not apply:", out.name, repr(old[:80]))
                    text = text.replace(old, new)
                out.write_text(text, encoding="utf-8")
                print("applied the hand edits of", out.name)
            if not have.exists():
                unknown.append(out.name)
            elif have.read_bytes() == out.read_bytes():
                same.append(out.name)
            else:
                changed.append(out.name)
        print(f"agree ({len(same)}):", *same)
        print(f"differ ({len(changed)}):", *changed)
        print(f"written but not in the repository ({len(unknown)}):", *unknown)
        return 1 if changed or unknown else 0
    finally:
        if "--keep" in sys.argv[1:]:
            print("kept", tmp)
        else:
            shutil.rmtree(tmp)


if __name__ == "__main__":
    raise SystemExit(main())
