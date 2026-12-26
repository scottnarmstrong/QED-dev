#!/usr/bin/env python3
"""Reproduce the generated Lean files under QED/FourLoop/ and compare them byte for byte.

The generators run in a temporary directory and write flat module names; the only change made here is
the module path in import lines. Usage: regenerate.py [--write]. This is not a proof check."""
import os, pathlib, re, shutil, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RUNS = ("census open_routes newton_rows chain_certificates mixed_scalar chain_catalogues triple_paths "
        "same_photon eta_constants precision corner_data catalogue sources marks row_check pair_search "
        "source_check probe_check strip_check origin mixed_rows marked_rows panels solitary").split()
FLAG = {"census": ["--export"], "mixed_rows": [], "marked_rows": [], "panels": [], "solitary": []}
IMPORT = re.compile(r"^((?:public )?(?:meta )?import (?:all )?)([\w.]+)", re.M)


def main() -> int:
    where = {}
    for path in sorted((ROOT / "QED/FourLoop").rglob("*.lean")):
        if path.stem in where:
            raise SystemExit(f"two modules named {path.stem}")
        where[path.stem] = path
    module = {stem: ".".join(p.relative_to(ROOT).with_suffix("").parts) for stem, p in where.items()}
    env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1"}
    same, changed = 0, []
    with tempfile.TemporaryDirectory() as tmp:
        for script in HERE.glob("*.py"):
            shutil.copy(script, tmp)
        for name in RUNS:
            subprocess.run([sys.executable, name + ".py", *FLAG.get(name, ["--write"])], cwd=tmp, env=env,
                           check=True, stdout=subprocess.DEVNULL)
        for out in sorted(pathlib.Path(tmp).glob("*.lean")):
            if out.stem not in where:
                continue
            text = IMPORT.sub(lambda m: m[1] + module.get(m[2], m[2]), out.read_text(encoding="utf-8"))
            if where[out.stem].read_text(encoding="utf-8") == text:
                same += 1
            else:
                changed.append(out.stem)
                if "--write" in sys.argv[1:]:
                    where[out.stem].write_text(text, encoding="utf-8")
    print(f"{same} generated files agree, {len(changed)} differ", *changed[:20])
    return 1 if changed and "--write" not in sys.argv[1:] else 0


if __name__ == "__main__":
    raise SystemExit(main())
