# Set (e) study scripts (archive; do not merge)

**Warning (2026-12-24): engine fault.** `eng3.cpp` with `forest.py` in `margins/` and `residual/` can drop series
terms in families with soft terms (f3b, f3e, f3g, f3i, f3j). Use the repaired engine in `sharp/`; see `sharp/README.md`.

Offline scripts behind `docs/campaign/SETE-E6P0.md` (`margins/`) and `docs/campaign/SETE-RESIDUAL.md`
(`residual/`) on `hd6-local`. They are working files: numerical and mod-p evidence, not proofs. The two
documents list which script gives which result.

Setup: Python 3 with numpy, scipy, sympy, mpmath, and a C++17 compiler.

    sh build.sh                             # compiles the engines into both folders
    export QED_ROOT=/path/to/QED-dev        # the Lean data are read from there, read-only

Run each script from inside its own folder. Rerun on 2026-12-24 from this cleaned copy (macOS, M1 Pro):

| command | checks | result |
|---|---|---|
| `margins/`: `python3 final.py j 4` | f3j, original damped terms | min margin 1, 32 rays, 30 s |
| `residual/`: `python3 nsmd.py j 3 os 0/8` | f3j, undamped terms, on-shell mass, random d; chunk 0 of 8 | min margin 1, 41 vectors, 25 s |
| `residual/`: `python3 hmar.py 3 0 40` | f3h, undamped terms, ray cap 3 | min margin 1, all 41 vectors, 1 s |
| `residual/`: `python3 ring4.py`, `heavy2.py`, `heavy_m2.py`, `book.py` | ring identity, V = W, model mass shift, forest list | as reported |

- `nsmd.py j` takes the dimension from `DIMD` (default 987654321, mod 2^61 - 1); use `DIMD=4` for d = 4.
  Run all chunks `0/8` to `7/8` for the full list.
- The default cap and chunk above are quick checks, not the full scans quoted in the documents.
- `residual/*.pkl` are caches written by these scripts. Unpickling runs code; if you prefer not to trust
  them, delete them and rerun the script that writes each one (search for the file name).
- Not independent of the study: rerunning these checks reproducibility. An independent check needs new code.
- Changes from the originals: the repository path is read from `QED_ROOT`, `build.sh` is portable (Linux not
  tested), and helper files specific to the laptop were removed.
