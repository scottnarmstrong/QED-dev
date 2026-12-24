# Sharp-damping scans for set (e), with the repaired engine

Results: `docs/campaign/SETE-MARGINS-SHARP.md` on `hd6-local`. Offline checks, not proofs.

**Engine fault.** `eng3.cpp` with `forest.py` in `../margins/` and `../residual/` can silently drop series terms when
a soft term or the self-energy prefactor has negative order. Do not use margins from there for f3b, f3e, f3g, f3i,
f3j with soft terms. `eng4.cpp` and the `forest.py` in this folder are the repaired versions.

    sh build.sh
    export QED_ROOT=/path/to/QED-dev      # the Lean data are read from there, read-only

Run from inside this folder. `LIM` is the time limit in seconds, `DIMD` the dimension.

| command | what it does |
|---|---|
| `DIMD=4 python3 scan.py j 1 0/1` | margins of f3j, ray entries <= 1, chunk 0 of 1 (about 10 s) |
| `CTRL=1 DIMD=987654321 python3 scan.py e 1 0/1` | controls of f3e |
| `python3 hscan.py 4 2 all 0/1` | margins of f3h (`ctrl` in place of `all`: controls) |
| `DIMD=4 python3 nsd2fix.py j 1 os 0/1` | f3j with the earlier study damping, repaired |
| `python3 twoloop.py dr 1/1000000` | two-loop check |
| `python3 c2_compact.py 4` | f3h C2 as one polynomial, in units of 768 |
| `python3 soft1.py 7` | one-soft faces at odd d |
| `KIND=S DIMD=4 python3 scan2.py 2b 3 0/1` | two-loop mass shift y2 (`2a`, `2b`) |
| `DIMD=4 python3 scan_j2.py 2b 3 0/1` | two-loop F1 with soft letters (`CTRL=1`: controls) |
| `python3 tree.py` | tree value of the F1 trace |

`scan_summary.txt` is the merged summary of the full scans on the day of the commit; `t1_*` rows are reruns with the
study damping, some still running.
