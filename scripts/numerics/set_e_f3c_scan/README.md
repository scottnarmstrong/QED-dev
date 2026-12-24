# Ray scan of f3c (terms 1, P, Q)

For comparison with the scans of the study branch. Python 3 with `python-flint` (and `mpmath` for `geom.py`).

**Limitation.** `rays.py` multiplies every term by the inverse square of its own U at every d. The exact power
U^(-d/2) is not used, so the run at d != 4 tests the coefficients only. It is not a check of the margin away from d = 4.

| file | content |
|---|---|
| `num.py` | numerator in block coordinates at d = 4, from the Lean label tables; writes `P4.pkl` (about 1.5 min) |
| `numd.py D` | the same at an integer d, with the completion of `../set_e_completions`; writes `PdD.pkl` |
| `rays.py PICKLE MAXENTRY N TERMS [SEED]` | margins modulo 2^61 - 1; TERMS is `1PQ`, `1P`, `1Q` or `1`; `JOBS` sets the processes |
| `controls.py PICKLE TERMS` | five vectors, among them the critical rays of P and Q |
| `geom.py` | numerical check of the block formulas, gates and size bounds |
| `rays_2026-12-24.log` | results of the full runs |

Results in the log: with 1, P, Q the smallest margin is 1, on 1,500 vectors at d = 4 and on 1,200 vectors at
d = 987654321 (modulo the prime). The controls in the log are at d = 4, on the 255 vectors with entries 0 and 1:
without P the margin is 0 only at (0,1,1,0,1,1,1,1), without Q only at (1,1,0,1,1,1,1,0).
`controls.py` finds the same zeros at d = 987654321; there only its five vectors were run.
The vectors are a sample, not a complete list of rays.

After the paths were made relative, the two numerators were rebuilt and equal the original ones, and `controls.py`
was run in the six cases. The full scans were not repeated with the packaged script.
