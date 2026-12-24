# d-dependent scaleless completions of the ten set (e) families (D-68.5)

Computed offline by the he6 session, 2026-12-24. Numerical and exact computer algebra, **not Lean proofs**.
Meant for comparison with the laptop session's own computation, which owns this packet.

**Identity.** For each family, summed over its five insertions, the full pointwise trace numerator is
`(1/48) (target(d) + completion(d))`, with `target` the certificate target `f3XTarget` over Z[d]. The exact
form for general d, with the projector, is in the header of `loader.py`.

**Data.** `data/f3X_completion.json`: label (exponents of D1..D9 in the certificates' convention) to the
coefficients of d^0, d^1, ... `loader.completion('f3h')` returns a dictionary; no dependencies.

**Method.** Exact traces modulo a large prime at random points in the integer dimensions 4 to 13. Per
dimension the numerator is solved for as a polynomial, with 1100 unknown coefficients and 1210 points, so 110 spare points; then a polynomial in d is
fitted through dimensions 4 to 10. `fit.py` writes a data file only if all of the following hold.

| check | result |
|---|---|
| dimensions 11, 12, 13, not used in the fit, agree exactly | passed, all ten families |
| every label of the completion lies in a declared zero sector | passed, all ten |
| value at d = 4 equals `f3XScalelessRemainder` | passed, all ten; repeated with separate code (`check_d4.py`) |
| mirror pairs b/e and d/f agree for all d under one relabelling | passed (`check_d4.py`) |
| explicit gamma matrices at random momenta (`explicit.py`) | passed, all ten families, two random points per dimension, largest relative error 8e-14 (`explicit_results.txt`) |

| family | labels | degree in d | explicit gamma matrices |
|---|---|---|---|
| f3a | 99 | 5 | passed at d = 4, 5, 6, 7 |
| f3b | 121 | 5 | passed at d = 4, 5, 6, 7 |
| f3c | 110 | 5 | passed at d = 4, 5, 6, 7 |
| f3d | 58 | 5 | passed at d = 4, 5, 6, 7 |
| f3e | 121 | 5 | passed at d = 4, 5, 6 |
| f3f | 58 | 5 | passed at d = 4, 5, 6 |
| f3g | 127 | 5 | passed at d = 4, 5, 6, 7 |
| f3h | 66 | 5 | passed at d = 4, 5, 6, 7, 8 |
| f3i | 34 | 5 | passed at d = 4, 5, 6, 7 |
| f3j | 0 (the target is already complete for all d) | - | passed at d = 4, 5, 6, 7 |

f3e and f3f were computed from their own traces and also equal the mirrors of f3b and f3d.

**Reproduce.** `QED_ROOT=<repository> PY=python3 sh run.sh 7`, then `python3 fit.py 7` (families a..j are
0..9; needs python-flint and a C++17 compiler). `python3 check_d4.py` needs only Python;
`QED_ROOT=<repository> python3 explicit.py 7 5` (family, dimension) needs numpy.

**Lean tables.** `python3 gen_lean.py` writes `QED/ThreeLoopE/SetETraceCompletion{ABC,DEFG,HIJ}.lean`
from `data/`. Lean checks the value at d = 4 and the zero sectors, not the trace identity.
