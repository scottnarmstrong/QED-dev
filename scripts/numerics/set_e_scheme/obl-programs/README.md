# Programs of `OBLIGATIONS-EXACT.md` (O2 to O6, O12 of `H3-v4.md`)

Offline checks for set (e). No Lean, not proofs in Lean. "Exact" = identity of polynomials with d as a variable, all coefficients compared. `[X]` = modulo 2^31 - 1, `[N]` = numerical.

    QED_ROOT=/path/to/QED-dev sh run.sh [OUTDIR]

`QED_ROOT` is a checkout of the branch `he6` (it has the Lean tables of target and completion); it is only read. Needed: Python 3 with `python-flint`, `sympy`, `numpy`; a C++ compiler.
Optional: `PYTHON`, `CXX`, `JOBS` (default 4). Outputs go to `OUTDIR` (default `new/`); compare with `diff -r out OUTDIR`.
Only the last digits in `ctest_*.out` can differ.
The run takes a few minutes; the largest process is `soft_all.py d` with 12 GB of memory, then `soft_all.py i` with 6.4, `c` with 2.8 and `a` with 1.3 GB. Every other program needs less than 1 GB. Choose `JOBS` accordingly.
"False" appears in the outputs only for controls, for a divisibility or sign test that is information only (`f3h_base.out`, `f3h_terms.out`). Intermediate files (`f3h/gen_*.json`, `f3h/sym2`) are made by the run.

| program | what it checks | kind |
|---|---|---|
| `obl/exact.py` | module: lifted numerators from the Lean tables, own two-loop traces, soft weights, formula (1) | |
| `obl/b.py`, `g.py`, `h.py`, `i.py`, `j.py` | f3b, f3g, f3h, f3i, f3j: mass rows (O2), leading part = c * label (O4, K1), value of the D letter by formula (1), nested letters (O5), omitted pairs (O6) | exact |
| `obl/two.py` | f2a, f2b on the charge side (O12), with controls | exact |
| `obl/soft_all.py F` | lower bound for the order of the bare density of f3F on its 7 soft faces (O3) | exact |
| `obl/delta.py` | the same for the mass insertion | exact |
| `obl/ccoef3.py F deg k seed` | C letters of f3i, f3j: c + 4 F2 is a total derivative in the electron parameters at a random (a1, a2, d). `CTL=1`: control with 3 in place of 4, must fail | [X] |
| `obl/ctest.py F nodes d` | the same value by quadrature | [N] |
| `obl/ccoef.py`, `num2l.py`, `common.py` | helpers: C-letter setup; own traces; parser of the Lean data | |
| `f3h/base.py`, `ins.py` | f3h: numerator and insertions; to be run first, in this order | exact |
| `f3h/forest.py` | f3h: insertion rows, order of A and B, sum of the C letters | exact |
| `f3h/terms.py` | f3h: D letter, soft row, the pair {D,A} - {D,C,A} = 0 | exact |
| `f3h/data.py`, `dens.py`, `dterm.py`, `objs.py`, `sym2.cpp` | helpers | |

Origin: `obl/` is by packet `scheme`; `obl/common.py` is a copy from `scripts/numerics/set_e_completions/`. `f3h/` is by packet `f3hdef`; `objs.py` and `sym2.cpp` there are the laptop session's (`set-e-study-scripts`).
Paths, output names and the format of the intermediate files were changed for this folder, and unused parts were cut; no formula was.

The laptop session's exact proof of the C letters is not here; see `docs/campaign/SETE-OBLIGATIONS-REVIEW.md` on `hd6-local`.
