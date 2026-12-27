# Four loops, the decimals of group IV(a) (18 diagrams): audit and checks

Record of 2026-12-27. The statement, the numerical method and the data were audited by one independent AI agent reader who had no part in the proofs.
This is not a refereed review by people.

## What is proved

The theorem is `coefficient_decimals` in [Final.lean](../../QED/FourLoop/SetFourA/Num/Grid/Final.lean), namespace `QED.FourLoop.SetFourA.Num.GridData`.
It has no hypothesis beyond "A is a coefficient of the group".

- **Number.** Every coefficient A of (α/π)⁴ of group IV(a), light-by-light with one electron loop on one of the photons, together with its
  counterterms, satisfies

  |A − 0.5988420720314218204646| ≤ 10⁻²⁰.

- **Existence** is a separate theorem, `isOrderNineLimit_IVa` in [GroupTheorem.lean](../../QED/FourLoop/SetFour/GroupTheorem.lean), audited
  [before](FOUR-GROUPS-AUDIT.md). `coefficient_IVa_iff` there identifies A with an explicit integral.

**Not claimed.** The theorems say nothing about the other groups or about the existence of the complete four-loop coefficient.

## How the number is proved

The coefficient is an integral over three variables. The loop integrals inside it are evaluated in closed form with logarithms, arctangents and
dilogarithms. The outer integral is replaced by a finite sum: equal steps in the logarithm of the loop momentum, and Gauss rules for the other two
variables. Theorems bound the difference by 6·10⁻²¹. The sum has 5,608,248 terms at 262,308 pairs of the other two variables. Lean's kernel encloses it
with integer arithmetic in 7,372 row theorems (345 files), with a total width that allows an error of 3.0·10⁻²¹. Rounding the decimal costs
4.95·10⁻²³. Together this is 9.05·10⁻²¹.

The numbers in the files are written by a script. Nothing is assumed about them: the kernel tests the Gauss rules, the constants, the list of
pieces, every row, the sums and the last inequality.

## What the reader checked

- **Statement.** The theorem speaks about the same diagrams and counterterm parts as the exact formula audited before. No hypothesis is left. The theorem
  that every Gauss rule used is correct enters the final proof.
- **Closed form and bounds.** The integrand from its definitions agrees with the closed form at 22 points. The stated bounds for the analytic continuation, the
  tails and the size of the integrand hold in all samples, with a large margin. Samples do not prove a bound; the proof is in Lean.
- **Own value.** The reader computed the integral again with their own program, own grid and own nodes, in multiple precision:
  0.5988420720314218204646495133. It differs from the proved decimal by 5·10⁻²³, well inside the proved error. It starts from the closed form of the integrand, whose table of coefficients was read from the Lean files; the grid,
  the nodes and all other numbers are the reader's. An estimate from coarser steps gives an error of about 10⁻²⁸. This is a high-precision computation, not a rigorous bound.
- **Data, in exact arithmetic outside Lean.** The 71 pieces cover each step of the grid exactly once, the rows cover each piece without gap or overlap, and the
  sums of all row bounds give the stated value and error.
- **Whole rows.** For six rows of two smaller grids the reader's own interval values lie inside the bounds, and bounds that miss the true value by less than one
  unit of the last place are rejected.
- **Changed data.** Tests with changed files, to see that wrong data cannot pass:
  - a small test grid: 39 changed versions, all rejected; 600 random formats, no false bound accepted;
  - three complete row files of the final grid (9, 20 and 54 rows), 7 rows changed in each: 17 of 21 changes rejected, no unchanged row rejected;
  - one Gauss rule (three changes), six changes of the constants, three changes of the allowed errors: all rejected;
  - the final sum: one bound raised, one lowered, one file used twice, the value shifted, the error made smaller, one partial sum changed: all six rejected.

  Four changed rows were accepted, correctly, because their statements stay true. In `rowBound6006` and `rowBound6058` the changed digit made
  the interval wider on both sides, so it still contains the value. In `rowBound6011` and `rowBound6070` the statement was not changed, only the number of
  terms of a series used in the proof (62 for 70, 24 for 32), and the kernel found that the shorter series is still sufficient.
- **Limit of the constants.** The constants are proved for precisions up to 336 bits. A table for 352 bits is rejected.
- **Compilation from source.** The reader compiled 145 files with Lean itself into an empty folder, without error: all 114 files of theory in
  `QED/FourLoop/SetFourA/Num`, the Gauss rules, the constants, the pieces, 23 of the 345 row files, the final sum and the final theorem. The row files are 20 chosen at
  random (36, 49, 58, 62, 64, 115, 117, 121, 129, 144, 159, 189, 198, 205, 211, 277, 297, 316, 336, 339) and 1, 63 and 320.
- **Axioms.** All 467 modules of `QED/FourLoop/SetFourA/Num` use only `propext`, `Classical.choice` and `Quot.sound`. The reader followed all dependencies of the final theorem: it uses
  all 7,372 row theorems and 345 file theorems, and no placeholder. There is no `sorry`, no `native_decide`, no raised limit, and no file above 1.5 MB.

**Not recomputed by the reader.** The other 322 row files come from the long run of the authors, which compiled them from source and rejected none; the reader used
their compiled form, whose axioms and statements were checked. The modules outside `QED/FourLoop/SetFourA/Num` were taken from the existing build. The reader did not use a second proof checker.

## Comparison with the literature

| | Value |
| --- | --- |
| Proved here | 0.5988420720314218204646 ± 10⁻²⁰ |
| Laporta (2017), [arXiv:1704.06996](https://arxiv.org/abs/1704.06996), Table 2 | 0.598842072031421820464649513201747727836 |

The difference is 5·10⁻²³. The published value is a comparison only. It is not used in any proof, and the reader found it in no script that writes the data.

## Open remarks

None that blocks the result. The bounds for the analytic continuation are larger than necessary by many orders of magnitude; this costs computing time only.
