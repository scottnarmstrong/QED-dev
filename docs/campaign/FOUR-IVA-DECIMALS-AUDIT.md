# Four loops, the decimals of group IV(a) (18 diagrams): audit and checks

**Since D-96 the number is proved to 50 decimals by a new proof; its audit is in the [last section](#the-new-proof-with-50-decimals-d-96).** The sections before it
describe the first proof (20 decimals, D-81). Its files are no longer in the repository, except `Final.lean`, whose theorems now follow from the new one.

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

## The new proof with 50 decimals (D-96)

Record of 2026-12-28. The new files were audited by two independent AI agent readers who had no part in the proofs. This is not a refereed review by people.

**What is proved.** `coefficient_IVa_near` in [Decimals.lean](../../QED/FourLoop/LoopA/NumA/Decimals.lean), namespace `QED.FourLoop.LoopA.NumA`: every coefficient A of (α/π)⁴ of
group IV(a) satisfies |A − 0.5988420720314218204646495132017477278361449958473783923| ≤ 10⁻⁵⁰. The only hypothesis is that A is a coefficient of the group. The two theorems of
[Final.lean](../../QED/FourLoop/SetFourA/Num/Grid/Final.lean) (error 10⁻²⁰) have the same statements as before and follow from it.

**How.** The coefficient is an integral over the mass of one photon. The integrand is a limit of dimensionally regularized integrals, which stored certificates reduce to 57 functions.
Lean proves the differential equations of these functions and their behaviour at both ends. An approximate solution of the adjoint equations is followed from infinity to the mass 0;
the kernel tests the equations, every residual, the joints and the ends. Nothing is assumed about the stored numbers.

**What the readers checked.**
- Part 1 (first reader), integral over the photon mass and link to the exact formula: passed. The statements were compared with a separate text of the claims; the factor of the target was derived by hand, and its 1,149 labels agree with the output of
  another program. 36 false inputs were refused. The reader compiled the 18 files of this part from source.
- Part 2 (second reader), families of integrals and general theorems for the ends of a row: passed. The test at the ends was compared with the exact criterion in 5,040 cases and accepted nothing false. Changed tables of convergence,
  bounds and limits, and changes in three of the certificates, were refused, or accepted only where the changed statement stays true. One remark for later use: the test refuses
  some true limits that do not occur here.
- Part 3 (second reader), the row and the assembly: passed. The 44 further equations used at the two ends are proved, and the reader also compared 25 of them with an exact computation outside Lean. Changes in the
  system, bounds, legs, joints and ends of the real row were refused, except where the changed statement stays true or another theorem of the proof checks the changed entry. The reader compiled 65 files from
  source, byte for byte equal to the build. The sum of all errors is 2.5·10⁻⁵¹.
- Part 4 (second reader), the certificates of the equations and of the target, and the joint commit: passed, on the joint commit of all files. The final theorems have no premise about data; every definition below their statements is the one of the
  earlier `main`. All 46 equations from certificates and the 11 equations of constant functions enter the proof. No file, document or frozen statement that stays needs a deleted theorem.

**Compilation and axioms.** All 144 new and changed files were compiled from source with an empty cache, without an error, in 51 minutes of processor time (3,072 s, user and system; 23 minutes on the clock; largest process 5.6 GB). The four final theorems, and all 6,849 constants of these files with everything below them (218,084 constants), use only `propext`, `Classical.choice` and `Quot.sound`; the new files declare no axiom. Below the statements of the two theorems of D-81 are the same 5,342 constants as before, with the same types and values; below those of the two new theorems is no constant from a new file.

**Sealed statements.** The parallel version of the check of the frozen statements passed on the commit with the Lean files, with 326 names. The original version (`scripts/check_frozen_anchors.py`)
was started on the same files; the landing does not wait for it.

**Limits of the audit.** Three of the certificates were tested with false inputs, the others not; that a certificate which passes the test gives a true equation is a theorem in Lean. No second proof checker was used.

**Size.** The statement above that no file is larger than 1.5 MB holds only for the first proof. In the new one six files are larger: `Leg09` (2.15 MB), `TargetRows0` (1.81 MB), `Leg00` (1.63 MB), `Leg04` (1.61 MB), `SystemRows1` (1.55 MB) and `SystemRows4` (1.50 MB).

**Comparison with the literature.** Laporta (2017), arXiv:1704.06996, Table 2: 0.598842072031421820464649513201747727836. The proved value rounds to it. The published value is not used in any proof.
