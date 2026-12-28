# Four loops, the decimals of group IV(c) (48 diagrams): audit and checks

Record of 2026-12-28. The statement, the data and the build were audited by one independent AI agent reader who had no part in the proofs.
This is not a refereed review by people.

## What is proved

The theorems are in [Decimals.lean](../../QED/FourLoop/LoopC/NumC/Decimals.lean), namespace `QED.FourLoop.LoopC.NumC`; the proof is joined in
[Assembly.lean](../../QED/FourLoop/LoopC/NumC/Assembly.lean). `coefficient_IVc_near` has no hypothesis beyond "A is a coefficient of the group".

- **Number** (`coefficient_IVc_near`, and `coefficientIVc_decimals` for the coefficient `a1EightSetIVc`). Every coefficient A of (α/π)⁴ of group IV(c), the light-by-light diagrams with one more photon on the
  line of the electron, together with their counterterms, satisfies |A − (-1.1388228764599745055631544311811117074240321807173871074)| ≤ 10⁻⁵⁰.
- **The coefficient is the one of the exact formula.** `coefficient_IVc_iff` ([OpenGroup.lean](../../QED/FourLoop/SetFour/OpenGroup.lean)) and `coefficient_IVc_iff_limit`
  ([LinkGroup.lean](../../QED/FourLoop/LoopC/LinkGroup.lean)) are unchanged; the first was audited [before](FOUR-IVBC-AUDIT.md), the second at its merge (D-85).

**Not claimed.** The theorem says nothing about the other groups or about the existence of the complete four-loop coefficient.

## How the number is proved

The steps are the ones of IV(b) ([record](FOUR-IVB-DECIMALS-AUDIT.md)), with other integrals and other data. The coefficient is the limit of a finite sum of dimensionally regularized integrals
as the dimension goes to 4 (D-85). Stored certificates reduce this sum, at the electron mass, to 210 basic integrals, up to an error that tends to zero. At dimension 4 the basic integrals
solve a system of linear differential equations in the mass of the closed loop. A stored row follows the solution from the electron mass to infinity, where one basic integral is known exactly and
the others decay. Lean's kernel bounds the defects of the stored row in exact integer arithmetic. Nothing is assumed about the stored numbers.

What differs from IV(b): the equations of the 210 integrals are obtained from a longer system with 223 integrals, whose equations are combinations of stored relations between
integrals ([LongEquations.lean](../../QED/FourLoop/LoopC/NumC/LongEquations.lean)). The passage to the shorter system also uses that two combinations of integrals vanish at the electron mass
([PointValues.lean](../../QED/FourLoop/LoopC/NumC/Long/PointValues.lean)). Both facts are proved.

## What the reader checked

- **Statement.** `coefficient_IVc_near` has one hypothesis, that A is a coefficient of the group; `coefficientIVc_decimals` has none. All definitions in the statements are the ones of `main`, unchanged. The reader counted the 48 diagrams and the 30 diagrams with counterterms by hand.
- **Excluded points.** The differential equations are proved outside a finite set of points. The reader checked that the proof crosses these points with proved analyticity and continuous coefficients, so that the equations hold at every x > 0.
- **Relations between the integrals.** Ten relations connect the integrals of the row with the ones of the solved system. All ten are proved: six by decay at infinity, one by regularity at x = 1, one by a double zero, and two by a value at x = 1 that follows from two certificates. No assumption is left.
- **Changed data.** On the final tables the reader changed coefficients, signs, degrees, columns, labels, maps of functions, factors and stored equations: 45 false inputs were refused and 15 true ones accepted. The case of a missing relation was tested on the list of relation numbers, not by building the theorem without the relation.
- **Axioms.** For both theorems and six main steps: `propext`, `Classical.choice` and `Quot.sound`.
- **Compilation.** The reader compiled 101 of the 1,034 new files from source: 89 of the final commit, of which 60 were drawn at random, and 12 at an earlier commit with the identical text. There were no errors. The compiled files of the 89 are identical, by checksum, to the ones of the shared build. The reader did not compile the other 933 files.
- **Own calculation.** The reader solved the stored system with an own program: −1.138822876459974505563154431181111707424032180717387107409780409. The difference from the stored fraction is 7 · 10⁻⁸⁰; the rounding to the 55 decimals of the theorem is 1 · 10⁻⁵⁶. This uses the stored system, so it confirms the row and not the system.

## Compilation from source

These runs were made for the landing by the agents that prepared it, not by the reader.

- **All files.** All 1,034 new files were compiled from source by the agent that leads the landing, in the text of the commit, but not all in one run. Lake built 1,019 of them in several runs on
  successive heads; its artifact cache was private. The last run, on the final text, ended without an error (13,997 jobs). Lake had taken the other 15 files from an
  earlier build folder. They were compiled once more directly from source with the options of the project: all 15 finished without an error, with `.olean` files identical byte for byte.
  By checksum, the `.olean` files of all 1,034 are the same as in the shared build.
  There were no failures, no second tries because of an error, and no warning about `sorry`. Lean gave 21 warnings of one kind, seven in each of the files `SolFormD0`, `SolFormD1` and `SolMatchD4`: a named hypothesis (`hh8`) is not used by name in the proof. The elapsed times of the single files add up to 7.8 hours. This sum covers the 1,013 files
  for which the log has a time, on a busy machine with 5 to 6 files at a time. The runs overlapped in part of the files, so no clock time is given for the whole. The largest memory of one process was 16.1 GB,
  mapped files included. In these files `coefficientIVc_decimals` and `coefficient_IVc_near` use only `propext`, `Classical.choice` and `Quot.sound`.
- **A sample.** Another agent compiled 33 of the 1,034 new files from source, without a failure and without a warning: the four files at the end of the proof (`LongEquations`, `Equations`, `Assembly`,
  `Decimals`), 20 files drawn at random with the commit as seed, and 9 files from earlier runs with the same text and the same imports. The largest measured memory of one file is 11.4 GB. This agent took the
  other 1,001 files from a shared build and compiled none of them; Lake found that build up to date with the text by checksums.
- **Axioms.** In the files of this second agent the final theorem uses only `propext`, `Classical.choice` and `Quot.sound`. The same holds for all constants that the 1,944 modules of the groups IV(b) and IV(c) declare.
- **Sealed statements.** The parallel version of the check of the frozen statements passed on the commit with the Lean files, `62504fe3`, with 319 names. The original version
  (`scripts/check_frozen_anchors.py`), which makes the same checks one after the other, was started on the same commit. It was still running when the group was landed on `main`,
  and it prints its result only at the end. The result is added here when it is there.

## Files that define their own commands

Five of the new files define their own syntax. The reasons to accept this are the ones in the
[record of IV(b)](FOUR-IVB-DECIMALS-AUDIT.md): Lean's kernel checks every definition and theorem that such a command writes. The five new ones write definitions only.
[Stages.lean](../../QED/FourLoop/LoopB/Gen/Stages.lean) has one more `unsafe` function, `elabLabelSolution`, which evaluates data while a file is being read. The others are
[LabelHigherText.lean](../../QED/FourLoop/LoopB/LabelHigherText.lean), [LabelSeedText.lean](../../QED/FourLoop/LoopB/LabelSeedText.lean),
[LabelTextUsed.lean](../../QED/FourLoop/LoopB/LabelTextUsed.lean) and [SolvedRowsText.lean](../../QED/FourLoop/LoopB/SolvedRowsText.lean).

## Comparison with the literature

S. Laporta, [arXiv:1704.06996](https://arxiv.org/abs/1704.06996) (version 2), Table 2, set 21: −1.138822876459974505563154431181111707424, truncated there. All 39 printed decimals agree with the theorem. The reader read the table, and Figure 2, which shows set 21 as the light-by-light diagrams with one more photon on the line of the electron. The published value is a comparison only. It is not used in any proof.

## Open remarks

- The reader read the definitions and statements, and the proofs only in places; the proofs rest on Lean's kernel. The reader used no second proof checker.

Verdict of the reader: passed, without an objection.
