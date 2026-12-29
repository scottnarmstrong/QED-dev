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
  for which the log has a time, on a busy machine with 5 to 6 files at a time. The runs overlapped in part of the files, so no clock time is given for the whole. The largest memory of one process was 16.5 GB,
  mapped files included. In these files `coefficientIVc_decimals` and `coefficient_IVc_near` use only `propext`, `Classical.choice` and `Quot.sound`.
- **A sample.** Another agent compiled 33 of the 1,034 new files from source, without a failure and without a warning: the four files at the end of the proof (`LongEquations`, `Equations`, `Assembly`,
  `Decimals`), 20 files drawn at random with the commit as seed, and 9 files from earlier runs with the same text and the same imports. The largest measured memory of one file is 11.6 GB. This agent took the
  other 1,001 files from a shared build and compiled none of them; Lake found that build up to date with the text by checksums.
- **Axioms.** In the files of this second agent the final theorem uses only `propext`, `Classical.choice` and `Quot.sound`. The same holds for all constants that the 1,944 modules of the groups IV(b) and IV(c) declare.
- **Sealed statements.** The parallel version of the check of the frozen statements passed on the commit with the Lean files, `62504fe3`, with 319 names. The original version
  (`scripts/check_frozen_anchors.py`), which makes the same checks one after the other, was started on the same commit. It passed there as well, in 1 hour and 47 minutes with one process;
  it ended after the group had been landed on `main`.

## Files that define their own commands

Five of the new files define their own syntax. The reasons to accept this are the ones in the
[record of IV(b)](FOUR-IVB-DECIMALS-AUDIT.md): Lean's kernel checks every definition and theorem that such a command writes. The five new ones write definitions only.
[Stages.lean](../../QED/FourLoop/LoopB/Gen/Stages.lean) has one more `unsafe` function, `elabLabelSolution`, which evaluates data while a file is being read. The others are
[LabelHigherText.lean](../../QED/FourLoop/LoopB/LabelHigherText.lean), [LabelSeedText.lean](../../QED/FourLoop/LoopB/LabelSeedText.lean),
[LabelTextUsed.lean](../../QED/FourLoop/LoopB/LabelTextUsed.lean) and `SolvedRowsText.lean` (in the folder `QED/FourLoop/LoopB`; removed with D-95, no file used it any more).

## Comparison with the literature

S. Laporta, [arXiv:1704.06996](https://arxiv.org/abs/1704.06996) (version 2), Table 2, set 21: −1.138822876459974505563154431181111707424, truncated there. All 39 printed decimals agree with the theorem. The reader read the table, and Figure 2, which shows set 21 as the light-by-light diagrams with one more photon on the line of the electron. The published value is a comparison only. It is not used in any proof.

## The new version of the proof (2026-12-28, D-92)

The sections above describe the first version, the files of the first merge (D-89, Lean commit `62504fe3`). On 2026-12-28 a part of these files was replaced. What the reader above
checked on the replaced files does not carry over to the new ones; the checks of the new files are listed here.

- **The theorems are the same.** `coefficientIVc_decimals` and `coefficient_IVc_near` have the same text, word for word. The type of each theorem and all 6,147 constants that the two statements use, directly or through types and definitions, were compared between the compiled files of the old and the new version: the same names and types, and the same values of the definitions, by the checksums of Lean. None of them is defined in a new, changed or deleted file.
- **What was replaced.** Only files of the row: 12 changed and 2 deleted (`Leg00A.lean`, `Leg05A.lean`). Its folder goes from 25.04 MB to 0.81 MB of text. The library file `RowLegText.lean` is new.
- **How the new proof differs.** The polynomials of the stored row are no longer written out in the files. A command (`leg_polys`, [RowLegText.lean](../../QED/FourLoop/Passage/RowLegText.lean)) computes them from the stored system and the first coefficients, by the recurrence of the differential equation, and writes their definitions. No theorem depends on this computation: Lean's kernel tests the finished numbers as before.
- **What the reader checked.** One independent AI agent reader, who had no part in the proofs, audited the new version. Verdict: passed. The matrix of the row is unchanged, and it is still proved to be the one of the derived system (`Long.rows_of_long`). The 80 theorems of the folder of the row have the same text as before; only data changed. The reader listed the constants of both builds: 28,572 theorems of these folders and of the library below them occur in the old and in the new build, each with the same statement, and no old theorem is missing (helper lemmas that Lean makes itself are not counted). The statements of the four final theorems of IV(b) and IV(c) use no constant of the folders `NumB` and `NumC`. The reader compiled 43 files for this row from source. The tests with false inputs were made on the row of IV(b), which has the same form and the same command; they were not repeated on this row.
- **Compilation from source.** The same runs as for IV(b), see the [record of IV(b)](FOUR-IVB-DECIMALS-AUDIT.md): the 12 changed files of the row and all files that import them were compiled from source, without an error. The only warnings are 21 about an unused name in three files of the solution of IV(c), which `main` had already and which are not changed.
- **Time before and after.** About the same time as before, with much less text (each file compiled from source, the old and the new state directly after each other, two passes with swapped order, mean processor time of the two): the files of IV(c), 39 before and 37 now, took 620 s before and 592 s now, among them the files of the legs 126 s and 113 s and the files of the joints 27 s and 27 s; the text has 25.04 MB before and 0.81 MB now, the largest process 5.2 GB in both. The two passes differ by up to 8 % in the sums, so only the change of the legs is clear: slower for IV(b), shorter for IV(c). The new shared file RowLegText.lean is not included.
- **Axioms.** The final theorems use only `propext`, `Classical.choice` and `Quot.sound`. The same holds for all 4,755 constants that the 134 new, changed and newly compiled files of both groups declare.
- **Sealed statements.** The parallel version of the check of the frozen statements passed on the commit with the Lean files, `a9a1d998`, with 322 names, and on `69de47a0`, an earlier form of the commit with this record. The Lean commit on `main` is `6ab5413b`; it has the same files as `a9a1d998`, only its message differs. The commit with this record differs from `69de47a0` only in sentences about time, and in this paragraph, in three documents; the check does not read these documents, so it was not run a third time. The original version (`scripts/check_frozen_anchors.py`), which makes the same checks one after the other in one process, was started on `a9a1d998`. The landing did not wait for it. It has passed since then, on 2026-12-28, after 1 h 28 min.

## The solution in groups (D-95)

After D-92 three more parts of the proof were replaced. What the readers above checked on the replaced files does not carry over to the new ones; the checks of the new files are listed here.

- **The theorems are the same.** `coefficientIVc_decimals` and `coefficient_IVc_near` have the same text, word for word. The type of each theorem and all constants that the two statements use, directly or through types and definitions (6,147 with the two theorems), were compared between the compiled files of the old and the new version: the same names and types, and the same values of the definitions, by the checksums of Lean. None of them, except the two theorems themselves, is defined in a new, changed or deleted file.
- **Solution of the equations.** 49 new files in the folder `NumC/Solved` with 1.53 MB take the place of 360 files in `NumC/Solution` with 15.49 MB. The method is the one of [group IV(b)](FOUR-IVB-DECIMALS-AUDIT.md) (D-94): 3503 of the functions are written as combinations of the remaining ones, with rational functions of x as coefficients. Lean's kernel tests that these expressions satisfy all 3503 relations, in groups with one common denominator each, and that one matrix with 3503 rows is invertible modulo 31, so that the relations have no other solution. New against IV(b): the relations come from several tables of certificates with different numbers for the functions, and 80 of them are combinations of certificates, which remove a derivative ([SolvedCombinedText.lean](../../QED/FourLoop/LoopB/SolvedCombinedText.lean)).
- **Tables of long certificates.** The commands in [LabelText.lean](../../QED/FourLoop/LoopB/LabelText.lean), [LabelShortText.lean](../../QED/FourLoop/LoopB/LabelShortText.lean) and [LabelSeedText.lean](../../QED/FourLoop/LoopB/LabelSeedText.lean) compute the tables from packed numbers. The text of the certificates is the same. In a build of the first part of this merge, the compiled files of 210 files of IV(b) and IV(c) that lie above these commands were identical, byte for byte, to those of the earlier build.
- **Tests of the row.** Ten files. The new programs are proved to be equal to the old ones for all arguments ([RowLegTag.lean](../../QED/FourLoop/Passage/RowLegTag.lean), [RowTableTag.lean](../../QED/FourLoop/Passage/RowTableTag.lean), [RowLegLowTag.lean](../../QED/FourLoop/Passage/RowLegLowTag.lean), [RowLegKnownTag.lean](../../QED/FourLoop/Passage/RowLegKnownTag.lean)). The theorems `res…`, `start…`, `headEnd` and `headSing02…` keep their statements.
- **What the reader checked.** One AI agent reader, who wrote none of the changed files, audited the Lean commit `130b55e8`. Verdict: passed, no error found, with the limits below.
  - **Solution.** The reader read the general parts and followed how the tables are joined: the kernel checks that the ranges cover all functions without a gap. No changed inputs were tried on the new solution of IV(c); its tests have soundness theorems in Lean, and changed inputs were tried on the same method for IV(b) (D-94).
  - **Statements.** The reader compared the statements of all six final theorems, and every definition below them, on the complete compile with the state before: all are equal.
  - **New row tests.** The four files of the library were read completely. The reader proved separately, for all arguments, that each of the five new tests is equal to the old one, so the new tests refuse exactly what the old ones refuse.
  - **False inputs.** 33 changed inputs of the row tests with the real data: 26 refused, 7 accepted. The accepted ones were not examined one by one; the tests are equal to the old ones and have soundness theorems, so no false theorem follows from them.
  - **Commands for the tables.** All 589 files of the three groups that run the changed commands and whose text did not change have the same compiled files as before, byte for byte.
  - **Not checked by the reader.** The large files with data were compiled by the reader only in samples.
- **Compilation from source.** The agent that leads the landing compiled all 1,047 files that are new or changed, or lie above such a file, from source on the commit with the Lean files, `130b55e8`: 978 in one compile of all groups, and the other 69 one by one with Lean itself, because that compile had taken finished files of earlier builds for them. The 69 results are identical, byte for byte, to the files used. There was no error. Processor time (user and system): IV(b) 5,590 s without the 60 files of the target, IV(c) 7,960 s, IV(d) 13,152 s, common and last files 554 s, the 69 files 3,149 s; together 8.4 hours. The largest process had 19.0 GB. The machine was shared, with a load of about 100, and one group was stopped and continued with more threads, so these times are not compared with earlier ones.
- **Time before and after.** The solution: all files with a test or with data of the solution, 360 before and 49 now, compiled one at a time, old and new files interleaved, one pass: 4,430 s of processor time (user and system) before and 1,011 s now; the largest process has 16.5 GB before and 10.9 GB now. The load was not recorded. The other parts are in [D-95](DECISIONS.md).
- **Axioms.** The six final theorems of the three groups use only `propext`, `Classical.choice` and `Quot.sound`, before and after the change (checked by the reader on the complete compile).
- **Sealed statements.** The parallel version of the check of the frozen statements passed on the commit with the Lean files, `130b55e8`, with 326 names. The commit with this record changes only `README.md` and documents, which the check does not read, so it was not run again. The original version (`scripts/check_frozen_anchors.py`), which makes the same checks one after the other in one process, was started on the same commit. The push of this landing does not wait for its result, which will be entered here later.

## Open remarks

- The reader read the definitions and statements, and the proofs only in places; the proofs rest on Lean's kernel. The reader used no second proof checker.

Verdict of the reader: passed, without an objection.
