# Four loops, the decimals of group IV(d) (18 diagrams): audit and checks

Record of 2026-12-28. The statement and the data were audited by two independent AI agent readers who had no part in the proofs; they compiled a part of the files.
This is not a refereed review by people.

## What is proved

The theorems are in [Decimals.lean](../../QED/FourLoop/LoopD/NumD/Decimals.lean), namespace `QED.FourLoop.LoopD.NumD`; the proof is joined in
[Assembly.lean](../../QED/FourLoop/LoopD/NumD/Assembly.lean). `coefficient_IVd_near` has no hypothesis beyond "A is a coefficient of the group".

- **Number** (`coefficient_IVd_near`, and `coefficientIVd_decimals` for the coefficient `a1EightSetIVd`). Every coefficient A of (α/π)⁴ of group IV(d), the diagrams with a light-by-light loop
  inside the electron line and the external photon on that line, satisfies |A − (-0.9906072608645523150411824758677619502137030203763828220)| ≤ 10⁻⁵⁰. The group has no counterterm diagrams.
- **The coefficient is the one of the exact formula.** `coefficient_IVd_iff` ([InnerGroup.lean](../../QED/FourLoop/SetFour/InnerGroup.lean)) is unchanged and was audited [before](FOUR-IVD-AUDIT.md) (D-83).
- **The coefficient as a limit** (`coefficient_IVd_iff_limit`, [LinkGroup.lean](../../QED/FourLoop/LoopD/LinkGroup.lean)). This theorem is new: a number is the coefficient exactly when an explicit finite sum of
  dimensionally regularized integrals tends to it as the dimension goes to 4 through irrational values above 4. Only the limit of the whole sum is claimed; single terms may diverge.

**Not claimed.** The theorems say nothing about the other groups or about the existence of the complete four-loop coefficient. No statement of IV(d) is frozen.

## How the number is proved

The steps are the ones of IV(b) ([record](FOUR-IVB-DECIMALS-AUDIT.md)) and IV(c) ([record](FOUR-IVC-DECIMALS-AUDIT.md)), with other integrals and other data. The traces are computed in Lean. Stored certificates
reduce the sum of integrals, at the electron mass, to 298 basic integrals and one stored combination of eleven further integrals, up to an error that tends to zero. At dimension 4 these 299 functions solve a
system of linear differential equations in the mass of the closed loop. A stored row follows the solution from the electron mass to infinity. Lean's kernel bounds the defects of the stored row in exact
arithmetic. Nothing is assumed about the stored numbers.

What differs from IV(b) and IV(c):

- **Two integrals are known at infinity**, not one: 1/(16x) and 5ζ(5)/x, where x is the square of the mass of the closed loop. The second is the wheel with four spokes, one of them squared; its value is proved in
  [WheelValue.lean](../../QED/FourLoop/LoopB/WheelValue.lean) and the files of the folder `LoopD/Wheel`. The value of the row at infinity therefore contains ζ(5), for which 90 proved decimals are used.
- **Derivatives at infinity.** For 27 of the integrals the proof also uses a bound for the decay of the derivative, which is stronger than the bound for the integral itself
  ([Deriv.lean](../../QED/FourLoop/LoopD/NumD/Deriv.lean)).
- **Equations.** The equations come from 12,101 relations between the integrals and from relations for the derivatives, each with a certificate that is checked. The relations are solved by stored expressions, in 185 groups that Lean's kernel
  checks one after the other. That the relations determine the solution is reduced to one numerical matrix: at x = 9 and modulo 31 it has only the solution zero ([Unit.lean](../../QED/FourLoop/LoopD/NumD/Solution/Unit.lean)). The equations of all 299 functions are then
  compared with the stored matrix of the row by the kernel ([Solved.lean](../../QED/FourLoop/LoopD/NumD/Solved.lean)).

## What the readers checked

The readers checked the parts while they were being finished. The first reader compared the audited texts with the final commit: every audited part, and every file of the project below it, is unchanged, except for line breaks in two comments.
Later changes in the files that join the proof and in three tests of the row were read separately.

- **Statement.** One hypothesis, that A is a coefficient of the group. One reader counted the 18 diagrams by hand and with a program of their own: six ways to join the four photons to the loop, times three places for
  the external photon on the line. There are no counterterm diagrams.
- **Limit and traces.** The new limit theorem, `coefficient_IVd_iff_limit`, was audited by name: it is an equivalence without a hypothesis, and it uses only the three standard axioms. The reduced sum has 46,779 integrals in 18 groups, none twice. Of the changed inputs of the group test, run on three of the 18 groups, 17 false ones were refused and three true ones accepted.
- **Functions and bounds.** The 298 integrals of the list are different from each other, and each has one bound. The 27 further integrals of the certificate of the target need only convergence, which is proved.
- **Value 5ζ(5)/x.** The reader computed the wheel with another method (partial waves, floating point) and found 5ζ(5) = 5.18463877… at x = 1. The largest relative deviation of a single one of the first eight waves was 2·10⁻⁴.
- **Values at infinity.** The proof uses that no block of the stored row is left out and that every other function has a proved decay. On a small example false inputs were refused, among them exchanged values, a
  forgotten function and a decay that is too weak. On the real row the tests refused missing derivatives, a changed first coefficient, decays that are too strong, derivatives of other functions and a block
  without its multipliers. Leaving out the known function or giving it a wrong weight was not tested on the real row; the reader computed this weight and the value at infinity again in exact fractions.
- **Changed data on the final tables**, all tested by Lean's kernel.
  - Solution of the equations: 168 false inputs were refused and 16 true ones accepted. Eight changed parameters (bounds, places) were accepted for a single relation, whose size does not need them, and refused for the whole groups.
  - Stored matrix: 44 changed rows were refused, 43 by the comparison with the derived equations and one by the test that the row numbers increase. Seven wrong bounds, points or factors, and six entries moved to the function without a column, were refused too.
  - Target: 36 false inputs were refused, the true ones accepted.
  - Row: 92 false inputs were refused, the ones on the real row named above included. Four more changes were accepted; they are harmless, because they touch digits or a multiplier that the test does not use.
- **Axioms.** The first reader read the axioms of both theorems and of `coefficient_IVd_iff_limit` from the finished compiled files of the agent that leads the landing: `propext`, `Classical.choice` and `Quot.sound`. All 431,770 constants below the final theorem were
  walked through: there is no other axiom, and every test of the row and of the solution that the reader had listed is used.
- **Compilation.** The first reader compiled 112 of the 946 new files directly from source: 93 at earlier commits with the same text and 19 at the final text, among them `Assembly`, `Decimals`, `Names` and six of the nine tests that bound the defects of the row.
  There was no error and no warning, and the compiled files are identical byte for byte with those of the agent that leads the landing; the files that the 19 import came from that agent's build. The second reader compiled 12 of the 75 files of the target, the ten files of the
  derivatives and most data files of the row. `Start0` and `Start1` were also compiled by the first reader, after the merge, with the same result.

**Not checked.** The readers read the definitions and statements, and the proofs only in places; the proofs rest on Lean's kernel. No second proof checker was used. The first reader did not compile the other 834 new files.
There were no false inputs for the second blocks of the legs 2, 3 and 5; for the tests at the singular points x = 4 and x = 1 some were started and stopped without a result. The readers did not derive the reduction to the basic integrals independently; it rests on the certificates and the
kernel. The coefficients of the target were compared only with the list from which they were made. The number of relations and groups under "Equations", and the times and the memory below, were not checked by the readers.

## Compilation from source

These runs were made for the landing by the agents that prepared it, not by the readers.

- **All files.** All 946 new files were compiled from source by the agent that leads the landing, in the text of the commit, but not all in one run. For 938 of them a log shows a compilation without an error, with the same text of the
  file and of all files of the project below it as in the commit. They come from several runs on successive heads. 79 of the 938 were compiled directly with Lean, with `.olean` files identical byte for byte to those of the build.
  `LabelRelationsBox` was compiled directly in the same way. The last seven files (`Names`, `Checks`, `LabelTest`, `TargetTest`, `ValueTest`, `Assembly`, `Decimals`) were also compiled directly from their texts, in 5 to 22 s each, without a message.
  The elapsed times of the 938 files add up to 8.8 hours, on a busy machine with several files at a time; no clock time is given for the whole. The largest memory of one process was 18.5 GiB, mapped files included.
  The logs have no warning. Earlier texts of four files gave errors: `Row/End/Test.lean`, `Row/Names.lean` and `Assembly.lean` reached Lean's recursion limit, and `Row/Checks.lean` lacked imports. The first file was then divided into
  seven parts, in the others the proofs or the imports were changed. No limit was raised. Six runs did not reach their end: one was ended by its memory limit, three by these errors, and two were stopped by hand because of the slow tests
  (next point). Only files that they had finished are counted. A last build of the whole on the text of the commit ended without an error (13,920 jobs); it used stored results where the inputs were the same.
- **A variant of one test.** Three of the tests that bound the defects of the stored row, `Res00_0`, `Res05_0` and `Res05_1`, would have taken Lean's kernel an estimated one to ten hours each in their first form; they were stopped before they ended. They are proved in the final text with a variant of the
  same test ([RowLegTag.lean](../../QED/FourLoop/Passage/RowLegTag.lean)). The variant computes the same numbers as the old test, but each entry of the system and each stored polynomial carries a small number of its own that is subtracted at each use, and the
  running sums are passed on as plain numerals, so that the kernel does not compare thousands of numbers with equal lowest 64 bits. With the variant the three files compile in 181 s (`Res00_0`), 205 s (`Res05_0`) and 112 s (`Res05_1`). The theorems `finCheckT_eq` and `farCheckT_eq` say that both tests are equal. The statements of `res0_0`, `res5_0` and `res5_1` and the stored data are the same as before, by comparison of the texts;
  each of the three files has one more helper theorem, for the variant.
- **A sample.** Another agent compiled 23 of the 946 files from source: `Assembly.lean` and `Decimals.lean`, `LabelRelationsBox`, and 20 files drawn at random with the commit as seed. Two files, `Start0` and `Start1` in the folder `Row`, were left out of the draw because they
  take long (2,837 s and 992 s). For them the record rests on the compilation by the first agent and on that of the first reader. Result of the sample: no failure, no warning, and all 23 files have `.olean` files identical byte for byte to those of the build.
  The other files were taken from the build of the first agent.
- **Axioms.** In the files of this second agent the 243,858 constants of the 946 new modules, and all constants below them, use only `propext`, `Classical.choice` and `Quot.sound`. The definitions that the statements of the two final theorems use were all on `main` before; none comes from a new file.
- **Sealed statements.** The parallel version of the check of the frozen statements passed on the commit with the Lean files, `20c7b295`, with 326 names. The commit with this record differs from it only in documents, which the check does not
  read, so it was not run again. The original version (`scripts/check_frozen_anchors.py`), which makes the same checks one after the other in one process, was started on the same commit. The landing did not wait for it. It has passed since then, on 2026-12-28, after 2 h 58 min.

## Files that define their own commands

Eight of the new files define their own syntax or commands. Six have commands that write definitions or theorems: `Algebra/SparseUnit/Elab.lean`, and in `FourLoop/LoopB` the files `LabelProved.lean`, `SolvedGroupText.lean`, `SolvedPointText.lean`,
`SolvedSystemText.lean` and `SolvedTreeText.lean`. Two have only a local abbreviation for their own proofs, `LoopD/LinePairs.lean` and `LoopD/LineRun.lean`. The reasons to accept this are the ones in the [record of IV(b)](FOUR-IVB-DECIMALS-AUDIT.md): Lean's kernel checks every definition and
theorem that such a command writes. No `unsafe` function is new with this commit.

## Comparison with the literature

S. Laporta, [arXiv:1704.06996](https://arxiv.org/abs/1704.06996) (version 2), Table 2, sets 24 and 25: their sum is −0.990607260864552315041182475867761950213. All 39 decimals agree with the theorem; the difference, 7.0·10⁻⁴⁰, is smaller than one unit of the last printed decimal.
That the sets 24 and 25 together are group IV(d) is the reading of Figure 2 of that paper by one of the readers; the paper does not say it in a sentence. The published value is a comparison only. It is not used in any proof.

Verdict of the readers: passed, with the limits named under "Not checked".

## Tests of the row in another form (D-95)

- **What was replaced.** 13 files of the folder `NumD/Row`. The tests of the residual, of the start and of the ends of the row are computed in a form in which different numbers have different lowest 64 bits, and with pairs of natural numbers instead of integers. The new programs are proved to be equal to the old ones for all arguments ([RowLegTag.lean](../../QED/FourLoop/Passage/RowLegTag.lean), [RowTableTag.lean](../../QED/FourLoop/Passage/RowTableTag.lean), [RowLegLowTag.lean](../../QED/FourLoop/Passage/RowLegLowTag.lean), [RowLegKnownTag.lean](../../QED/FourLoop/Passage/RowLegKnownTag.lean)). The stored row is not changed.
- **Files that are compiled again.** The commands for the tables of long certificates are changed ([D-95](DECISIONS.md)); 343 files of this group whose text did not change run them. Their compiled files are identical, byte for byte, to those of the version before.
- **The theorems are the same.** `coefficientIVd_decimals` and `coefficient_IVd_near` have the same text, word for word. The type of each theorem and all constants that the two statements use, directly or through types and definitions (5,603 with the two theorems), were compared between the compiled files of the old and the new version: the same names and types, and the same values of the definitions, by the checksums of Lean. None of them, except the two theorems themselves, is defined in a new, changed or deleted file.
- **What the reader checked.** One AI agent reader, who wrote none of the changed files, audited the Lean commit `130b55e8`. Verdict: passed, no error found, with the limits below.
  - **Statements.** The reader compared the statements of all six final theorems, and every definition below them, on the complete compile with the state before: all are equal.
  - **New row tests.** The four files of the library were read completely. The reader proved separately, for all arguments, that each of the five new tests is equal to the old one, so the new tests refuse exactly what the old ones refuse.
  - **False inputs.** The reader's run of changed inputs for IV(d) gave no result. The agent that wrote the tests tried two on the start of the row, a changed coefficient and changed starting values; both were refused.
  - **Commands for the tables.** All 589 files of the three groups that run the changed commands and whose text did not change have the same compiled files as before, byte for byte.
  - **Not checked by the reader.** The large files with data were compiled by the reader only in samples.
- **Compilation from source.** The agent that leads the landing compiled all 1,047 files that are new or changed, or lie above such a file, from source on the commit with the Lean files, `130b55e8`: 978 in one compile of all groups, and the other 69 one by one with Lean itself, because that compile had taken finished files of earlier builds for them. The 69 results are identical, byte for byte, to the files used. There was no error. Processor time (user and system): IV(b) 5,590 s without the 60 files of the target, IV(c) 7,960 s, IV(d) 13,152 s, common and last files 554 s, the 69 files 3,149 s; together 8.4 hours. The largest process had 19.0 GB. The machine was shared, with a load of about 100, and one group was stopped and continued with more threads, so these times are not compared with earlier ones. The two agents that made the changes did not build this group completely on the new state; the complete compilation is the one named here.
- **Time before and after.** Measured in pairs: each file old and directly after it new, one pass, the old one first, user time only, load between 66 and 142: 6 files of IV(b) 248 s before and 120 s now, 10 files of IV(c) 322 s before and 125 s now, 11 files of IV(d) 1,634 s before and 999 s now. The old files were compiled on the old library; only the old file `Checks` of IV(b) (60 s of the 248 s) imported three of the other row files in their new form, whose theorems have the same statements. `Start0` and `Start1` of IV(d) have no pair, so no factor is given. Separate runs on a loaded machine, time on the clock: `Start0` 2,837 s in the build before the merge of IV(d) and 67 s now; `Start1` 640 s in an earlier run and 48 s now.
- **Axioms.** The six final theorems of the three groups use only `propext`, `Classical.choice` and `Quot.sound`, before and after the change (checked by the reader on the complete compile).
- **Sealed statements.** The parallel version of the check of the frozen statements passed on the commit with the Lean files, `130b55e8`, with 326 names. The commit with this record changes only `README.md` and documents, which the check does not read, so it was not run again. The original version (`scripts/check_frozen_anchors.py`), which makes the same checks one after the other in one process, was started on the same commit. The push of this landing does not wait for its result, which will be entered here later.
