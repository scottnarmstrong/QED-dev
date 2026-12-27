# Four loops, the decimals of group III (150 diagrams): audit and checks

Record of 2026-12-27. The statement, the data and the build were audited by one independent AI agent reader who had no part in the proofs.
This is not a refereed review by people.

## What is proved

The theorems are in [Decimals.lean](../../QED/FourLoop/SetThree/Decimals.lean), namespace `QED.FourLoop.SetThree`. They have no hypothesis
beyond "A is a coefficient of the group".

- **Number** (`coefficientIII_decimals`, `coefficient_III_near`). Every coefficient A of (α/π)⁴ of group III, the three-loop vertex graphs without electron loop
  with one electron loop inserted in a photon, together with their counterterms, satisfies

  |A − 1.4176872207118167212896498494741339359777867083841036| ≤ 10⁻⁵⁰.

- **The coefficient is the one of the exact formula.** `coefficientIII` is defined in [GroupValue.lean](../../QED/FourLoop/SetThree/GroupValue.lean), and
  `coefficient_III_iff` in [GroupTheorem.lean](../../QED/FourLoop/SetThree/GroupTheorem.lean) says that it is the only coefficient of the group. Both files are the ones
  audited [before](FOUR-GROUPS-AUDIT.md), unchanged.

**Not claimed.** The theorems say nothing about the other groups or about the existence of the complete four-loop coefficient.

## How the number is proved

The electron loop turns the coefficient into one integral over a photon mass. Under the integral stands the three-loop coefficient with one massive photon.
By symmetry the 150 diagrams reduce to 19 pairs of graphs with multiplicities 1 and 2, sum 30. Each pair and the counterterms are reduced, near dimension 4, to 91
master integrals. The masters satisfy a system of linear differential equations for 50 functions. Conditions at the masses 0 and 1, at mass 4 and at infinity fix the
solution. The solution and the integral are then enclosed with approximate polynomial solutions, whose defects Lean's kernel bounds in exact integer arithmetic.
The reductions are stored as certificates: identities between polynomials that the kernel multiplies out. Nothing is assumed about the stored numbers.

## What the reader checked

- **Statement.** No hypothesis is left. The multiplicities belong to all 150 diagrams. Before the last steps were
  proved, the theorem had them as hypotheses. The reader read each one for hidden, empty or false conditions.
- **One gap found and closed.** At the first reading two equalities between labels of integrals were missing in the list from which the final finite steps are
  proved. Without them these steps could not be completed. No false statement had been proved. The two equalities were added, with proofs. The reader's test then closed for the
  vertex and for all 91 derivatives of the masters, at three masses, modulo one prime. That test is not a proof; the proof is in Lean.
- **Changed files outside the group.** Twelve existing files were changed. One auxiliary condition, that the external square is not negative, was removed from an internal
  definition (`GaussForm.Lines`), and the theorems no longer ask for it. Internal theorems whose conclusion contains this definition therefore no longer repeat the
  condition; it was always one of their assumptions. The definitions of the values of the integrals and the text of all published theorems are unchanged. 306
  modules depend on these files, among them the proof of group I(d).
  These 306 modules were compiled again from source in a separate run by another agent, not by the reader; none failed.
- **Build from source.** The final theorem depends on 9,677 modules of the project. The reader compiled 1,383 of them with Lean itself into their own folder, without the build system and
  without a shared cache: all new and changed files in this set (1,193) and the 190 unchanged ones that lie between them. None failed. This took 7.7 hours of processor time;
  the largest module needed 11.3 GB of memory. The other 8,294 modules are unchanged and were taken from an existing build.
- **Axioms.** `coefficientIII_decimals` and `coefficient_III_near`, in the reader's own build, use only `propext`, `Classical.choice` and `Quot.sound`. The reader also followed the dependencies of every
  declaration in the 1,383 modules: no other axiom, no placeholder. Their text contains no `sorry`, no `axiom`, no `native_decide` and no raised limit.
- **Closed system.** The reader compared the stored system with the source of the data, entry by entry, and determined the order of the columns independently: equal.
- **Error terms.** The reader took the approximate solutions, joins and end conditions from the Lean files and tested them with their own program. The residuals and growth
  factors lie below the stored bounds at 13 points of every segment (samples, no proof). The step errors, the joins and the conditions hold in exact arithmetic.
- **Own solution of the linear system.** From the matrix in the Lean files the reader obtained, with their own inversion,
  1.41768722071181672128964984947413393597778670838410361557742811702, with an error bound of 1.12·10⁻⁵². Ten other choices of the equations agree to 2·10⁻⁶⁴. This uses the
  stored approximate solutions; it is not an independent calculation of the coefficient. The error budget would also allow 51 decimals.

## Changed data

The reader changed one place in a data file, a check or a statement, compiled the changed file and files that depend on it, and looked whether Lean rejects it. The changes cover
some of the 19 pairs, the counterterms, the pole orders, the reductions, the closed system, the approximate solutions, the joins, the conditions at the ends, the linear system and the final number. They are samples:
not every file was changed.

- **Result.** 121 changes, 117 rejected, 4 accepted. Nine controls without a change were accepted, as they should be.
- **Accepted: the row of the counterterms.** The change did not hit a stored digit but the number that says how many powers of d − 4 follow. It added terms of order (d − 4)¹ and higher. The statement holds only up to
  that order, so the changed statement is still true. Changes of two coefficients of lower order in the same row were rejected.
- **Accepted: three stored multipliers of the reductions.** The changed digits lie in the lowest 64 bits of a stored word, which the definition discards when it reads the word. The value is therefore the same. Changes of
  the used part of these words were rejected.
- **More files needed.** Three of the rejected changes passed in the first files that were compiled, because these files do not use the changed place in full. They were rejected in other files that the
  final theorem also needs.
- **Not counted.** In four further tests Lean stopped at a time or recursion limit, which does not show that the change is false. One test was badly set up and did not run.
- **A void first run.** The first run of a part of these tests was void: a wrong folder in the reader's script made every file fail, also the unchanged one. The control showed this, and the tests were repeated.

## Comparison with the literature

| | Value |
| --- | --- |
| Proved here | 1.4176872207118167212896498494741339359777867083841036 ± 10⁻⁵⁰ |
| Laporta (2017), [arXiv:1704.06996](https://arxiv.org/abs/1704.06996), Table 2, as quoted in the [earlier audit](FOUR-GROUPS-AUDIT.md) | 1.417687220711816721289649849474133935977 |

The published value is a comparison only. It is not used in any proof. The reader found it in no Lean file and in no script that writes the data.

## Open remarks

None that blocks the result.

- 36 of the 1,383 modules contain nothing that the final theorem uses. They do no harm.
- The reader did not use a second proof checker.
- The reader read the final statements and the general theorems of the last steps completely, and only samples of the generated files. For the rest the check is the compilation.
