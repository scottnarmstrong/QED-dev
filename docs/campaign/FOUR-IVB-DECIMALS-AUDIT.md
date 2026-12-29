# Four loops, the decimals of group IV(b) (60 diagrams): audit and checks

Record of 2026-12-28. The statement, the data and the build were audited by one independent AI agent reader who had no part in the proofs.
This is not a refereed review by people.

## What is proved

The theorems are in [Decimals.lean](../../QED/FourLoop/LoopB/NumB/Decimals.lean), namespace `QED.FourLoop.LoopB.NumB`; the proof is joined in
[Assembly.lean](../../QED/FourLoop/LoopB/NumB/Assembly.lean) (`near_decimal`). `coefficient_IVb_near` has no hypothesis beyond "A is a coefficient of the group".

- **Number** (`coefficient_IVb_near`, and `coefficientIVb_decimals` for the coefficient `a1EightSetIVb`). Every coefficient A of (α/π)⁴ of group IV(b), the light-by-light diagrams with one more photon inside the closed loop, together with their
  counterterms, satisfies |A − 0.8222844858110343467198940487995984226061548580473461053| ≤ 10⁻⁵⁰.
- **The coefficient is the one of the exact formula.** `coefficient_IVb_iff` ([LoopGroupB.lean](../../QED/FourLoop/SetFour/LoopGroupB.lean)) and `coefficient_IVb_iff_limit`
  ([LinkGroup.lean](../../QED/FourLoop/LoopB/LinkGroup.lean)) are unchanged; the first was audited [before](FOUR-IVBC-AUDIT.md), the second at its merge (D-85).

**Not claimed.** The theorem says nothing about the other groups or about the existence of the complete four-loop coefficient.

## How the number is proved

The coefficient is the limit of a finite sum of dimensionally regularized integrals as the dimension goes to 4 (D-85). The traces of the closed loop are computed by a program in
Lean, whose result is proved to be the sum of the integrals. Stored certificates reduce this sum, and the derivatives of a list of basic integrals with respect to the mass of the closed
loop, to the basic integrals. At dimension 4 this gives a system of linear differential equations. A stored row follows the solution from the electron mass to infinity, where one basic
integral is known exactly and the others decay. Lean's kernel bounds the defects of the stored row in exact integer arithmetic. Nothing is assumed about the stored numbers.

## What the reader checked

- **Statement.** `coefficient_IVb_near` has one hypothesis, `IsOrderNineLimit (fun C g => IsSetIVb C g) A`. The reader read its definitions: the order of the limits (from the
  inside: first the momentum transfer to zero, then the photon mass to zero together with the cutoff to infinity, last the two heavy masses to infinity), the counterterms through order e⁴, the factor 256 π⁸/e⁸, and the class of the 60 diagrams, which it counted by hand (10 places for the
  inner photon times 3! orders of the three photons; 48 more with counterterms). The definitions are the ones of `main`, unchanged. The statement is not empty: the coefficient exists and is the
  only one, and `coefficientIVb_decimals` gives the bound for it.
- **Terms of the tests of the certificates.** All 3256 certificates of the system use the test with two orders (`SysCert.Ok`): the sum at each integral is zero exactly, or it is zero at
  dimension 4 and the integral is proved to converge. The convergence of all 3859 functions is proved (`label_conv`). The certificate of the target uses the test modulo (d − 4)¹⁴; its leading
  coefficient has the order 9 and the poles have at most the order 4, and 9 + 4 < 14. The bound and the zero tests stand in the definition of the test, not in the data. The reader's own false
  certificate, with a divergent integral whose sum is only divisible by d − 4, is refused by the test of convergence. Two planned controls, with another bound and another zero test, were
  not repeated on the final tables; the definition of the test fixes both.
- **Build from source.** The reader compiled the new files itself, in the text before the last small changes: the 452 generated and last files in an own folder against each other, and the
  458 library files with stored builds of the files they import. All 910 files ended without an error: 301 library files for this record, 157 in earlier stages with the identical text.
  Times with two threads for each file: 13,947 s summed over the 452 files, 11,288 s over the 301. The largest memory that the reader saw is 10.7 GB for one file. The landed text differs in 51 files: line breaks,
  linter options, names of unused variables, and the full name of two library lemmas in two proofs. The reader read the whole difference and compared all 101,773 constants of the two builds by
  checksums: every statement is the same. On the build of the landed text the reader's check of the axioms gives the same three axioms.
- **Axioms.** An own program of the reader goes through all types and proofs and does not use the stored lists of axioms. For the final theorem and four others (296,517 constants) and for all
  36,623 theorems of the new files (302,001 constants) it finds only `propext`, `Classical.choice` and `Quot.sound`, on the stored build and on the files that the reader compiled.
- **Data against their source.** By own programs of the reader:
  - the matrix of the stored system, read from the texts and proved in Lean to be the one in the row (155 functions, 2939 entries);
  - the certificate of the target as a whole (675,577 rows): with own relations and changes of momenta everything cancels modulo a prime of 61 bits and (d − 4)¹⁴, up to integrals that vanish
    by the reader's own criterion;
  - the 3101 relations of the solution of the system in exact arithmetic; the 155 resulting equations are the stored ones, including the sign;
  - all 155 stored equations against direct numerical integration at two points: no deviation above 3 standard errors.

  That each relation is the one of its certificate was not recomputed by the reader; Lean's kernel tests it.
- **Changed data.** On the final tables single digits and entries were changed in relations, triangular factors, rows and stored rows, and one certificate was matched with a wrong relation: all
  refused, and the unchanged data accepted. Before that, changes of the target, its certificate, the tables of convergence and the changes of momenta were refused. Four kinds of changes were
  accepted, for a known reason: the tag of a row, which does not enter the polynomial; a row changed in a piece of the test that does not contain it; another cut into pieces with correct sums; and
  the modulus 1 in the test of the factors, which the test of the blocks refuses.
- **Own calculation.** The reader solved the stored system with an own program: 0.82228448581103434671989404879959842260615485804734610525…. The difference from the stored fraction is
  1.0 · 10⁻⁷⁷. The number in the theorem is this fraction rounded to 55 decimals; the rounding is 5.0 · 10⁻⁵⁶. This uses the stored system, so it confirms the row and not the system.

## Compilation from source

These runs were made for the landing by the agents that prepared it, not by the reader.

- **The landed text.** All 910 new files were compiled from source with Lean itself into an empty folder, without the artifact cache: no failure and no warning. Processor time, summed over the
  files: 16,973 s user and 3,302 s system, 5.6 hours. The machine was heavily loaded; the clock showed 77 minutes, with 4 and later 8 files at a time, two threads each. The largest measured memory
  of one file is 10.6 GB. The run was stopped once and continued; the time of the files that were interrupted is not counted. Two files did not finish under the memory limit of the run and
  passed in a second try with a higher limit; only the second try is counted. The files that `main` had already came from a stored build; their texts were compared.
- **A second time.** This run is separate from the one of the reader, who did not check it. Every new file was compiled once more from source by another agent, in the text before the last small changes (51 files): the 452 files with the certificates, the solution and
  the final theorem in one run (27 minutes with 5 threads), the others one by one against stored builds of the other files.
- **Axioms.** In the compiled landed text both final theorems use only `propext`, `Classical.choice` and `Quot.sound`. In the second compilation the final theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
- **Sealed statements.** The check of the frozen statements (`scripts/check_frozen_anchors.py`) passed on the commit with the Lean files, `254e7953`. It was not repeated on the commit with this
  record, which changes only `README.md` and files in `docs/`.

## Files that define their own commands

17 of the needed files define their own syntax. The checker `static_checks.py` of the working method refuses them by its word list (`syntax`, `unsafe`, `term_elab`, braces in strings).
This was accepted on purpose, for these reasons: Lean's kernel checks every definition and every theorem that such a command writes; a text search in `QED/` found no way around the kernel
(no unchecked `addDecl`, `skipKernelTC`, `implemented_by`, `extern`, `unsafeCast`, `reduceBool`, no debug options); and `main` already had own syntax, macros and elaborators.
The kernel does not check that a statement written by a command is the wanted one; the theorems that use it do that, since they only accept the statement they need.

- Short notation for terms: [Blocks.lean](../../QED/Algebra/RowCert/Blocks.lean), [Proj.lean](../../QED/Algebra/RowCert/Proj.lean), [TraceKernel.lean](../../QED/FourLoop/SetFour/TraceKernel.lean), [TraceSum.lean](../../QED/FourLoop/SetFour/TraceSum.lean).
- Terms and definitions from a text or a table: [MapText.lean](../../QED/DimReg/GaussCert/MapText.lean), [MoveText.lean](../../QED/DimReg/GaussCert/MoveText.lean), [Tables.lean](../../QED/FourLoop/LoopB/Gen/Tables.lean) (first version, and again since D-95; between D-92 and D-95 [Boxes.lean](../../QED/FourLoop/LoopB/Gen/Boxes.lean)), [LabelShortText.lean](../../QED/FourLoop/LoopB/LabelShortText.lean), [LabelText.lean](../../QED/FourLoop/LoopB/LabelText.lean), [RenumberText.lean](../../QED/FourLoop/LoopB/RenumberText.lean), [SolvedText.lean](../../QED/FourLoop/LoopB/SolvedText.lean).
- Commands that also write theorems, with their proofs: [ConvJoin.lean](../../QED/FourLoop/LoopB/ConvJoin.lean), [ConvStored.lean](../../QED/FourLoop/LoopB/ConvStored.lean), [ConvText.lean](../../QED/FourLoop/LoopB/ConvText.lean), [LabelCutText.lean](../../QED/FourLoop/LoopB/LabelCutText.lean), [LabelRelations.lean](../../QED/FourLoop/LoopB/LabelRelations.lean), [RowTable.lean](../../QED/FourLoop/LoopB/RowTable.lean).

New in `main` is the word `unsafe`, for five functions: `evalAs`, `elabChgs` and `elabRows` in [MapText.lean](../../QED/DimReg/GaussCert/MapText.lean), `elabMoves` in
[MoveText.lean](../../QED/DimReg/GaussCert/MoveText.lean) and, for the first version, `elabLabelTables` in [Tables.lean](../../QED/FourLoop/LoopB/Gen/Tables.lean). They evaluate data while a file is being
read; the last one also writes the definitions of the tables. Lean does not allow a theorem to use an `unsafe` function.

The version of the proof of D-92 (see below; its target was taken back with D-95) used [Boxes.lean](../../QED/FourLoop/LoopB/Gen/Boxes.lean) in place of the command `label_tables` of `Tables.lean`; since D-95 that command is used again, and `Boxes.lean` is used only for group IV(d). The new commands `label_box_solution`, `label_box_lists` and `label_box_rows` write the definitions of the tables. `Boxes.lean` has four more
`unsafe` functions: `evalBoxArgs`, `elabLabelBoxCheck`, `elabLabelBoxSolution` and `elabLabelBoxLists`. The command `leg_polys` in [RowLegText.lean](../../QED/FourLoop/Passage/RowLegText.lean) writes the definitions of the polynomials of a row.

## Comparison with the literature

| | Value |
| --- | --- |
| Proved here | 0.8222844858110343467198940487995984226061548580473461053 (error at most 10⁻⁵⁰) |
| Laporta (2017), [arXiv:1704.06996](https://arxiv.org/abs/1704.06996), Table 2, set 23, read in the paper by the reader | 0.822284485811034346719894048799598422606 |

The published value is a comparison only. It is not used in any proof. All its 39 decimals agree with the number proved here. The number in the new files is the computed one, with 55 decimals.

## The new version of the proof (2026-12-28, D-92)

The sections above describe the first version, the files of the first merge (D-86, Lean commit `254e7953`). On 2026-12-28 a part of these files was replaced. What the reader above
checked on the replaced files does not carry over to the new ones; the checks of the new files are listed here.

- **The theorems are the same.** `coefficientIVb_decimals` and `coefficient_IVb_near` have the same text, word for word. The type of each theorem and all 6,088 constants that the two statements use, directly or through types and definitions, were compared between the compiled files of the old and the new version: the same names and types, and the same values of the definitions, by the checksums of Lean. None of them is defined in a new, changed or deleted file.
- **What was replaced.** The folder of the row goes from 18.54 MB to 0.71 MB of text. The folder of the target has 5.91 MB before and 5.92 MB now; there the gain is in memory and in the size of the compiled files, not in the text. New library files, some of them shared with other groups: `BoxSize.lean` and `LabelPacks.lean` in `QED/Algebra/RowCert`, `Boxes.lean` and `Slots.lean` in `QED/FourLoop/LoopB/Gen`, `RowLegText.lean` in `QED/FourLoop/Passage`.
- **How the new proof differs.** **Target.** The certificate is the same: the same relations with the same multipliers in the same text, and the same theorem `good`. Only its tables are new. The numbers have as many bits as the longest multiplier needs (250 for each power of d − 4 instead of 416). Up to 32 labels, with the places of their terms, are packed into one number; a new theorem (`checkBy_of_packCheck`) shows that the test of the packed number implies the old test. The tables are defined in several files instead of one. **Row.** The polynomials of the stored row are no longer written out in the files. A command (`leg_polys`, [RowLegText.lean](../../QED/FourLoop/Passage/RowLegText.lean)) computes them from the stored system and the first coefficients, by the recurrence of the differential equation, and writes their definitions. No theorem depends on this computation: Lean's kernel tests the finished numbers as before.
- **What the reader checked.** One independent AI agent reader, who had no part in the proofs, audited the new version. Verdict: passed.
  - **Target.** The theorem `Target.good` has the same name and statement, with the same 73 functions, 27 pieces and relations. The reader decoded all 74 multipliers from the old and from the new tables: they are the same polynomials.
  - **False inputs.** 82 changes of multipliers, lists, sums, widths and orders were refused, and all true controls were accepted, on an example and again on the tables of this version.
  - **Row.** 17 changes of the matrix, 5 changed digits of the text and 16 wrong bounds of the joints were refused. A changed digit is refused by the joints of the row, not by the residual, because the command computes a solution from any first coefficients.
  - **Statements.** The reader listed the constants of both builds: 28,572 theorems of these folders and of the library below them occur in the old and in the new build, each with the same statement, and no old theorem is missing (helper lemmas that Lean makes itself are not counted). The statements of the four final theorems of IV(b) and IV(c) use no constant of the folders `NumB` and `NumC`.
  - **Compiled by the reader from source.** 27 files for the row, and 35 of the 72 files of the target with its library files. For the other 37 the reader relies on the compilation described below; where both exist, the compiled files are equal.
- **Compilation from source.** These runs were made for the landing by the agents that prepared it, not by the reader. All 60 new and changed files of both groups were compiled from source by the agent that leads the landing, with a private artifact cache, in the text of the commit `a9a1d998`: 47 of them in one run on this commit, the other 13 in earlier runs with the same text. The 74 unchanged files that import one of them were compiled again too: 63 in the run on this commit and 11 in an earlier one. There was no error and no warning about `sorry`. The run on this commit took 819 s on the clock, with 4,419 s user and 494 s system time; its largest process had 4.6 GB. The earlier run with the row of IV(b) took 921 s on the clock, with 3,124 s user and 413 s system time; its largest process had 7.7 GB. A second agent compiled a sample of 25 files from source: the last two files of each proof, 20 files drawn at random, and `RowLegText.lean`. There was no error and no warning, and the compiled files are identical, byte for byte, to the ones of the first agent. This agent did not compile the other files.
- **Time before and after.** **Target.** The new version is slower; it was taken back with D-95, see the section below. The whole folder of the target was compiled from source with three files at a time, twice in each version, in the order old, new, old, new: processor time 2,258 s and 1,784 s before, 2,005 s and 2,032 s now; on the clock 1,214 s and 848 s before, 842 s and 856 s now. The load of the machine was much higher at the start of the first pass of the old version, so only the second passes were made at similar load: there the new version needs about 14 % more processor time and about the same time on the clock. This is one pass of each version. The gain is in memory and in the size of the compiled files: largest process 8.9 GB before and 6.1 GB now, compiled files 1.10 GB and 0.80 GB, the largest compiled file 1,091 MB and 181 MB. An earlier text of this record gave only the first passes, which showed a gain in time. **Row.** About the same time as before, with much less text (each file compiled from source, the old and the new state directly after each other, two passes with swapped order, mean processor time of the two): the 22 files of IV(b) took 401 s before and 428 s now, among them the files of the legs 95 s and 121 s; the text has 18.54 MB before and 0.71 MB now, the largest process 6.3 GB and 6.2 GB. The two passes differ by up to 8 % in the sums, so only the change of the legs is clear: slower for IV(b), shorter for IV(c). The new shared file RowLegText.lean is not included. The figures for IV(c) are in [its record](FOUR-IVC-DECIMALS-AUDIT.md).
- **Axioms.** The final theorems use only `propext`, `Classical.choice` and `Quot.sound`. The same holds for all 4,755 constants that the 134 new, changed and newly compiled files of both groups declare.
- **Sealed statements.** The parallel version of the check of the frozen statements passed on the commit with the Lean files, `a9a1d998`, with 322 names, and on `69de47a0`, an earlier form of the commit with this record. The Lean commit on `main` is `6ab5413b`; it has the same files as `a9a1d998`, only its message differs. The commit with this record differs from `69de47a0` only in sentences about time, and in this paragraph, in three documents; the check does not read these documents, so it was not run a third time. The original version (`scripts/check_frozen_anchors.py`), which makes the same checks one after the other in one process, was started on `a9a1d998`. The landing did not wait for it. It has passed since then, on 2026-12-28, after 1 h 28 min.

## The new solution of the equations (2026-12-28, D-94)

After D-92 one more part of the proof was replaced: the files that solve the relations for the functions of the group and so prove the 155 stored equations. What the readers above checked on
the replaced files does not carry over to the new ones; the checks of the new files are listed here.

- **The theorems are the same.** `coefficientIVb_decimals` and `coefficient_IVb_near` have the same text, word for word. The type of each theorem and all 6,088 constants that the two statements use, directly or through types and definitions, were compared between the compiled files of the old and the new version: the same names and types, and the same values of the definitions, by the checksums of Lean. None of them is defined in a new, changed or deleted file.
- **What was replaced.** 34 new files with 1.18 MB take the place of 248 files with 8.11 MB in the folder `NumB/System`. 31 of the new files are in the folder `NumB/Solution`; the other three belong to the library: [SolvedKeys.lean](../../QED/FourLoop/LoopB/SolvedKeys.lean), [SolvedTables.lean](../../QED/FourLoop/LoopB/SolvedTables.lean) and [SolvedTablesText.lean](../../QED/FourLoop/LoopB/SolvedTablesText.lean). In [Equations.lean](../../QED/FourLoop/LoopB/NumB/Equations.lean) only the import, the set of the points that are left out and the comments are changed. The certificates of the relations are not changed.
- **How the new proof differs.** The solution writes 3101 of the functions as combinations of the remaining ones, with rational functions of x as coefficients. Lean's kernel tests that these expressions satisfy all 3101 relations; the relations are tested in 33 groups, and each group has one common denominator. That the relations have no other solution follows from one matrix with 3101 rows, which is shown to be invertible at x = 9 modulo 31. The first version divided the matrix into blocks. Then the 155 equations are tested with the same expressions.
- **Commands.** `SolvedTablesText.lean` defines nine new commands (`solved_data`, `solved_columns`, `solved_packed`, `solved_family`, `solved_limits`, `solved_part_group`, `solved_part_ders`, `solved_part_matrix`, `solved_part_rows`), which write the tables and the statements of their tests. None of them is `unsafe`. Nothing in them has to be trusted: the tests compare the tables with the certificates, and the kernel checks every proof.
- **What the reader checked.** One AI agent reader, who is not the author of the new files, audited the commit `270112c1`. Verdict: passed, no error found, with the limits below. The Lean commit of this merge, `e4ffe514`, has the same 35 new and changed files, and the compiled files of both are identical, byte for byte, so the result carries over.
  - **Read completely.** `SolvedKeys.lean`, `SolvedTables.lean`, `SolvedTablesText.lean` and `Solution/All.lean`. Every hypothesis of the general theorems is proved for the data of IV(b). The only condition that stays in the result is that the points left out contain the zeros of the denominators, of the determinant and of the factors of the equations; the final proof meets it.
  - **Statements.** The reader compared the same 6,088 constants with a separate program: all are equal. In the whole proof four of the constants that both versions have are different, as intended: the set of the points left out, the list of the equations, and two theorems about these equations.
  - **False inputs.** On the tables of this version Lean's kernel refused 109 changed inputs (relations, groups, expressions, rows of the matrix, equations, columns, the stored system) and accepted 18 true neighbours.
  - **Everything is used.** All 3101 relations, all 33 groups and all 155 equations occur in the final proof.
  - **Compiled by the reader from source.** 17 files: 16 of the 34 new ones and `NumB/Equations.lean`. Their imports came from the compiled files of the author.
  - **Not checked by the reader.** The other 18 new files were not compiled by the reader; they are files with data, and for them this record rests on the two compilations described below. The library files that `main` had already (`SolvedGroup.lean`, `SolvedSystem.lean` and others) were not audited again. The times were not measured by the reader.
- **Compilation from source.** These runs were made for the landing by the agents that prepared it, not by the reader. The 34 new files, the changed file `Equations.lean` and the two unchanged files above it, `Assembly.lean` and `Decimals.lean`, were compiled from source twice, by two agents in separate builds. The compiled files of the two builds are identical, byte for byte. In the run on the commit with the Lean files 12 unchanged library files were compiled again too, 49 files in all: 452 s on the clock with two files at a time; its largest process had 12.4 GB. There was no error and no warning about `sorry`.
- **Time before and after.** The 248 old files and the 34 new ones were compiled from source, three files at a time with one thread each, with the files that they import taken from an earlier compilation. Processor time (user and system, summed over the files): 2,532 s before and 593 s now, about 77 % less; on the clock 14 min 0 s and 3 min 19 s. This is one pass of each version, the old one first, so the scatter is not known. The machine was shared: its load was 62 at the start of the old version, 81 between the two and 82 at the end. The largest process grew from 10.2 GiB to 11.5 GiB. For the whole of IV(b) the saving is estimated, not measured, at about 14 to 17 %. The estimate rests on one compiled file for each of the 24 most expensive kinds of file, and on the times of an earlier build for the rest.
- **Axioms.** The final theorems use only `propext`, `Classical.choice` and `Quot.sound`. The same holds for all 15,138 constants that the 49 files compiled in this run declare, and for everything below them.
- **Sealed statements.** The parallel version of the check of the frozen statements passed on the commit with the Lean files, `e4ffe514`, with 326 names. The commit with this record changes only `README.md` and documents, which the check does not read, so it was not run again. The original version (`scripts/check_frozen_anchors.py`), which makes the same checks one after the other in one process, was started on the same commit. The landing did not wait for it. It has passed since then, on 2026-12-28, after 3 h 12 min.

## The target again with the earlier tables (D-95)

- **What was replaced.** The tables of the target from D-92 are taken back: 28 files of the folder `NumB/Target` are changed and 7 are deleted. The folder is now identical to the one of the first merge (D-86). The row (D-92) and the solution (D-94) stay.
- **Why.** The version of D-92 needs more processor time: in a sample 1,483 s against 1,287 s, and in full passes at similar load 2,032 s against 1,784 s. The conditions of the measurements and the price in memory are given in [D-95](DECISIONS.md).
- **What the checks of the first version cover.** The reading and the tests of the first version, described above, were made on this text of the target. No file that the target imports, directly or through other files, has changed since the Lean commit of that merge (`254e7953`).
- **The theorems are the same.** `coefficientIVb_decimals` and `coefficient_IVb_near` have the same text, word for word. The type of each theorem and all constants that the two statements use, directly or through types and definitions (6,088 with the two theorems), were compared between the compiled files of the old and the new version: the same names and types, and the same values of the definitions, by the checksums of Lean. None of them, except the two theorems themselves, is defined in a new, changed or deleted file.
- **Compilation from source.** The agent that leads the landing compiled all 1,047 files that are new or changed, or lie above such a file, from source on the commit with the Lean files, `130b55e8`: 978 in one compile of all groups, and the other 69 one by one with Lean itself, because that compile had taken finished files of earlier builds for them. The 69 results are identical, byte for byte, to the files used. There was no error. Processor time (user and system): IV(b) 5,590 s without the 60 files of the target, IV(c) 7,960 s, IV(d) 13,152 s, common and last files 554 s, the 69 files 3,149 s; together 8.4 hours. The largest process had 19.0 GB. The machine was shared, with a load of about 100, and one group was stopped and continued with more threads, so these times are not compared with earlier ones.
- **What the reader checked.** One AI agent reader, who wrote none of the changed files, audited the Lean commit `130b55e8`. Verdict: passed, no error found, with the limits below.
  - **Target.** The folder is the one of the first merge, file by file, and all files that it imports are the same as then.
  - **Statements.** The reader compared the statements of all six final theorems, and every definition below them, on the complete compile with the state before: all are equal.
  - **New row tests.** The four files of the library were read completely. The reader proved separately, for all arguments, that each of the five new tests is equal to the old one, so the new tests refuse exactly what the old ones refuse.
  - **False inputs.** 27 changed inputs of the row tests with the real data: 18 refused, 9 accepted. The reader looked at each accepted one: the changed statement is still true, or the change is in a place that is not read or that another test refuses.
  - **Commands for the tables.** All 589 files of the three groups that run the changed commands and whose text did not change have the same compiled files as before, byte for byte.
  - **Not checked by the reader.** The large files with data were compiled by the reader only in samples.
- **Axioms.** The six final theorems of the three groups use only `propext`, `Classical.choice` and `Quot.sound`, before and after the change (checked by the reader on the complete compile).
- **Sealed statements.** The parallel version of the check of the frozen statements passed on the commit with the Lean files, `130b55e8`, with 326 names. The commit with this record changes only `README.md` and documents, which the check does not read, so it was not run again. The original version (`scripts/check_frozen_anchors.py`), which makes the same checks one after the other in one process, was started on the same commit. The push of this landing does not wait for its result, which will be entered here later.

## Open remarks

1. The reader read the statements of the general theorems on the row, on the integrals and on the bounds, not their proofs. Their correctness rests on Lean's kernel.
2. The files that `main` had already were not compiled again by the reader; they came from a stored build.
3. The reader read the commands that write theorems in full.
