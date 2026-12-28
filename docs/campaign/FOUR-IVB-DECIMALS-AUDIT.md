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
- Terms and definitions from a text or a table: [MapText.lean](../../QED/DimReg/GaussCert/MapText.lean), [MoveText.lean](../../QED/DimReg/GaussCert/MoveText.lean), [Tables.lean](../../QED/FourLoop/LoopB/Gen/Tables.lean), [LabelShortText.lean](../../QED/FourLoop/LoopB/LabelShortText.lean), [LabelText.lean](../../QED/FourLoop/LoopB/LabelText.lean), [RenumberText.lean](../../QED/FourLoop/LoopB/RenumberText.lean), [SolvedText.lean](../../QED/FourLoop/LoopB/SolvedText.lean).
- Commands that also write theorems, with their proofs: [ConvJoin.lean](../../QED/FourLoop/LoopB/ConvJoin.lean), [ConvStored.lean](../../QED/FourLoop/LoopB/ConvStored.lean), [ConvText.lean](../../QED/FourLoop/LoopB/ConvText.lean), [LabelCutText.lean](../../QED/FourLoop/LoopB/LabelCutText.lean), [LabelRelations.lean](../../QED/FourLoop/LoopB/LabelRelations.lean), [RowTable.lean](../../QED/FourLoop/LoopB/RowTable.lean).

New in `main` is the word `unsafe`, for five functions: `evalAs`, `elabChgs` and `elabRows` in [MapText.lean](../../QED/DimReg/GaussCert/MapText.lean), `elabMoves` in
[MoveText.lean](../../QED/DimReg/GaussCert/MoveText.lean) and `elabLabelTables` in [Tables.lean](../../QED/FourLoop/LoopB/Gen/Tables.lean). They evaluate data while a file is being
read; the last one also writes the definitions of the tables. Lean does not allow a theorem to use an `unsafe` function.

## Comparison with the literature

| | Value |
| --- | --- |
| Proved here | 0.8222844858110343467198940487995984226061548580473461053 (error at most 10⁻⁵⁰) |
| Laporta (2017), [arXiv:1704.06996](https://arxiv.org/abs/1704.06996), Table 2, set 23, read in the paper by the reader | 0.822284485811034346719894048799598422606 |

The published value is a comparison only. It is not used in any proof. All its 39 decimals agree with the number proved here. The number in the new files is the computed one, with 55 decimals.

## Open remarks

1. The reader read the statements of the general theorems on the row, on the integrals and on the bounds, not their proofs. Their correctness rests on Lean's kernel.
2. The files that `main` had already were not compiled again by the reader; they came from a stored build.
3. The reader read the commands that write theorems in full.
