# Four loops, the decimals of set 3 of group V (40 diagrams): audit and checks

Record of 2026-12-29. The statement and its definitions, the main theorems on the way to the number and the use of the stored numbers were audited by an independent AI agent reader who wrote none of the files; most of the new files were not read (see below).
A second AI agent reader read the loader of the tables of relations. This is not a refereed review by people.

## What is proved

The theorems are in [Coefficient.lean](../../QED/FourLoop/GroupV/SetThree/Coefficient.lean), namespace `QED.FourLoop.GroupV.SetThree`.

**In plain words.** Take the 40 vertex diagrams with four photons, no electron loop, one photon across the external vertex, one photon on one side of it and two on the other. Add the counterterm diagrams for their divergent
subdiagrams, renormalized on the mass shell. With a photon mass, a photon cutoff and regulator fermions the sum is a finite number at small momentum transfer. When the regulators are removed it tends to A (α/π)⁴, and

  A = −0.621921063535072522104091223479317643540828610974672004396895089802, with an error of at most 10⁻⁵⁰.

The number 3 is the number of the set in S. Laporta's list.

**In Lean:**

```lean
theorem setThree_coefficient_near :
    (∃ A : ℝ, IsSetThreeFamilyCoefficient A) ∧ ∀ A : ℝ, IsSetThreeFamilyCoefficient A →
      |A - (-0.621921063535072522104091223479317643540828610974672004396895089802)| ≤
          1 / 10 ^ 50

theorem coefficient_setThree_near {A : ℝ} (hA : IsSetThreeFamilyCoefficient A) :
    |A - (-0.621921063535072522104091223479317643540828610974672004396895089802)| ≤
      1 / 10 ^ 50
```

There is at most one such A (`IsSetThreeFamilyCoefficient.unique`). The first theorem has no hypothesis, the second only the one that A is a coefficient of the set.

**Not claimed.**

- Nothing about the other 478 diagrams of group V, which form the other five sets.
- That the six sets together are group V. No coefficient of the whole group is proved to exist, and none of the complete four-loop coefficient.
- Nothing about other gauges. The set is one of those that Laporta lists as gauge invariant; Lean computes it in Feynman gauge with a photon mass and proves nothing about other gauges.
- The numbers 40 and 208 = 40 + 168 (diagrams without and with counterterm diagrams) were counted by programs. They are not theorems.
- Nothing about other orders of the limits, and nothing about the muon or the tau.
- There is no exact formula for A, unlike for the groups I to IV: Lean proves that A exists and encloses it.
- No statement of set 3 is frozen.

## The definitions a reader has to trust

The proof does not have to be trusted: Lean's kernel checks it, and the only number in the statements is the decimal number itself. A reader has to agree that the definitions in the statement say what is meant.

- **New with this work**, in [SetThreeFamily.lean](../../QED/FourLoop/GroupV/SetThreeFamily.lean): `IsSetThreeFamilyCoefficient` and what it uses, `IsSides 1 1 2` (which diagrams: one photon across the external vertex, one and two on the sides) with
  `linePosition`, `orderOn` and `crossingCount`, and `IsSetThreeData` (which counterterms).
- **Already on `main`**: `IsOrderNinePartsLimit` ([PartsLimit.lean](../../QED/FourLoop/Groups/PartsLimit.lean)), the form of the statements of the groups I to IV, with the Feynman rules, the regulators, the order of the limits
  (first ε, then the momentum transfer, then photon mass and cutoff, last the regulator fermions), the form factor F₂ and the normalization; `ThreeLoop.IsOpenLineOnly`, `ThreeLoop.IsVPShareOnShell` and
  `ThreeLoop.noLoopRemainder` (folder `QED/Frozen/ThreeLoop`); and the definitions below these, down to Lean and Mathlib.

The counterterms are those of the frozen three-loop theorem for the diagrams without closed loops. In the diagrams of set 3 only counterterms of the two lowest levels occur, and none sits at the external vertex, so no convention about
the division of a counterterm between the six sets is needed.

## How the number is proved

1. **Diagrams to an integral.** At fixed regulators the sum of the 208 diagrams is an integral over four photon parameters (`isSetThreeLink`, no hypothesis).
2. **Removing the regulators.** The renormalized moment vanishes when photons become very hard or very soft at the same rate (`vanishesAtFaces_hard`, `vanishesAtFaces_soft`). Therefore the coefficient is the limit of a sum of dimensionally regularized integrals as the dimension d goes to 4.
3. **Traces.** The traces along the electron line are computed in Lean: the kernel multiplies the matrices out, and the sum of the 76 terms is compared with a stored combination of integrals at 170,016 labels.
4. **Reduction.** Three tables with 1,912,676 rows (integration by parts, changes of the momenta, sectors that vanish) reduce this combination to 123 final integrals.
5. **Differential equations.** The final integrals are values at the mass shell of functions of the external momentum. 358 such functions solve a linear system of differential equations at d = 4. The system is not assumed: it is the limit for d → 4 of
   stored relations between integrals in 276 sectors, and of 796 rows that express the functions, their derivatives and four further relations by 438 integrals.
6. **The value.** Two stored rows, polynomials on 5 and 7 intervals, are followed from the mass shell to infinity. Lean's kernel bounds their defects in exact arithmetic. At infinity only one function has a value that the proof needs, 1/16, a product of one-loop integrals; it is proved too.

The stored numbers were found by programs outside Lean. Nothing is assumed about them: a wrong number can make a test fail, but it cannot make the theorem wrong.

## What the readers checked

The first reader audited the parts while they were being finished, at different commits.

**Not every new file was read.** The first reader read the new definitions that the final statement rests on, the final theorem, the main theorems on the way to it that are named below, and most of the programs that load stored data; the one for the tables of relations was read by the second reader.
Of the 717 new files that are not stored data, at least 498 are not mentioned in the reader's notes, among them most files on the link to the diagrams, on the two limits of the regulators and on the integrals over the photon parameters. These were searched by program for ways around the kernel, compiled from source and included in the check of the axioms, like all others.
An intermediate statement in them that says less than its description would not have been noticed; it could not make the final theorem wrong. The other 869 files hold stored data, in 41 families of files of the same kind. They were compared by program by their form, with comments, data texts and numbers left out; the numbers themselves were not read. Everything below was done by the first reader where nothing else is said.

- **Statement.** The reader proved in Lean that the predicate is equivalent to the statement of the groups IV with exactly two changes, the counterterms and the choice of diagrams; that on the two lowest levels these counterterms are those
  of the whole group V; and that the statements use only the three standard axioms. The new definitions were read by their bodies.
- **Diagrams.** With an own program the reader built the vertex diagrams with one to four photons (1, 6, 50, 518). Set 3 has 208 = 40 + 168 diagrams (96 with one counterterm, 64 with two, 8 with three), none with a counterterm at the external
  vertex, and each counterterm stands for a complete sum of subdiagrams. The definition of the repository, evaluated on the list of diagrams of order e⁹ of `main`, selects the same 208, one by one (an evaluation, not a theorem). Another reader,
  who audited the statements for the whole of group V, counted 40 diagrams and 168 counterterm diagrams again with own programs.
- **Link to the diagrams and limits of the regulators.** The link has no premise, and no definition made only for the proof enters its meaning. The two limits have no premise beyond the range of the dimension. In the versions from before the move into this repository, Lean's kernel accepted again
  the declarations of the link (4,734), of the integral over the photon parameters (4,576) and of the two limits with the link to the table of integrals (11,995).
- **Traces.** The theorem has no premise. The 76 terms were computed again with explicit Dirac matrices at random momenta modulo a prime; for the dimensions 3 to 8 the results agree with the stored combination on all four families of integrals that occur. This is a test at random points, not a proof.
- **Tables of relations.** Every row of the three tables (1,690,003, 106,947 and 115,726) was expanded again from the relations, and the sums were taken at every label and every order modulo the prime 2³¹ − 1: no wrong label; a changed multiplier and a removed group of rows were detected.
  This tests the data files handed to Lean. Of their copy in Lean only the number of rows was compared; an error there could stop the proof, not make the theorem wrong. The rows that remain after the reduction are tied to the traces and the final integrals by theorems, and a forgotten exception makes the test false.
- **Sectors of the differential equations.** In all 276 sectors the values of the labels that the sector hands on to other steps are a theorem of exactly the form that the next step asks for. These are 49,940 labels, none twice; they are a part of the 165,366 labels with stored values, a number counted by the author of the data and not checked by the reader. The sectors take 83,183 labels from other sectors, and each of them is handed on by another sector. A circular argument is impossible, because each list has to be a theorem before it is used.
  Relations put in twice, wrong counts, labels without a source and changed signs were refused by the kernel in three sectors.
- **The 796 rows and their limits.** The end theorems of the rows were compared by program with the premise of the next theorem: each of the 796 rows once, word for word in the form asked for. The theorems that lead from the tests of the rows to the tables of the limits d → 4 were read, but not those on the limits of the single functions. The direction and sign of the system of differential equations were derived again by hand.
- **Rows along the path.** All 358 functions stand in the same order in the equations, in both rows, in the joint and in the values at the mass shell. The change of functions of both rows was tested with an own program at three random points modulo 2⁶¹ − 1. The sum of the error bounds, computed again, is 2.95·10⁻⁴⁶, and the proof allows 1.97·10⁻⁴⁵.
- **It fits together.** For the main steps the reader compiled a file of their own that puts the new theorems into the next one without a change of the text. Of the final theorem no hypothesis is left; it was read on the commit of this merge.
- **Ways around the kernel.** The reader searched the new files for commands that add declarations without the kernel's check, for plug-ins, native code, axioms, options and changes of the build. Found were the commands and elaborators listed below, which all leave the check to the kernel, and options for the linter and for the order of the work
  (`Elab.async false`), which do not change what the kernel checks. No new file reads another file, the clock, the environment or random numbers. The search was repeated on the commit of this merge.

### Findings of the audit and what was done

- A comment placed a part of a counterterm in the wrong group of diagrams (II(b) for III). No effect on a formula. Corrected.
- The reader asked that the final theorem state the number in decimals, and that every coefficient of the set lies within 10⁻⁵⁰ of it. Done.
- A definition in the check of the traces had one sign per photon too many, so that what its description said was false for an odd number of photons. Repaired and read again.
- The text readers of the trace check read a wrong text silently as zero or as another instruction. They now stop with an error.
- The stored combination has to include the labels of vanishing sectors, else one equation of the proof is false. The Lean file includes them.
- The rows of one table used more hosts than the Lean list had. Found before the data were loaded. The list was widened to all 17.
- An early form of the final theorem had a hypothesis with a wrong sign for two of the three tables. The reader had first called this hypothesis true and corrected that later. It could not have been proved for the real tables, so it could not have led to a wrong theorem. The sign is now a free factor of a proved theorem.
- One premise about the rows asked for an equation at all values of the variables, which is false where a denominator vanishes. It is now asked for outside these values, and the conclusion is the same.
- One sector had six relations whose meaning was not tested by the ordinary test. A test of its own was added; the ordinary one, and the new one with only five of the six, refuse this sector.
- At first no theorem led from an accepted test of a product of matrices to its limit for d → 4. These theorems are now proved ([MatrixLimits.lean](../../QED/FourLoop/GroupV/Path/MatrixLimits.lean)).

## Axioms

`setThree_coefficient_near` and `coefficient_setThree_near` use only `propext`, `Classical.choice` and `Quot.sound`. The first reader printed this from their own compiled files, and walked through the 2,212,291 constants of the 1,586 new modules and everything below them, 2,341,483 constants in all: no other axiom, none declared in a new module, and nothing marked `unsafe` but the five elaborators named below. The agent that leads the landing walked through 2,212,605 constants, those of the 1,586 new modules and of six more modules that are not part of this merge, and all constants below them: the same three axioms and no other.

## Commands and elaborators of the new files

- **Five term elaborators marked `unsafe`**, in [Text.lean](../../QED/FourLoop/LineTrace/Text.lean): `code%` reads a program that multiplies matrices along electron lines from a text, `target%` a list of coefficients; `words%`, `prog%` and `basis%` compute, from such a program,
  its list of words, the form that the kernel runs and the generators. They are `unsafe` because they run compiled code while a file is read. Each one only returns a term, written with constructors and numerals, and adds no declaration and no axiom.
- **Why the kernel checks what they produce.** The kernel type-checks each term. Nothing assumes that it is the value of the text or of the computation: the files that use these terms test by `decide +kernel` that the words and the kernel program belong to the program, that the generators have their scalar products, and that running the program
  gives the list of coefficients. The reader listed the 2,268 constants that the statement about the traces uses through types and definitions: none of them comes from these elaborators. A wrong value can stop the build, not make the theorem wrong.
- **Commands** that write definitions or theorems from stored texts are in 28 further files: the readers of the relations (`Relations/TableLoader.lean` and three smaller files), of the remaining rows and of the target, of the sectors, rows and products of the path (16 files in `GroupV/Path`) and of the two rows (6 files in `GroupV/Rows`).
  They add declarations in the ordinary way, with the kernel's check. Eight files of the folder `HardLimit` have only a local abbreviation for their own proofs.

## What was not checked

- **Most new files were not read.** Of the 1,586 files, 869 hold stored data and were compared by their form, not number by number. Of the other 717, the reader's notes mention at most 219; for at least 498, most of them with intermediate theorems, no reading is recorded. An intermediate statement there could say less than its comment, and nobody would have noticed. This cannot make the final theorem wrong: it has no hypothesis, the new definitions that give it its meaning were read, and the kernel checked everything below it.
- In the files that were read, the definitions and statements were read, and the proofs only in places. The proofs rest on the kernel.
- **No second proof checker gave a result.** The only kernel was Lean's own.
- The definitions of `main` below the statement were not audited again here; they passed the audits of the other groups.
- The files of `main` below set 3 were not compiled again; they come from the build of `main`.
- The reader has no four-loop value of their own computed from the diagrams.
- That the triangle loops in the counterterms of level 1 cancel (Furry's theorem) was not checked; the same rule is in the three-loop theorem.
- One digest in the [record of the decision](DECISIONS.md) (D-97), that of the list of raw files of the 276 sectors, was not compared by the reader. No theorem depends on it.

## Compilation from source

- **All new files.** Each of the 1,586 new files was compiled from source by the first reader, in a clone of their own, but not all at the commit of this merge: 626 and 886 files were compiled at two earlier commits, and 74 at this one. For the 1,512 earlier ones their own text and the texts of all files below them are the same as here, with the same toolchain, options and packages, and the compiled files had not changed since. No file failed.
- **Messages.** Exactly these and no other: Four notices that an exponent above 256 is not evaluated (`FastClosingRows.lean`, `FastRelationPowers.lean`, `FastMoves.lean`, `WideLabels.lean`) and one notice of an unused variable (`TableLoader.lean`).
- **Time.** 17.55 hours of processor time (user and system) for the new files, added up over these runs, on a shared machine. The longest file, `SetThree/Path/Rows06Part1.lean`, took 447 s.
- **Memory.** Each file was compiled under a hard limit of at most 14 GiB. Library files already in the file cache do not count against it, so the largest file was compiled once more with all library files counted; it also passed under 14 GiB (15.0 GB). It is `SetThree/Path/Rows08Part23.lean`, with 10.5 GiB of its own and 15.5 GiB in all when no limit forces it to give mapped library files back. So 16 GB are enough if one file is compiled at a time; this was tested for the largest file only. `lake build` without a setting compiles several files at once and can need several times as much. With `LEAN_NUM_THREADS=1`, tried on a small project and not on this repository, only one Lean process ran at a time.
- **Size.** 1,586 new Lean files with 2.24 GB of text, nearly all of it stored numbers. No existing Lean file is changed or deleted. The merge adds 0.88 GB to a download of the repository; a fresh clone has 3.85 GB, 1.07 GB of it history.
- **Sealed statements.** The rules of `scripts/check_frozen_anchors.py` were run on the commit with the Lean files by a wrapper that spreads the work over six processes: passed, all 326 frozen names unchanged, in 505 s (1,456 s of processor time, largest process 13.6 GB). The script itself, in one process, had been started on the same commit and was still running, without a message, when this record was written.

## Comparison with the literature and with numerical calculations

None of these numbers is used in a proof.

- **Literature.** S. Laporta, [arXiv:1704.06996](https://arxiv.org/abs/1704.06996) (version 2), Table 2, set 3: −0.621921063535072522104091223479317643540. All 39 decimals agree with the theorem (compared by the reader too); the difference, 8.3·10⁻⁴⁰, is smaller than one unit of the last printed decimal.
  That his set 3 is the set of the statement (one photon across the external vertex, one and two on the sides) rests on the reading of Figure 2 of that paper and on the project's own calculation for this set, which gives his number; the reader of the audit did not see the figure.
- **First numerical calculation of the project** (before the Lean proof, no proved error bound). The same differential equations solved numerically along two paths agree in 66 decimals. Not blind: the agent that made it had Laporta's number in memory, though no program has it as an input.
- **Second numerical calculation**, by another agent with its own programs and its own reduction, in dimension 4 + h instead of dimension 4. At h = 10⁻⁸ it gives −0.62192109040578816808; as a value for dimension 4 the agent stated −0.6219211 with an error of at most 10⁻⁷ (its own estimate). This agrees with the theorem within that error.
  Not fully blind: the agent remembered −0.62192 as one of six published values without knowing which set it belongs to. At h = 2·10⁻⁸ it gives −0.62192111727650428100. The straight line through the two values gives −0.62192106353507206 at h = 0, 4.7·10⁻¹⁶ from the proved number; the agent had set 4·10⁻¹⁵ in advance as its bound for the curvature. The proved number was not told to the agent before the second value was written down. Both runs share the list of diagrams, the projection to F₂ and the formula for the counterterms.

Verdict of the first reader: passed, with the limits named under "What was not checked".
