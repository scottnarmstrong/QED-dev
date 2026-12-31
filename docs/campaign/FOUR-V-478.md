# Four loops, the 478 diagrams of group V outside set 3, and the sum of all groups

Record of 2026-12-30. All files were compiled again from an empty folder on 2026-12-30, starting from the archives.

## What is proved

Group V consists of the 518 four-loop diagrams with one open electron line, four photons and no closed electron loop. Set 3 of Laporta's six sets, 40 diagrams, has its own
[record](FOUR-V-SET3-AUDIT.md). The other 478 diagrams, sets 1, 2, 4, 5 and 6, are computed here as one sum, with their on-shell counterterms.

```lean
theorem otherFive_coefficient_near_478 :
    (∃ a : ℝ, IsOtherFiveSetsCoefficient a) ∧
      ∀ a : ℝ, IsOtherFiveSetsCoefficient a →
        |a - (-1.5549449642044675553391681324165762951294268235891631744640396548)| ≤
          8 / 10 ^ 51

theorem groupV_coefficient_near_518 :
    (∃ a : ℝ, IsGroupVCoefficient a) ∧
      ∀ a : ℝ, IsGroupVCoefficient a →
        |a - (-2.176866027739540077443259355895893938670255434563835178860934744602)| ≤
          1 / 10 ^ 50
```

The third theorem, `electron_pauli_through_four_loops`, has no hypothesis about any group. The coefficient `A` of $(\alpha/\pi)^4$ from all 891 diagrams exists, is unique and satisfies
$|A+1.9122457649264455741526471674398300088200|\le 987060001/10^{40}$, which is less than $10^{-31}$. The theorem also says that the sum of the vertex diagrams of the orders $e$ to $e^9$ gives the magnetic moment
with the coefficients of one, two and three loops proved before and with this `A`, when the regulators are removed in the stated order. It is the
[general theorem](../../QED/GradedProof/Lande/HeadlineFourPauli.lean), whose only hypothesis is the bound for group V, applied to `groupV_coefficient_near_518`.

The three files as text: [478 diagrams](../../certificates/group-v-478/theorems/FinalOtherFive.lean) ·
[group V](../../certificates/group-v-478/theorems/FinalGroupV.lean) ·
[sum of all groups](../../certificates/group-v-478/theorems/WholeSumFinal.lean).

**The definitions a reader has to trust** were all in this repository before: `IsOtherFiveSetsCoefficient` ([file](../../QED/FourLoop/GroupV/OtherFiveSets.lean)) and
`IsGroupVCoefficient` ([file](../../QED/FourLoop/GroupV/Coefficient.lean)), audited with the [general theorems](FOUR-V-GENERAL.md), and the frozen definitions of the
four-loop coefficient and of the renormalized vertex ([folder](../../QED/Frozen)).

**Not claimed.**

- There is no separate number for any of the sets 1, 2, 4, 5 and 6.
- The numbers 478 and 518 of diagrams were counted by programs. The labelled words with a marked vertex are counted in Lean ([word count](../../QED/FourLoop/GroupV/WordCount.lean)).
- Nothing about other gauges than Feynman gauge, and nothing about muon or tau loops at four loops.
- The theorem about the sum of all groups needs the counterterms through $e^6$. It does not state the relation to the Landé factor of a scattering amplitude, which needs those through $e^8$. A [separate theorem](../../QED/Textbook/GFourSum.lean) does (decision D-104). Applied to `groupV_coefficient_near_518` it is compiled as [`GFactor.lean`](../../certificates/group-v-478/GFactor.lean) (decision D-105).
- Nothing about the convergence of the series in $\alpha$.
- The [seal of the three propositions](../../certificates/group-v-478/sealed-theorems.json) fixes their texts, the texts of the definitions that give them their meaning, the published theorems and the release checksums (D-106, approved by the author on 2026-12-31). The theorem about $g$ awaits a separate decision.

## How the number is proved

1. **From diagrams to integrals.** The coefficient is the limit of a finite sum of dimensionally regularized integrals as the dimension tends to four ([general theorems](FOUR-V-GENERAL.md)).
2. **Traces.** Lean computes the traces along the electron line, 249 words in all, and compares the sum with a stored combination of integrals.
3. **Reduction.** Stored relations (integration by parts and changes of the loop momenta) reduce this combination to 283 final integrals. Lean checks every relation that is used and the cancellation of everything else.
4. **Differential equations.** Stored relations also prove a linear system of 857 differential equations in the external momentum for the functions behind the final integrals.
5. **The number.** Stored approximate solutions of the adjoint system are followed from the mass shell to infinity. The kernel bounds their defects with exact integer arithmetic.

The program for finding the largest relation table is now in [scripts/numerics/four_loop_tables/](../../scripts/numerics/four_loop_tables). The programs for the other relations, the approximate solutions and the other stored numbers are still outside this repository. All these numbers are data: Lean's kernel tests them, and nothing is assumed about them or about the programs.

## Where the files are

Git holds 364 new Lean files: the general theorems that compile without stored data, and the general theorem about the sum of all groups. No Lean file that was in the repository before is changed.
The other 246,163 files, 238 GB, among them 61,692 Lean files, are generated files with stored numbers, the general theorems that need them, and the three final files. They are too large for Git and are attached to the release
[`group-v-data-1`](https://github.com/scottnarmstrong/QED-dev/releases/tag/group-v-data-1) as 143 archives, about 56 GB to download.

```bash
python3 scripts/fetch_478.py
```

The script needs Python 3.10 or newer and the `zstd` command. It verifies each archive before it is unpacked and each installed file against the [checksum list](../../certificates/group-v-478/manifest.json).
The same command continues an interrupted download. `--part NAME` selects one part; `--check` verifies installed files without the network. The archives of a part are deleted when its files are installed; `--keep-archives` keeps them.
`python3 scripts/check_group_v_478.py` checks that no Lean file in Git needs an archived one and that the three texts above are the archived files.

[How to compile everything](../../README.md#checking-all-four-loops-yourself), with the disk space, memory and time needed.

## The build and its checks

- **Build.** The theorems need 62,056 new Lean files. 59,642 of them were compiled and measured in this build on one shared machine, from 29 December 2026, 12:23, to 30 December, 03:25, 15 hours on the clock: 491 hours of processor time. The other 2,414 were compiled before, and their time is not in this record. The largest file needed 22.0 GiB of its own memory. A program of our own around Lake chose the order.

Passed:

- **Axioms.** The two theorems about group V and the one about the sum depend only on `propext`, `Classical.choice` and `Quot.sound`.
- **Statements.** The statements of all three theorems are, as expressions, the approved ones.
- **Sources.** All 103,593 source files of the build tree, which include every file below the two theorems about group V, are equal to a list of approved SHA-256 values. The approval of a text included a search for `sorry`, new axioms, compiled evaluation and changed limits.
- **Sum of all groups.** The file with the third theorem was compiled against the compiled files of this build and of earlier builds. The compile from an empty folder (below) includes it.
- **Compiled files.** 72,504 files of this project stand below the two theorems about group V. For 63,694 of them the records of the build name the source text that was compiled, and it is the approved one. For the other 8,810 see below. 2,939 compiled files had already been packed or removed to save space; for these only the records were checked.
- **Inputs.** The tables of the build were compared again with the raw data they were written from.
- **Independent audit.** An AI agent who wrote none of the files checked the source texts, the records of the compiled files, the inputs, the statements and the axioms with programs of its own. The readers of this project are AI agents; this is not a refereed review by people.

**The second compile, and what is different.**

- **Compile from an empty folder.** All 77,464 files that the theorem about the sum of all groups needs were compiled again on 30 December 2026, from 04:53 to 16:06, 11.2 hours on the clock, without an error in a proof. They took 595.3 hours of processor time: 503.7 for the 61,692 archived files, the rest for the 15,772 files in Git. The largest file needed 22.0 GiB of its own memory. The order came from the same program of our own, and 19,526 files were compiled with `Elab.async=false` (decision D-103). A separate program then read everything again from the disk. All 261,938 source and data files have the SHA-256 values of the published commit and archives; each of the 77,464 files was compiled by a `lean` process of this run that ended without an error, and none was taken from a cache; every compiled file (601 GB in all) still has the content hash that was recorded when it was compiled. Mathlib and the other packages stand at the commits of `lake-manifest.json`. 72,202 of the files could be compared with the first build: the main compiled files (`.olean`), which hold the statements, are all equal byte for byte. In 1,663 of these files another part differs, for reasons that we expected and that the decision lists. For the other 5,262 files the first build left no record to compare with. (Decision D-105.)
- **8,810 files taken over from earlier builds.** These are files below the theorems about group V that were not compiled again in this build. 8,803 of them were on `main` before; 7 are new, and one of these, `PortFrame`, has been compiled again since then with equal result. Their source texts are the approved ones, but no record of their own ties each compiled file to its text. The theorem about the sum of all groups needs 4,909 further files of `main`, also taken from earlier builds; for 2,579 of them the same holds. The compile from an empty folder has compiled all these files from their approved texts.
- **Eight files of `main`** below the new theorems differ from the texts of this build in comments only.
- **One archived file, `QED/Build478/PortResidue.lean`,** is not literally the text that we compiled first. Two lemmas in it (`encode_mul`, `encode_add`) use a variable `P` that was not declared; Lean had added it by itself. The options of the [lakefile](../../lakefile.lean) forbid that, so `{P : PackParams}` is now written out. Statements and proofs are the same: the compiled files (`.olean`) from both texts are equal byte for byte. Only the index for editors (`.ilean`) differs, because it stores positions in the text.
- **Plain Lake.** The build passed some options to Lean itself. 85 files under `QED/Build478`, from 82 of the 826 kinds of files there, and one other file were compiled again with plain Lake and the options of the lakefile. (Files whose names differ only in numbers count as one kind; these 82 kinds contain 37,496 of the 60,635 files there.) All compiled, and every part is equal byte for byte to our build, except the private part (`.olean.private`) of 18 files that our build had compiled with `Elab.async=false`. A second sample of 29 files, each of another kind, also compiled; in one of them, `RowBindingChangedZero`, the public parts of the compiled file differ from our build as well: the names and statements are the same, but plain Lake also stores the proofs of two equation lemmas that Lean makes by itself. The compile from an empty folder gives `Elab.async=false` to 19,526 of the 77,464 files, and for these it does not test a plain `lake build` (D-103).

## Reading the theorems without the archives

The [three exact propositions](../../certificates/group-v-478/statements) need only definitions that are in Git.
`python3 scripts/check_sealed_478.py` checks their texts and the installed release checksums without the archives. The [verification guide](../DEVELOPMENT.md#four-loop-seal) explains what this check and the compiled comparison establish. The following commands compile the general theorem about the sum of all groups with the bound for group V as its hypothesis, using the files in Git:

```bash
lake exe cache get
LEAN_NUM_THREADS=1 lake build +QED.GradedProof.Lande.HeadlineFourPauli
```
