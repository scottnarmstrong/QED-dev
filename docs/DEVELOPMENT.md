# Development guide

[Front page](../README.md) · [Campaign status](campaign/STATUS.md) · [Decisions](campaign/DECISIONS.md) · [Findings](campaign/FINDINGS.md) ·
[Working rules](../AGENTS.md)

This page is for people and agents who work on the code. The results and how to check them are on the [front page](../README.md).
Labels such as D-10 are entries of the [decision log](campaign/DECISIONS.md).

## Progress

<!-- HQ:progress:start -->
| Part | State |
| --- | --- |
| Campaign setup | Complete |
| Sources and exact specification | Complete |
| Complete one-loop calculation | Complete |
| Numerical certification pilot | Complete |
| Complete two-loop calculation | Complete |
| Complete three-loop calculation | Complete |
| Muon and tau terms at three loops | Complete |
| [Four loops](../README.md#the-891-diagrams-by-group), electron alone | Complete: 891 of 891 diagrams |
| Experimental comparison | Planned |
<!-- HQ:progress:end -->

This table comes from the [progress ledger](campaign/progress.json). The [four-loop table](../README.md#the-891-diagrams-by-group) of the front page comes from
[four-loops.json](campaign/four-loops.json). After a change there, run `python3 scripts/update_hq.py`; `--check` compares both pages
with the ledgers. It does not verify Lean proofs.

## What the campaign must connect

| Part | Deliverable |
| --- | --- |
| Sources and specification | A fixed calculation, conventions, and exact source-facing Lean declarations |
| QED algebra and amplitudes | Verified diagram generation, fermionic signs, Dirac algebra, and amplitude transformations |
| Renormalization and analysis | A precise prescription, justified subtractions and integral manipulations, and regulator limits |
| Magnetic observable | The connection between the vertex form factor $F_2(0)$ and the magnetic moment |
| Numerical certification | Checkable certificates for integral enclosures, including rounding and integration errors |
| Experimental comparison | Sourced inputs, propagated uncertainties, and explicit treatment of omitted contributions |

These are parts of one calculation. A loop order counts as done only when the
chain from the defined perturbative QED model to the magnetic form factor is
proved. Checking an integral supplied at the end of a derivation is useful, but
does not complete that chain. The first five parts are in place through three loops, with
the limits stated [on the front page](../README.md#what-is-proved-and-what-is-not). At four loops the chain reaches the magnetic form factor $F_2(0)$ and $g$ for the electron alone. The experimental comparison has not started.

## Frozen statements

The exact Lean statements are fixed stage by stage: those of the one-loop
result are approved and frozen; for two loops, the model is approved and frozen, and the
target constant, the one-loop Ward identity and the headline statement are approved and
frozen (decisions D-39 to D-41, approved in D-43); for three loops, the graded counterterm model and
the statements of all five groups, of the total, and of the muon and tau terms are approved and
frozen (D-53, D-57, D-59, D-63, D-64, D-72); for four loops, the statements of the groups I(a), I(b),
II(a) and II(c), and the definition of the complete goal (D-77); and the statement of $g$ through two
loops (D-88) and through three loops (D-91, and D-93 with the muon and the tau) from the LSZ amplitude. All frozen theorems are proved.
The three final four-loop statements (478 diagrams, all 518 diagrams of group V and the Pauli sum of all 891 diagrams)
have a separate [seal](../certificates/group-v-478/sealed-theorems.json) that the author approved (D-106).
The individual theorems of groups I(c), I(d), II(b), III and IV and the theorem about $g$ through four loops await separate approval.

### Four-loop seal

The seal fixes the three propositions, their published theorem texts, release checksums and versions of Lean and its dependencies. The [list](../certificates/group-v-478/definitions.json) contains 124 declarations reached through types and definition bodies. It refers to 88 frozen anchors and records the texts and scopes of 36 other declarations. Ordinary comments, independent new theorems and unrelated definitions remain free.

The source check works without archives. It verifies installed release members and dependency revisions and compares possible changes to notation, instances and names in imported sources with the approved Git revision (keep this revision in the clone). Changes flagged by this comparison can be checked with `--proof`. The reader is lexical: generated names, macros, unusual layouts and other changes to elaboration can escape it. It cannot establish whether proofs compile or which axioms they use.

With a verified build, Lean checks the theorem types, defining modules and axioms, and compares the names, kinds, modules, types and values of the reached definitions. The initial expression fingerprints come from the isolated declarations, with generated proof names and binder spelling ignored and proof types retained. A different but equivalent elaboration can require review. The comparison of the theorems has been run on the full build of 2026-12-30. The comparison of the definitions has been run only on the isolated declarations, so the first run of `--proof` on a full build may show harmless differences that need review. The check uses the installed compiled files: the build record must tie them to the checked sources, dependencies and toolchain. The check trusts the Lean executable, its imported code and the operating environment.

Keep the author's approved checker and manifest SHA-256 values outside the repository. Verify the checker before executing it, and supply the retained manifest hash (the variables below hold these two values):

```sh
printf '%s  %s\n' "$APPROVED_CHECKER_SHA256" scripts/check_sealed_478.py | sha256sum -c - &&
  python3 scripts/check_sealed_478.py --expected-manifest-sha256 "$APPROVED_MANIFEST_SHA256"
```

Add `--proof` after a verified build. A checksum in the checker alone cannot authenticate simultaneous changes to the checker and manifest. The seal cannot establish physical validity or convergence of the perturbation series.

**Scope of the two- and three-loop headlines.** These theorems are statements about the
one-particle-irreducible electron–photon vertex at orders $e^5$ and $e^7$, with the counterterms of
lower order fixed by the on-shell and charge conditions. Its magnetic form factor $F_2$ tends to
$e^4A_1^{(4)}/(16\pi^4)$ and $e^6A_1^{(6)}/(64\pi^6)$, in the stated order of regulator limits. The
electric form factor $F_1$ is not covered. At one loop the headline goes further, to the $g$-factor itself, through
the model's own amplitude for an electron in an external field (the LSZ amplitude). At two loops $g$ is proved
through order $e^4$ from the same amplitude, including heavy leptons (decisions D-57 and D-88). At three loops
$g$ is proved through order $e^6$ from the same amplitude, for the electron alone (decision D-91) and with the muon and
the tau or any number of other heavier leptons (decision D-93). At four loops the theorem covers $F_2(0)$ for the electron
alone, with the limits in the same order. The [separate theorem](../certificates/group-v-478/GFactor.lean) gives $g$ through order $e^8$ (D-105).

## Standards for a result

We distinguish exact perturbative coefficients, certified numerical enclosures,
analytic bounds for omitted terms, and comparison with experimental data.
Agreement at a finite perturbative order does not supply a remainder bound.
Statistical error bars are recorded with their statistical assumptions; they are
not presented as deterministic enclosures.

Physical postulates and deliberately retained external inputs must be visible.
Proof steps must be proved rather than placed inside a model assumption.
Completed formal results require source review, a build at the recorded revision,
and an axiom audit. Empirical accuracy is always attached to a specified
observable, input dataset, and uncertainty budget.

## Repository map

| Path | Role |
| --- | --- |
| [README.md](../README.md) | The front page: results, precision, how to check them |
| [docs/DEVELOPMENT.md](DEVELOPMENT.md) | This guide |
| [docs/THE-COMPUTATION.md](THE-COMPUTATION.md) | The computation for non-specialists: what $a_e$ is, its history, each loop order, precision against experiment, references |
| [docs/WHAT-IS-PROVED.md](WHAT-IS-PROVED.md) | What a proved QED calculation certifies, from model and rules to experimental comparison |
| [docs/PROJECT-OUTLINE.md](PROJECT-OUTLINE.md) | Scientific and implementation outline |
| [docs/ORCHESTRATOR-LAUNCH.md](ORCHESTRATOR-LAUNCH.md) | The launch prompt of the one-loop stage, kept as a record; its rules on review gates still apply |
| [docs/SOURCES.md](SOURCES.md) | Pinned primary, secondary, and background sources, with hashes and coverage |
| [docs/CONVENTIONS.md](CONVENTIONS.md) | Metric, units, Dirac algebra, spinors, Feynman rules, form factors, and the mostly-minus dictionary |
| [docs/REGULARIZATION.md](REGULARIZATION.md) | Regulator comparison and choice, the Minkowski-integral prescription, renormalization, and order of limits |
| [docs/ONE-LOOP-DERIVATION.md](ONE-LOOP-DERIVATION.md) | Source-linked derivation from the interaction to the magnetic moment, with numbered proof obligations |
| [docs/TWO-LOOP-DERIVATION.md](TWO-LOOP-DERIVATION.md) | The two-loop derivation: enumeration, divergences, route, exact evaluation, and numbered proof obligations for the fourth-order coefficient |
| [docs/TWO-LOOP-ENUMERATION.md](TWO-LOOP-ENUMERATION.md), [docs/TWO-LOOP-UNITS.md](TWO-LOOP-UNITS.md) | The two-loop diagrams and their combinatorics; the exact value of each two-loop unit |
| [docs/HIGHER-LOOP-PLAN.md](HIGHER-LOOP-PLAN.md) | The plan of 2026-11-18 from which the three-loop work started: families of diagrams, the vacuum-polarization chains and the mass-dependent two-loop term |
| [docs/MATHLIB-INVENTORY.md](MATHLIB-INVENTORY.md) | What Mathlib `v4.35.0` provides and what the pilot must build |
| [docs/campaign/STATUS.md](campaign/STATUS.md) | Current state, validation, and next work |
| [HD6-AUDIT.md](campaign/HD6-AUDIT.md), [HE6-AUDIT.md](campaign/HE6-AUDIT.md), [MASS3-AUDIT.md](campaign/MASS3-AUDIT.md), [MASS3-TOTAL-AUDIT.md](campaign/MASS3-TOTAL-AUDIT.md) | Audits of the three-loop results: light-by-light set, set without fermion loops and electron total, muon and tau limit theorem, muon and tau numerical total |
| [FOUR-LOOP-GROUPS.md](campaign/FOUR-LOOP-GROUPS.md) | The four-loop groups one by one: all proved digits, theorems, methods |
| Audits of the four-loop groups | [first 55 diagrams](campaign/FOUR55-AUDIT.md); [I(c), I(d), III, IV(a)](campaign/FOUR-GROUPS-AUDIT.md); decimals of [I(d)](campaign/FOUR-ID-DECIMALS-AUDIT.md), [II(b)](campaign/FOUR-IIB-AUDIT.md), [III](campaign/FOUR-III-DECIMALS-AUDIT.md), [IV(a)](campaign/FOUR-IVA-DECIMALS-AUDIT.md), [IV(b)](campaign/FOUR-IVB-DECIMALS-AUDIT.md), [IV(c)](campaign/FOUR-IVC-DECIMALS-AUDIT.md), [IV(d)](campaign/FOUR-IVD-DECIMALS-AUDIT.md); exact formulas of [IV(b), IV(c)](campaign/FOUR-IVBC-AUDIT.md) and [IV(d)](campaign/FOUR-IVD-AUDIT.md); group V: [set 3](campaign/FOUR-V-SET3-AUDIT.md), [the other 478 diagrams](campaign/FOUR-V-478.md), [general theorems](campaign/FOUR-V-GENERAL.md) |
| [docs/campaign/DECISIONS.md](campaign/DECISIONS.md) | Decisions, author rulings, and pending questions |
| [docs/ERRATA-AND-DEVIATIONS.md](ERRATA-AND-DEVIATIONS.md) | Errors found in the sources and how the formal route departs from them |
| [docs/campaign/FINDINGS.md](campaign/FINDINGS.md) | Source errata, gaps, and deviations with evidence |
| [docs/campaign/progress.json](campaign/progress.json) | Milestones, statuses, and completion evidence |
| [docs/campaign/four-loops.json](campaign/four-loops.json) | The 13 groups of four-loop diagrams and their proved contributions |
| [sources/manifest.json](../sources/manifest.json) | URLs, sizes, SHA-256 hashes, and licenses of pinned sources (bytes not committed) |
| [lakefile.lean](../lakefile.lean), [lean-toolchain](../lean-toolchain), [QED.lean](../QED.lean) | Lean package `qed`, pinned to Lean and Mathlib `v4.35.0` |
| [QED/Frozen/](../QED/Frozen) | Author-approved frozen declarations and their [manifest](../QED/Frozen/manifest.json); immutable, checked by the frozen-anchor guard |
| [QED/Textbook/](../QED/Textbook) | Theorems beside the four-loop theorem: loop integrals over imaginary energies, residue one of the electron, transverse vacuum polarization (decision D-102); counterterms and $Z_1=Z_2$ at every order, and $g$ through four loops (decision D-104). The [guide to the definitions](definitions/README.md) uses them |
| [QED/Provider/](../QED/Provider) | Proof providers for frozen theorem goals; quarantined until the goal is sealed |
| [QED/OneLoop/](../QED/OneLoop), [QED/Wick/](../QED/Wick), [QED/WickModel/](../QED/WickModel) | Proved helper modules: the one-loop vertex, form factors and magnetic moments; the order-e³ Wick expansion; the general model with regulator fermions, the self-energy and vacuum polarization, the LSZ amplitude, and the headline assembly |
| [QED/TwoLoop/](../QED/TwoLoop), [QED/LeptonProof/](../QED/LeptonProof) | Two loops: the vertex of order $e^5$, its units and their exact values; the muon and tau terms |
| [QED/GradedProof/](../QED/GradedProof) | The model with counterterms graded by order, used from the two-loop LSZ amplitude on |
| [QED/Chain/](../QED/Chain), [QED/ThreeLoopD/](../QED/ThreeLoopD), [QED/ThreeLoopE/](../QED/ThreeLoopE) | Three loops: values of the vacuum-polarization sets, and the reductions and master integrals of the light-by-light set (d) and of the set without fermion loops (e) |
| [QED/ChainProof/](../QED/ChainProof), [QED/TotalProof/](../QED/TotalProof) | Three loops: the links from the model to these values, set by set, and the assembly of the total |
| [QED/FourLoop/](../QED/FourLoop) | Four loops: the list of all diagrams, the regulated limits and the numbers of all groups and of their sum, the exact formulas of IV(b), IV(c) and IV(d); the generated tables of the first 55 diagrams come from [scripts/numerics/four_loop/](../scripts/numerics/four_loop), and generators for the data of I(c), I(d), II(b) and III are in [scripts/numerics/four_loop_decimals/](../scripts/numerics/four_loop_decimals) |
| [QED/DimReg/](../QED/DimReg), [QED/Polylog/](../QED/Polylog) | Tools: parametric integrals in $d$ dimensions, and polylogarithms with certified enclosures |
| [QED/Numerics/](../QED/Numerics), [certificates/](../certificates) | Certified numerics: integer interval arithmetic, the box-partition quadrature checker with its soundness theorem, the Pauli form-factor certificates, and their provenance and replay |
| [QEDChallenge.lean](../QEDChallenge.lean), [QEDSolution.lean](../QEDSolution.lean), [comparator.json](../comparator.json) | Comparator challenge: a Mathlib-only statement of the headline theorem and its proof from the library |
| [QEDChallengeTwoLoop.lean](../QEDChallengeTwoLoop.lean), [QEDSolutionTwoLoop.lean](../QEDSolutionTwoLoop.lean), [challenges/two-loop/comparator.json](../challenges/two-loop/comparator.json) | Two-loop Comparator challenge: the two-loop headline, the integrability of every term and the enclosure of A₁⁽⁴⁾, stated over Mathlib only, with their proofs from the library |
| [QED/Integration/](../QED/Integration) | Proved analysis: the loop-energy integrals by analytic continuation to the slit plane, which replaces Wick rotation (`EnergyIntegral.lean`) |
| [QED/Algebra/](../QED/Algebra) | Proved infrastructure: the mostly-plus Minkowski form (`Minkowski.lean`), the Weyl Dirac matrices (`Dirac.lean`), gamma-matrix products and the Gordon identity (`Gordon.lean`), the contraction identities (`Contraction.lean`), and on-shell spinors (`Spinor.lean`) |
| [scripts/update_hq.py](../scripts/update_hq.py) | Render or check the generated tables of the front page and of this guide |
| [certificates/group-v-478/](../certificates/group-v-478) | The final theorems of group V and of the four-loop sum as text, and the checksums of the archives with the generated proof files |
| [scripts/fetch_478.py](../scripts/fetch_478.py) | Fetch, verify and unpack the proof files of the 478 diagrams of group V |
| [scripts/check_group_v_478.py](../scripts/check_group_v_478.py) | Check that the files in Git need no archived file and that the shown theorems are the archived ones |
| [scripts/check_sealed_478.py](../scripts/check_sealed_478.py) | Check the three four-loop statements and their source seal |
| [scripts/fetch_sources.py](../scripts/fetch_sources.py) | Fetch and verify the pinned source bytes |
| [scripts/check_frozen_anchors.py](../scripts/check_frozen_anchors.py) | Frozen-anchor guard (from the lean-orchestrator skill; accepts `sorry` only in the Comparator Challenge; every Lean file under `QED/Frozen` must be in the manifest, and no other file may declare a frozen name) |
| [scripts/frozen_abi.py](../scripts/frozen_abi.py) | Recompute and check elaborated ABI hashes of frozen exports |
| [scripts/numerics/](../scripts/numerics) | Numerical checks (not proofs) and the generators of some Lean files and certificates, with a README in most folders |
| [scripts/numerics/four_loop_tables/](../scripts/numerics/four_loop_tables) | Fast solver for the largest four-loop relation table, with an example and independent numerical checks |
| [AGENTS.md](../AGENTS.md) | Scope, integrity rules, and shared-machine conventions |
| [LICENSE](../LICENSE) | Apache License, Version 2.0 |

## Build and validation

```bash
lake build                                  # every module under QED/; reuses cached Mathlib
python3 scripts/update_hq.py --check        # HQ consistency (not a proof check)
python3 scripts/fetch_sources.py            # verify pinned source bytes
python3 scripts/numerics/one_loop_sanity.py # numerical sanity checks (not proofs)
python3 scripts/check_frozen_anchors.py --root . --manifest QED/Frozen/manifest.json
python3 scripts/frozen_abi.py --check        # elaborated ABI hashes of frozen exports
python3 scripts/check_sealed_478.py          # three final four-loop statements
```

`lake build` should print no `sorry` warning. The frozen-anchor guard fails on any `sorry`
not registered as a `DRAFT_SORRY` body, on any change to frozen bytes, on a sealed
body other than `by exact <provider export>`, and on any import of a draft anchor or
its provider outside the allowlist. No `DRAFT_SORRY` body is registered at present: every frozen theorem is sealed,
including the headlines of the sets (a) to (e), of the three-loop total and of the total with muon and tau (HMμτ) (decision D-74), the two-loop headline with heavy leptons (HM₂)
(decision D-51), the two-loop headline theorem (decisions D-41, D-43, D-46) and its companion (HV₀),
that every term of the vertex of order $e^5$ is a genuine integral (decision D-45).

In a checkout without the archives, `lake build` compiles everything except the 478 diagrams of group V outside set 3 ([how to compile those](../README.md#checking-all-four-loops-yourself)).
It also compiles set 3 of group V, whose files are nearly all stored numbers. They need about 17.6 hours of processor time
(measured on a shared machine). With 16 GB of memory one file can be compiled at a time (tested for the largest file):
`LEAN_NUM_THREADS=1 lake build`. A plain `lake build` compiles several files at once and can then need several times as much memory.
The merge of set 3 adds 0.88 GB to a download of the repository, and a fresh clone has 3.85 GB with all files.

A file that uses the theorem of set 3 should begin with `module`: its import then takes about 4 s and 2.5 GB of memory. An ordinary file loads all
stored numbers, about 17 s and 15.3 GB (measured on a shared machine, mapped files included).

To build without set 3, name the modules outside the folder of group V (`lake build QED` would build set 3 too). About 150 of the new general files are still built, because they lie in other folders or are imported from there:

```bash
lake build $(git ls-files QED.lean 'QED/*.lean' | grep -v '^QED/FourLoop/GroupV/' | sed 's/\.lean$//; s#/#.#g; s/^/+/')
```

Every regular `.lean` file must be a Lean module. Landings run the
`lean-project-architecture` skill's `check_lean_modules.py --root .`. On this
shared machine, use niced, focused builds, and never `lake clean`. The Mathlib
dependency tree must come from the cache or a local copy, never a rebuild; see
decision D-3 in the [decision log](campaign/DECISIONS.md).

### Notes on compiling the 478 diagrams of group V

The [front page](../README.md#checking-all-four-loops-yourself) has the commands. After a verified build of the full release, run
`LEAN_NUM_THREADS=1 python3 scripts/check_sealed_478.py --proof` and keep its result with the record of the build. This combined run has not been made on a full build yet.

- **Memory.** With `lake build` the largest file needed 44.4 GiB of its own memory (51.6 GiB resident, one run). Our build compiled the largest files with
  `Elab.async=false`, which switches off parallel work inside a file; the largest then needed 22.0 GiB.
- **Lake's setup files.** Lake writes a file `*.setup.json` for every module below `.lake/build/ir`; it needs each one only while that module is compiled.
- **Archives.** `fetch_478.py` works part by part and deletes the archives of a part when its files are installed (`--keep-archives` keeps them).

The project's own files are licensed under the Apache License, Version 2.0 (D-10).
