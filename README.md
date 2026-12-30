# QED-dev — campaign HQ

**Verified calculations in quantum electrodynamics, aimed at predictions that can
be compared with experiment.** We are building a Lean 4 + Mathlib development
around the electron's anomalous magnetic moment, $a_e=(g_e-2)/2$: from the QED
rules, through renormalized amplitudes, to certified numerical results and an
explicit uncertainty budget.

**One, two, three and four loops are finished.** Lean proves the coefficients of
$\alpha/\pi$, $(\alpha/\pi)^2$, $(\alpha/\pi)^3$ and $(\alpha/\pi)^4$ from the rules of QED, at [four loops](#four-loops)
for the electron alone, without the tiny muon and tau terms. Four loops fix the
first 8 digits of $a_e$, or 11 digits of $g/2$ ([what each loop adds](#how-much-precision-does-each-loop-add)).
The long-range goal is a verified five-loop prediction.

[The computation](docs/THE-COMPUTATION.md) explains, for non-specialists, what
$a_e$ is, why each loop order is harder, and how far the verification has come.

**Where things stand.**

- **One loop: done.** Starting from the rules of QED with the standard (on-shell)
  mass and charge conditions, Lean proves Schwinger's result: the electron's
  $g$-factor is $2(1+\alpha/2\pi)$ at this order.
- **Two loops: done.** Lean proves the exact two-loop coefficient,
  $\frac{197}{144}+\frac{\pi^2}{12}-\frac{\pi^2}{2}\ln2+\frac34\zeta(3)=-0.328478965\ldots$
  (Petermann and Sommerfield, 1957), and the
  smaller contributions from muon and tau loops.
- **Three loops: done.** [Levine and Wright (1971)](https://doi.org/10.1103/PhysRevLett.26.1351)
  gave the first numerical estimate of the mass-independent coefficient, $1.49(20)$, by combining
  their calculation of the 50 diagrams without electron loops with earlier results for the other 22.
  [Cvitanović and Kinoshita (1974)](https://doi.org/10.1103/PhysRevD.10.4007) obtained $1.195(26)$.
  Lean proves the exact coefficient $A_1^{(6)}=1.181241456\ldots$ in the closed form of
  [Laporta and Remiddi (1996)](https://arxiv.org/abs/hep-ph/9602417).
  With the smaller muon and tau contributions, Lean proves that the
  three-loop coefficient lies between $1.181233$ and $1.181235$ at the measured mass ratios. This is
  narrow enough to see the effect of the muon, but not that of the tau.
  The electron coefficient sums 72 Feynman diagrams in five groups: the two-loop
  vacuum-polarization insertion (3 diagrams), the chain of two one-loop bubbles (1 diagram), the
  vacuum-polarization insertion in the two-loop vertex (12 diagrams), the light-by-light diagrams
  (6 diagrams) and the diagrams without fermion loops (50 diagrams).
- **Four loops: the coefficient from all 891 diagrams is proved.** [Kinoshita and Lindquist (1981)](https://doi.org/10.1103/PhysRevLett.47.1573)
  first estimated the sum of the 891 mass-independent diagrams numerically as $-0.8(2.5)$.
  [Laporta (2017)](https://arxiv.org/abs/1704.06996) computed it to 1100 digits.
  Lean proves that the coefficient of $(\alpha/\pi)^4$ exists, is unique and equals

  <p align="center">$-1.91224576492644557415264716743983$</p>

  with an error below $10^{-31}$, matching Laporta to this accuracy ([theorem](certificates/group-v-478/theorems/WholeSumFinal.lean)).
  Most of the proof files for the four-loop diagrams are too large for Git. They are being uploaded as
  [archives](docs/campaign/FOUR-V-478.md) and are not public yet
  ([what was involved](#four-loops) ·
  [the diagrams by group](#the-891-diagrams-by-group) ·
  [checking it yourself](#checking-all-four-loops-yourself)).

Every theorem is checked by Lean's kernel using only Lean's standard axioms.
The one- and two-loop main results were also re-checked by two independent
proof checkers (con-ron and nanoda), and the three-loop results, with the muon and tau,
and the four-loop result for the first 55 diagrams by one (nanoda; not yet for the later groups). AI agents audited the three-loop results
([electron](docs/campaign/HE6-AUDIT.md),
[muon and tau](docs/campaign/MASS3-TOTAL-AUDIT.md)); they have not been refereed by
people. [The computation](docs/THE-COMPUTATION.md) explains these results in more detail; the
[campaign status](docs/campaign/STATUS.md) has the working detail.

**Start here:** [What does "proved" mean?](docs/WHAT-IS-PROVED.md) ·
[Project outline](docs/PROJECT-OUTLINE.md) ·
[Campaign status](docs/campaign/STATUS.md) · [Immediate next steps](#next-steps) ·
[Progress data](docs/campaign/progress.json) · [Working rules](AGENTS.md)

## How much precision does each loop add?

**Each loop adds roughly two correct digits. Four loops give the first 8 digits of $a_e$, which are the first 11
digits of $g/2$.** The digits in bold agree with the measurement.

| Theory through | $a_e$ | $g/2$ | Distance from the measurement | Correct digits of $a_e$ |
| --- | --- | --- | ---: | ---: |
| 1 loop | **0.0011**6140973210 | **1.0011**6140973210 | 1.8 × 10⁻⁶ | 2.8 |
| 2 loops | **0.0011596**3742985 | **1.0011596**3742985 | 1.5 × 10⁻⁸ | 4.9 |
| 3 loops | **0.001159652**23396 | **1.001159652**23396 | 5.3 × 10⁻¹¹ | 7.3 |
| 4 loops | **0.0011596521**7829 | **1.0011596521**7829 | 2.3 × 10⁻¹² | 8.7 |
| **Measured (2023)** | **0.00115965218059**(13) | **1.00115965218059**(13) | | |

The coefficients for one, two, three and four loops are proved in Lean. The rows for two and three loops include the muon and tau terms;
at four loops these would change only the last digit shown ($2.7\times10^{-14}$). Most of the distance that is left after four loops
is not in the four-loop term: it is the hadronic term ($1.7\times10^{-12}$, from quarks) and the
five-loop term (about $0.4\times10^{-12}$). At that level the value of $\alpha$ matters too: the values of
$a_e$ from the two best measurements of $\alpha$ differ by $1.4\times10^{-12}$.

The next table compares four loops with the experiments. The digits in parentheses are the uncertainty of the last
digits. The last column divides the error of the four-loop theory, $2.3\times10^{-12}$, by the uncertainty of the experiment:
below 1, the theory is more precise than the measurement.

| Year | Experiment | Measured $g/2$ | Four-loop error ÷ uncertainty |
| ---: | --- | :--- | ---: |
| 1948 | Kusch, Foley | 1.00119(5) | 0.00000005 |
| 1961 | Schupp, Pidd, Crane | 1.0011609(24) | 0.000001 |
| 1963 | Wilkinson, Crane | 1.001159622(27) | 0.00009 |
| 1971 | Wesley, Rich | 1.0011596577(35) | 0.0007 |
| 1977 | Van Dyck, Schwinberg, Dehmelt | 1.001159652410(200) | 0.01 |
| 1981 | Schwinberg, Van Dyck, Dehmelt (positron) | 1.001159652222(50) | 0.05 |
| 1987 | Van Dyck, Schwinberg, Dehmelt | 1.0011596521884(43) | 0.5 |
| 2006 | Odom, Hanneke, D'Urso, Gabrielse | 1.00115965218085(76) | 3 |
| 2008 | Hanneke, Fogwell, Gabrielse | 1.00115965218073(28) | 8 |
| 2023 | Fan, Myers, Sukra, Gabrielse | 1.00115965218059(13) | 18 |
| | **Theory through four loops** | **1.00115965217829** | |

Four loops are enough for every measurement up to 1987. Today's measurement is about 18 times more precise than
four-loop theory. To catch up, one needs the five-loop and hadronic terms, not a better four-loop number: the proved error of
the four-loop coefficient changes $a_e$ by less than $10^{-41}$.

Many of these papers report $a_e$; the table shows $g/2=1+a_e$. The figures use the CODATA 2022 value of $\alpha$, and this comparison
is ordinary arithmetic, not yet a Lean theorem. [The computation](docs/THE-COMPUTATION.md#theory-against-75-years-of-experiments)
has the sources and the details.

## Four loops

At four loops, the part of $a_e$ that does not depend on lepton masses is a sum of **891 Feynman
diagrams**. Lean proves its coefficient, which multiplies $(\alpha/\pi)^4$, with an error below $10^{-31}$:

$$A_1^{(8)}=-1.91224576492644557415264716743983$$

[Kinoshita and Lindquist (1981)](https://doi.org/10.1103/PhysRevLett.47.1573) published the first
numerical estimate, $-0.8(2.5)$. [Aoyama, Hayakawa, Kinoshita and Nio (2015)](https://arxiv.org/abs/1412.8284)
obtained $-1.91298(84)$ by numerical integration. [Laporta (2017)](https://arxiv.org/abs/1704.06996)
computed the coefficient to 1100 digits and fitted a semi-analytic expression, completing what he calls a
twenty-year effort.

**How Laporta did it.** Not by hand: the main part of the calculation ran on a computing cluster and a
supercomputer in Zurich.

1. **Reduction.** Computer algebra rewrites the 891 diagrams in terms of only **334 basic integrals**,
   called master integrals. It does this by solving very large systems of exact linear equations between
   Feynman integrals. This method is now standard and is known as the Laporta algorithm.
2. **Evaluation.** The master integrals are not integrated directly. They are computed from difference and
   differential equations, to as many as 9600 digits.
3. **Recognition.** With that many digits, a search program (PSLQ) finds exact formulas that fit the
   numbers. Such formulas are extremely well tested, but they are fits, not proofs. Six constants had no
   known formula when the paper appeared.

For the story behind the method, see Charlie Wood's article in Quanta Magazine,
[The Algorithm That Lets Particle Physicists Count Higher Than Two](https://www.quantamagazine.org/the-algorithm-that-lets-particle-physicists-count-higher-than-two-20211122/)
(2021).

**What Lean proves.** Starting from the rules of QED, as at one, two and three loops, Lean proves that the
coefficient exists, is unique and equals the number above up to the stated error. Laporta's result was a guide and a comparison, never an assumption.
The proof follows the same steps in its own way:

- **The reduction is checked, not trusted.** Finding the linear equations between the integrals was done outside Lean. Lean checks the
  ones that are used, from stored certificates.
- **The basic integrals get proved error bounds.** Lean proves differential equations for them and follows approximate
  solutions with exact integer arithmetic.
- **Everything is connected to our model.** Calculations of this kind use dimensional regularization. Our Lean model uses
  heavy regulator particles instead. Where the proof uses dimensional regularization, Lean proves that it gives the number of our model.

The theorem is about the magnetic form factor $F_2(0)$, for the electron alone. Two things are not proved at four loops: the terms with muon and tau
loops, and the last step from $F_2(0)$ to $g$ for an electron in an external field, which is proved through three loops.

All files have been compiled once and [checked](docs/campaign/FOUR-V-478.md#the-build-and-its-checks). A second compile of all files, from an empty folder, is running.

### The 891 diagrams by group

The diagrams fall into 13 groups, according to where closed electron loops appear in them. Each number is proved and links to its
theorem, which has many more digits.

<!-- HQ:fourloops:start -->
| Group | What the diagrams look like | Diagrams | Proved contribution |
| --- | --- | ---: | ---: |
| **I(a)** | One-loop vertex; three separate electron loops on its photon | 1 | [0.0008768659](QED/Frozen/FourLoop/A1EightSetIaBounds.lean) |
| **I(b)** | One-loop vertex; on its photon a plain electron loop and one with a photon inside it | 6 | [0.0153252829](QED/Frozen/FourLoop/A1EightSetIbBounds.lean) |
| **I(c)** | One-loop vertex; an electron loop whose inner photon carries another loop | 3 | [0.0111309140](QED/FourLoop/SetOneC/Decimals.lean) |
| **I(d)** | One-loop vertex; one electron loop with two photons inside it | 15 | [0.0495132026](QED/FourLoop/SetOneD/Decimals.lean) |
| **II(a)** | Two-loop vertex; on one photon an electron loop with a photon inside it | 36 | [−0.4204822625](QED/Frozen/FourLoop/A1EightSetIIaBounds.lean) |
| **II(b)** | Two-loop vertex; one electron loop on each of its two photons | 6 | [−0.0276752277](QED/FourLoop/SetTwoB/TwinDecimals.lean) |
| **II(c)** | Two-loop vertex; two electron loops on the same photon | 12 | [−0.0734521535](QED/Frozen/FourLoop/A1EightSetIIcBounds.lean) |
| **III** | Three-loop vertex without electron loops; one electron loop on one photon | 150 | [1.4176872207](QED/FourLoop/SetThree/Decimals.lean) |
| **IV(a)** | Light-by-light; an electron loop on one of the photons | 18 | [0.5988420720](QED/FourLoop/LoopA/NumA/Decimals.lean) |
| **IV(b)** | Light-by-light; an extra photon inside the closed loop | 60 | [0.8222844858](QED/FourLoop/LoopB/NumB/Decimals.lean) |
| **IV(c)** | Light-by-light; an extra photon on the electron's own line | 48 | [−1.1388228765](QED/FourLoop/LoopC/NumC/Decimals.lean) |
| **IV(d)** | Light-by-light, with the external field on the electron's own line instead of on the closed loop | 18 | [−0.9906072609](QED/FourLoop/LoopD/NumD/Decimals.lean) |
| **V** | No electron loops at all: four photons on one electron line | 518 | [−2.1768660277](certificates/group-v-478/theorems/FinalGroupV.lean) |
| **Sum** | | **891** | **[−1.9122457649](certificates/group-v-478/theorems/WholeSumFinal.lean)** |
<!-- HQ:fourloops:end -->

The [record of the groups](docs/campaign/FOUR-LOOP-GROUPS.md) has all the digits, the method and the audit for each group, and explains what makes a group easy or
hard. Group V was the hardest: without electron loops, all four photons are attached to one electron line in 74 basic patterns with
overlapping infinities.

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
| [Four loops](#the-891-diagrams-by-group), electron alone | Complete: 891 of 891 diagrams (second compile from an empty folder running) |
| Experimental comparison | Planned |

**Tracked Lean source files:** 16312. **Total lines of Lean code:** 5,195,184.
<!-- HQ:progress:end -->

This table comes from the [progress ledger](docs/campaign/progress.json), and the [four-loop table](#the-891-diagrams-by-group) from
[four-loops.json](docs/campaign/four-loops.json). After a change there, run `python3 scripts/update_hq.py`; `--check` compares this page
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
the limits stated [below](#scientific-targets). At four loops the chain reaches the magnetic form factor $F_2(0)$,
but not yet $g$. The experimental comparison has not started.

## Scientific targets

1. **One loop (done):** derive the magnetic form factor and prove its first QED
   coefficient, including the connection to the measured observable.
2. **Two loops (done):** prove the complete contribution, including counterterms,
   cancellations, and the muon and tau terms.
3. **Three loops (done):** prove the complete electron coefficient exactly, and bounds
   for the total with the muon and tau.
4. **Four loops (done for the electron alone):** prove an explicit interval for the coefficient. Open: the muon
   and tau terms, and the step from $F_2(0)$ to $g$.
5. **Five loops (planned):** prove an explicit interval for the coefficient.
6. **Prediction (planned):** assemble certified coefficient bounds with independent physical
   inputs and the required non-QED contributions to support an experimental test.

The [outline](docs/PROJECT-OUTLINE.md) gives the scope, stages, proposed module
areas, completion criteria, and initial sources. These are planning targets, not Lean
declarations. The exact Lean statements are fixed stage by stage: those of the one-loop
result are approved and frozen; for two loops, the model is approved and frozen, and the
target constant, the one-loop Ward identity and the headline statement are approved and
frozen (decisions D-39 to D-41, approved in D-43); for three loops, the graded counterterm model and
the statements of all five groups, of the total, and of the muon and tau terms are approved and
frozen (D-53, D-57, D-59, D-63, D-64, D-72); for four loops, the statements of the groups I(a), I(b),
II(a) and II(c), and the definition of the complete goal (D-77); and the statement of $g$ through two
loops (D-88) and through three loops (D-91, and D-93 with the muon and the tau) from the LSZ amplitude. All frozen theorems are proved. The
theorem for the sum of all 891 diagrams uses the frozen definition of the complete four-loop goal; this theorem and those of the
groups I(c), I(d), II(b), III, IV and V are not frozen yet.

**Scope of the two- and three-loop headlines.** These theorems are statements about the
one-particle-irreducible electron–photon vertex at orders $e^5$ and $e^7$, with the counterterms of
lower order fixed by the on-shell and charge conditions. Its magnetic form factor $F_2$ tends to
$e^4A_1^{(4)}/(16\pi^4)$ and $e^6A_1^{(6)}/(64\pi^6)$, in the stated order of regulator limits. The
electric form factor $F_1$ is not covered. At one loop the headline goes further, to the $g$-factor itself, through
the model's own amplitude for an electron in an external field (the LSZ amplitude). At two loops $g$ is proved
through order $e^4$ from the same amplitude, including heavy leptons (decisions D-57 and D-88). At three loops
$g$ is proved through order $e^6$ from the same amplitude, for the electron alone (decision D-91) and with the muon and
the tau or any number of other heavier leptons (decision D-93). At four loops the theorem covers $F_2(0)$ for the electron
alone, with the limits in the same order; the value of $g$ through order $e^8$ is not proved.

## What a result certifies

The reader-facing guide [What does it mean to prove a QED calculation?](docs/WHAT-IS-PROVED.md)
explains the model, computational rules, and the meaning of each kind of claim.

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

## Errata and deviations

Checking the calculation formally turned up five misprints in the primary
source. The most visible are a sign in the denominator of the Pauli form
factor (63.21) and a reversed wave-packet width condition on p. 383; the
formal definitions use the corrected forms. The formal route also departs
deliberately from the source in a few places: Pauli–Villars regularization
with energy-first loop integrals instead of dimensional regularization,
including regulator fermions for the closed fermion loop of the vacuum
polarization; an external photon treated as a background field, whose leg
keeps the vacuum-polarization insertion; and two magnetic-moment definitions
proved equivalent instead of an asserted quantum action. Each item is
documented with its evidence in
[ERRATA-AND-DEVIATIONS.md](docs/ERRATA-AND-DEVIATIONS.md).

## Next steps

- **Now.** The second compile of all files, from an empty folder, is running. After it, the three final theorems (the 478 diagrams,
  group V, the sum of all 891 diagrams) are frozen. Most of the proof files are being uploaded.
- **Still open at four loops.** The muon and tau terms (about $2.7\times10^{-14}$ in $a_e$), and the step from $F_2(0)$ to $g$.
- **Later.** Five loops and a comparison with the measured value of $a_e$; see the
  [outline](docs/PROJECT-OUTLINE.md#4-campaign-phases).

## Repository map

| Path | Role |
| --- | --- |
| [README.md](README.md) | Campaign HQ: purpose, current state, progress, and next actions |
| [docs/THE-COMPUTATION.md](docs/THE-COMPUTATION.md) | The computation for non-specialists: what $a_e$ is, its history, each loop order, precision against experiment, references |
| [docs/WHAT-IS-PROVED.md](docs/WHAT-IS-PROVED.md) | What a proved QED calculation certifies, from model and rules to experimental comparison |
| [docs/PROJECT-OUTLINE.md](docs/PROJECT-OUTLINE.md) | Scientific and implementation outline |
| [docs/ORCHESTRATOR-LAUNCH.md](docs/ORCHESTRATOR-LAUNCH.md) | The launch prompt of the one-loop stage, kept as a record; its rules on review gates still apply |
| [docs/SOURCES.md](docs/SOURCES.md) | Pinned primary, secondary, and background sources, with hashes and coverage |
| [docs/CONVENTIONS.md](docs/CONVENTIONS.md) | Metric, units, Dirac algebra, spinors, Feynman rules, form factors, and the mostly-minus dictionary |
| [docs/REGULARIZATION.md](docs/REGULARIZATION.md) | Regulator comparison and choice, the Minkowski-integral prescription, renormalization, and order of limits |
| [docs/ONE-LOOP-DERIVATION.md](docs/ONE-LOOP-DERIVATION.md) | Source-linked derivation from the interaction to the magnetic moment, with numbered proof obligations |
| [docs/TWO-LOOP-DERIVATION.md](docs/TWO-LOOP-DERIVATION.md) | The two-loop derivation: enumeration, divergences, route, exact evaluation, and numbered proof obligations for the fourth-order coefficient |
| [docs/TWO-LOOP-ENUMERATION.md](docs/TWO-LOOP-ENUMERATION.md), [docs/TWO-LOOP-UNITS.md](docs/TWO-LOOP-UNITS.md) | The two-loop diagrams and their combinatorics; the exact value of each two-loop unit |
| [docs/HIGHER-LOOP-PLAN.md](docs/HIGHER-LOOP-PLAN.md) | The plan of 2026-11-18 from which the three-loop work started: families of diagrams, the vacuum-polarization chains and the mass-dependent two-loop term |
| [docs/MATHLIB-INVENTORY.md](docs/MATHLIB-INVENTORY.md) | What Mathlib `v4.35.0` provides and what the pilot must build |
| [docs/campaign/STATUS.md](docs/campaign/STATUS.md) | Current state, validation, and next work |
| [HD6-AUDIT.md](docs/campaign/HD6-AUDIT.md), [HE6-AUDIT.md](docs/campaign/HE6-AUDIT.md), [MASS3-AUDIT.md](docs/campaign/MASS3-AUDIT.md), [MASS3-TOTAL-AUDIT.md](docs/campaign/MASS3-TOTAL-AUDIT.md) | Audits of the three-loop results: light-by-light set, set without fermion loops and electron total, muon and tau limit theorem, muon and tau numerical total |
| [FOUR-LOOP-GROUPS.md](docs/campaign/FOUR-LOOP-GROUPS.md) | The four-loop groups one by one: all proved digits, theorems, methods |
| Audits of the four-loop groups | [first 55 diagrams](docs/campaign/FOUR55-AUDIT.md); [I(c), I(d), III, IV(a)](docs/campaign/FOUR-GROUPS-AUDIT.md); decimals of [I(d)](docs/campaign/FOUR-ID-DECIMALS-AUDIT.md), [II(b)](docs/campaign/FOUR-IIB-AUDIT.md), [III](docs/campaign/FOUR-III-DECIMALS-AUDIT.md), [IV(a)](docs/campaign/FOUR-IVA-DECIMALS-AUDIT.md), [IV(b)](docs/campaign/FOUR-IVB-DECIMALS-AUDIT.md), [IV(c)](docs/campaign/FOUR-IVC-DECIMALS-AUDIT.md), [IV(d)](docs/campaign/FOUR-IVD-DECIMALS-AUDIT.md); exact formulas of [IV(b), IV(c)](docs/campaign/FOUR-IVBC-AUDIT.md) and [IV(d)](docs/campaign/FOUR-IVD-AUDIT.md); group V: [set 3](docs/campaign/FOUR-V-SET3-AUDIT.md), [the other 478 diagrams](docs/campaign/FOUR-V-478.md), [general theorems](docs/campaign/FOUR-V-GENERAL.md) |
| [docs/campaign/DECISIONS.md](docs/campaign/DECISIONS.md) | Decisions, author rulings, and pending questions |
| [docs/ERRATA-AND-DEVIATIONS.md](docs/ERRATA-AND-DEVIATIONS.md) | Errors found in the sources and how the formal route departs from them |
| [docs/campaign/FINDINGS.md](docs/campaign/FINDINGS.md) | Source errata, gaps, and deviations with evidence |
| [docs/campaign/progress.json](docs/campaign/progress.json) | Milestones, statuses, and completion evidence |
| [docs/campaign/four-loops.json](docs/campaign/four-loops.json) | The 13 groups of four-loop diagrams and their proved contributions |
| [sources/manifest.json](sources/manifest.json) | URLs, sizes, SHA-256 hashes, and licenses of pinned sources (bytes not committed) |
| [lakefile.lean](lakefile.lean), [lean-toolchain](lean-toolchain), [QED.lean](QED.lean) | Lean package `qed`, pinned to Lean and Mathlib `v4.35.0` |
| [QED/Frozen/](QED/Frozen) | Author-approved frozen declarations and their [manifest](QED/Frozen/manifest.json); immutable, checked by the frozen-anchor guard |
| [QED/Provider/](QED/Provider) | Proof providers for frozen theorem goals; quarantined until the goal is sealed |
| [QED/OneLoop/](QED/OneLoop), [QED/Wick/](QED/Wick), [QED/WickModel/](QED/WickModel) | Proved helper modules: the one-loop vertex, form factors and magnetic moments; the order-e³ Wick expansion; the general model with regulator fermions, the self-energy and vacuum polarization, the LSZ amplitude, and the headline assembly |
| [QED/TwoLoop/](QED/TwoLoop), [QED/LeptonProof/](QED/LeptonProof) | Two loops: the vertex of order $e^5$, its units and their exact values; the muon and tau terms |
| [QED/GradedProof/](QED/GradedProof) | The model with counterterms graded by order, used from the two-loop LSZ amplitude on |
| [QED/Chain/](QED/Chain), [QED/ThreeLoopD/](QED/ThreeLoopD), [QED/ThreeLoopE/](QED/ThreeLoopE) | Three loops: values of the vacuum-polarization sets, and the reductions and master integrals of the light-by-light set (d) and of the set without fermion loops (e) |
| [QED/ChainProof/](QED/ChainProof), [QED/TotalProof/](QED/TotalProof) | Three loops: the links from the model to these values, set by set, and the assembly of the total |
| [QED/FourLoop/](QED/FourLoop) | Four loops: the list of all diagrams, the regulated limits and the numbers of all groups and of their sum, the exact formulas of IV(b), IV(c) and IV(d); the generated tables of the first 55 diagrams come from [scripts/numerics/four_loop/](scripts/numerics/four_loop), and generators for the data of I(c), I(d), II(b) and III are in [scripts/numerics/four_loop_decimals/](scripts/numerics/four_loop_decimals) |
| [QED/DimReg/](QED/DimReg), [QED/Polylog/](QED/Polylog) | Tools: parametric integrals in $d$ dimensions, and polylogarithms with certified enclosures |
| [QED/Numerics/](QED/Numerics), [certificates/](certificates) | Certified numerics: integer interval arithmetic, the box-partition quadrature checker with its soundness theorem, the Pauli form-factor certificates, and their provenance and replay |
| [QEDChallenge.lean](QEDChallenge.lean), [QEDSolution.lean](QEDSolution.lean), [comparator.json](comparator.json) | Comparator challenge: a Mathlib-only statement of the headline theorem and its proof from the library |
| [QEDChallengeTwoLoop.lean](QEDChallengeTwoLoop.lean), [QEDSolutionTwoLoop.lean](QEDSolutionTwoLoop.lean), [challenges/two-loop/comparator.json](challenges/two-loop/comparator.json) | Two-loop Comparator challenge: the two-loop headline, the integrability of every term and the enclosure of A₁⁽⁴⁾, stated over Mathlib only, with their proofs from the library |
| [QED/Integration/](QED/Integration) | Proved analysis: the loop-energy integrals by analytic continuation to the slit plane, which replaces Wick rotation (`EnergyIntegral.lean`) |
| [QED/Algebra/](QED/Algebra) | Proved infrastructure: the mostly-plus Minkowski form (`Minkowski.lean`), the Weyl Dirac matrices (`Dirac.lean`), gamma-matrix products and the Gordon identity (`Gordon.lean`), the contraction identities (`Contraction.lean`), and on-shell spinors (`Spinor.lean`) |
| [scripts/update_hq.py](scripts/update_hq.py) | Render or check the generated tables of this page |
| [certificates/group-v-478/](certificates/group-v-478) | The final theorems of group V and of the four-loop sum as text, and the checksums of the archives with the generated proof files |
| [scripts/fetch_478.py](scripts/fetch_478.py) | Fetch, verify and unpack the proof files of the 478 diagrams of group V (works when the archives are published) |
| [scripts/check_group_v_478.py](scripts/check_group_v_478.py) | Check that the files in Git need no archived file and that the shown theorems are the archived ones |
| [scripts/fetch_sources.py](scripts/fetch_sources.py) | Fetch and verify the pinned source bytes |
| [scripts/check_frozen_anchors.py](scripts/check_frozen_anchors.py) | Frozen-anchor guard (from the lean-orchestrator skill; accepts `sorry` only in the Comparator Challenge; every Lean file under `QED/Frozen` must be in the manifest, and no other file may declare a frozen name) |
| [scripts/frozen_abi.py](scripts/frozen_abi.py) | Recompute and check elaborated ABI hashes of frozen exports |
| [scripts/numerics/](scripts/numerics) | Numerical checks (not proofs) and the generators of some Lean files and certificates, with a README in most folders |
| [AGENTS.md](AGENTS.md) | Scope, integrity rules, and shared-machine conventions |
| [LICENSE](LICENSE) | Apache License, Version 2.0 |

## Build and validation

```bash
lake build                                  # every module under QED/; reuses cached Mathlib
python3 scripts/update_hq.py --check        # HQ consistency (not a proof check)
python3 scripts/fetch_sources.py            # verify pinned source bytes
python3 scripts/numerics/one_loop_sanity.py # numerical sanity checks (not proofs)
python3 scripts/check_frozen_anchors.py --root . --manifest QED/Frozen/manifest.json
python3 scripts/frozen_abi.py --check        # elaborated ABI hashes of frozen exports
```

`lake build` should print no `sorry` warning. The frozen-anchor guard fails on any `sorry`
not registered as a `DRAFT_SORRY` body, on any change to frozen bytes, on a sealed
body other than `by exact <provider export>`, and on any import of a draft anchor or
its provider outside the allowlist. No `DRAFT_SORRY` body is registered at present: every frozen theorem is sealed,
including the headlines of the sets (a) to (e), of the three-loop total and of the total with muon and tau (HMμτ) (decision D-74), the two-loop headline with heavy leptons (HM₂)
(decision D-51), the two-loop headline theorem (decisions D-41, D-43, D-46) and its companion (HV₀),
that every term of the vertex of order $e^5$ is a genuine integral (decision D-45).

In a checkout without the archives, `lake build` compiles everything except the 478 diagrams of group V outside set 3 ([how to compile those](#checking-all-four-loops-yourself)).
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
decision D-3 in the [decision log](docs/campaign/DECISIONS.md).

### Checking all four loops yourself

This compiles every file behind the four-loop result, for all 891 diagrams, including the generated files of group V
that are not in Git. We are doing exactly this now, from an empty folder and the same archives.

**The archives are being uploaded and are not public yet.** Until the release `group-v-data-1` is published, `python3 scripts/fetch_478.py` cannot fetch them, and nobody can recheck the 478 diagrams.

| What you need | About |
| --- | --- |
| Processor time | 491 hours for the 478 diagrams of group V outside set 3, 17.6 hours for set 3; the total for all 891 diagrams is being measured in the compile that is running |
| Memory | 64 GB to compile the largest files one at a time, more when several run together. With `lake build` the largest file needed 44.4 GiB of its own memory (51.6 GiB resident, one run); in our build, which switched off parallel work inside the large files, 22.0 GiB |
| Free disk space | about 870 GB: 238 GB unpacked and 615 GB compiled (the size in our build), and room for the archives of one part; the download is 56 GB in all |
| Software | Lean and Mathlib at the pinned versions, Python 3.10 or newer, `zstd` |

```bash
git clone https://github.com/scottnarmstrong/QED-dev
cd QED-dev
lake exe cache get
python3 scripts/fetch_478.py
LEAN_NUM_THREADS=1 lake build +QED.Build478.WholeSumFinal
lake env lean certificates/group-v-478/CheckTheorems.lean
```

The number after `LEAN_NUM_THREADS=` is the number of files compiled at the same time. The last command compares the theorems for the 478 diagrams and for group V with their statements
written out, prints the theorem for the sum of all groups, and prints the axioms of all three. The answer is right when it shows no error and each list of axioms is
`[propext, Classical.choice, Quot.sound]`.

Lake writes a file `*.setup.json` for every module below `.lake/build/ir`; it needs each one only while that module is compiled.
`fetch_478.py` works part by part and deletes the archives of a part when its files are installed (`--keep-archives` keeps them).

**How long it took on our machine.** An AMD Ryzen Threadripper 3990X (64 cores, 128 threads) with 256 GB of memory. The build of the 478 diagrams took 15 hours on
the clock, from 29 December 2026, 12:23, to 30 December, 03:25, while the last files were still being written. Memory was the limit, not the number of cores. We used our own program around
Lake, which chose the order of the files and how many ran at once, and which compiled the largest files with `Elab.async=false`. It was not a plain `lake build`.

If you do not want to compile the 478 diagrams, the [record](docs/campaign/FOUR-V-478.md#reading-the-theorems-without-the-archives) says how to read the statements and
the general theorems without the archives.

## License

The project's own files are licensed under the
[Apache License, Version 2.0](LICENSE) (decision D-10). The pinned
third-party source documents listed in [docs/SOURCES.md](docs/SOURCES.md) are
not part of the repository; their own terms apply.
