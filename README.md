# QED in Lean: the electron's magnetic moment

**Verified calculations in quantum electrodynamics, aimed at predictions that can
be compared with experiment.** This is a development in the proof assistant
[Lean 4](https://lean-lang.org/), with its library Mathlib, around the electron's anomalous
magnetic moment, $a_e=(g_e-2)/2$. It starts from the rules of QED and ends with proved numbers.

**One, two, three and four loops are finished.** Lean proves the coefficients of
$\alpha/\pi$, $(\alpha/\pi)^2$, $(\alpha/\pi)^3$ and $(\alpha/\pi)^4$ from the rules of QED. Through three loops this includes the
muon and tau terms. At [four loops](#four-loops) they are proved for four of the twelve groups of diagrams that have them; the rest is still missing, but tiny. Four loops fix the
first 8 digits of $a_e$, or 11 digits of $g/2$ ([what each loop adds](#how-much-precision-does-each-loop-add)).
The long-range goal is a verified five-loop prediction.

**Read more:** [The computation](docs/THE-COMPUTATION.md), for non-specialists: what $a_e$ is, its history and why each loop is harder ·
[What does "proved" mean?](docs/WHAT-IS-PROVED.md) · [The definitions beside the textbooks](docs/definitions/README.md) ·
[The main theorems](#what-is-proved-and-what-is-not) ·
[How to check them yourself](#check-it-yourself)

**Where things stand.**

- **One loop: done.** Starting from the rules of QED with the standard (on-shell)
  mass and charge conditions, Lean proves Schwinger's result: the electron's
  $g$-factor is $2(1+\alpha/2\pi)$ at this order.
- **Two loops: done.** Lean proves the exact two-loop coefficient of Petermann and Sommerfield (1957),
  $\frac{197}{144}+\frac{\pi^2}{12}-\frac{\pi^2}{2}\ln2+\frac34\zeta(3)$, which is

  <p align="center">$-0.32847896557919378458217281696489239241111929867962\ldots$</p>

  ([100 decimals are proved](QED/Polylog/A1BoundsDecimal.lean)), and the smaller contributions from muon and tau loops.
- **Three loops: done.** [Levine and Wright (1971)](https://doi.org/10.1103/PhysRevLett.26.1351)
  gave the first numerical estimate of the mass-independent coefficient, $1.49(20)$, by combining
  their calculation of the 50 diagrams without electron loops with earlier results for the other 22.
  [Cvitanović and Kinoshita (1974)](https://doi.org/10.1103/PhysRevD.10.4007) obtained $1.195(26)$.
  Lean proves the exact coefficient $A_1^{(6)}$ in the closed form of
  [Laporta and Remiddi (1996)](https://arxiv.org/abs/hep-ph/9602417),

  <p align="center">$1.18124145658720000627475398221287785336878939093213\ldots$</p>

  again with [100 decimals](QED/Polylog/A1BoundsDecimal.lean).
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
  Most of the proof files for the four-loop diagrams are too large for Git. They are published as
  [archives](docs/campaign/FOUR-V-478.md)
  ([what was involved](#four-loops) ·
  [the diagrams by group](#the-891-diagrams-by-group) ·
  [checking it yourself](#checking-all-four-loops-yourself)).

Every theorem is checked by Lean's kernel using only Lean's standard axioms.
The one- and two-loop main results were also re-checked by two independent
proof checkers (con-ron and nanoda), and the three-loop results, with the muon and tau,
and the four-loop result for the first 55 diagrams by one (nanoda; not yet for the later groups). AI agents audited the three-loop results
([electron](docs/campaign/HE6-AUDIT.md),
[muon and tau](docs/campaign/MASS3-TOTAL-AUDIT.md)); they have not been refereed by
people.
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
four-loop theory. To catch up, one needs the five-loop and hadronic terms.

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

Richard Feynman talks about how well the predicted magnetic moment of the electron agrees with the measured one in the first of his lectures on QED at
the University of Auckland in 1979: [video of the lecture](https://www.youtube.com/watch?v=9WUknJEbusE).

**What Lean proves.** Starting from the rules of QED, as at one, two and three loops, Lean proves that the
coefficient exists, is unique and equals the number above up to the stated error. Laporta's result was a guide and a comparison, never an assumption.
The proof follows the same steps in its own way:

- **The reduction is checked, not trusted.** Finding the linear equations between the integrals was done outside Lean. Lean checks the
  ones that are used, from stored certificates.
- **The basic integrals get proved error bounds.** Lean proves differential equations for them and follows approximate
  solutions with exact integer arithmetic.
- **Everything is connected to our model.** Calculations of this kind use dimensional regularization. Our Lean model uses
  heavy regulator particles instead. Where the proof uses dimensional regularization, Lean proves that it gives the number of our model.

The theorem is about the magnetic form factor $F_2(0)$, for the electron alone. The last step, from $F_2(0)$ to $g$ for an electron in an
external field, is [proved through four loops](QED/Textbook/GFourFinal.lean) as well. The terms with muon and tau loops are proved for four groups of diagrams, I(a), I(b), II(a) and II(c): together they change $a_e$ by $-5.266455\times10^{-15}$, with an error below $5\times10^{-21}$ ([theorem](QED/Frozen/FourLoop/MuonTau/SubtotalAe.lean), [audit](docs/campaign/FOUR-MUON-TAU-AUDIT.md)). The other eight groups are not proved.

All files behind the four-loop coefficient have been compiled and [checked](docs/campaign/FOUR-V-478.md#the-build-and-its-checks), and then compiled a second time from an empty folder.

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

The [record of the groups](docs/campaign/FOUR-LOOP-GROUPS.md) has all the digits and the method for each group, and explains what makes a group easy or
hard. Group V was the hardest: without electron loops, all four photons are attached to one electron line in 74 basic patterns with
overlapping infinities.

## What is proved, and what is not

Each theorem starts from an explicit model of perturbative QED: the expansion into Feynman diagrams, regulators that make every
integral finite, and counterterms fixed by the physical mass and charge of the electron. It then proves that the magnetic moment tends to
the stated value when the regulators are removed in a stated order.

**Do the definitions mean what physicists mean by them?** The [guide to the definitions](docs/definitions/README.md) puts each one beside
the textbooks, with page numbers. At three points our form differs from the usual one. There we have proved in Lean that the two agree, for
the electron theory at all orders that the four-loop theorem uses:

- the limits of our loop integrals are the usual absolutely convergent integrals over [imaginary energies](QED/Textbook/EnergyMain.lean);
- our conditions on the electron mean a pole at the physical mass with [residue one](QED/Textbook/ElectronBridge.lean);
- the vacuum polarization is [transverse](QED/Textbook/PhotonBridge.lean), and our condition on the photon is the usual $\Pi(0)=0$.

**Renormalization at every order.** For the electron theory Lean also proves, at [every finite order](QED/Textbook/AllOrders.lean) of perturbation theory, that the
renormalization constants exist and are unique, and that $Z_1=Z_2$ (Ward's identity).

| Loops | What Lean proves | Covers | Theorem |
| ---: | --- | --- | --- |
| 1 | $g$, exact coefficient | electron | [one loop](QED/Frozen/WickModel/LszAmplitudePauliLandeFactorLimit.lean) |
| 2 | $g$, exact coefficients | electron and any heavier leptons | [two loops](QED/Frozen/Graded/LandeFactorThroughTwoLoops.lean) |
| 3 | $g$, exact coefficients | electron | [three loops](QED/Frozen/Graded/LandeFactorThroughThreeLoops.lean) |
| 3 | $g$, with an interval for the three-loop coefficient | electron, muon and tau | [with muon and tau](QED/Frozen/Graded/ExistsLandeFactorMuonTau.lean) |
| 4 | the magnetic form factor $F_2(0)$, with an interval for the four-loop coefficient | electron | [four loops](certificates/group-v-478/theorems/WholeSumFinal.lean) |
| 4 | $g$, with an interval for the four-loop coefficient | electron | [g through four loops](certificates/group-v-478/GFactor.lean) |
| 4 | intervals for the muon and tau terms of $F_2(0)$ | groups I(a), I(b), II(a), II(c) | [four groups with muon and tau](QED/Frozen/FourLoop/MuonTau) |

In the rows for $g$, the electron is placed in an external field and $g$ is read off from its response.

**Not proved:**

- at four loops, the muon and tau terms of the groups I(c), I(d), II(b), III and IV(a) to IV(d);
- the electric form factor $F_1$ beyond one loop;
- anything about the sum of the whole series in $\alpha$: each theorem is about the terms up to a fixed number of loops;
- the comparison with experiment, which on this page is ordinary arithmetic with the proved coefficients. The hadronic and weak
  contributions are not computed here.

[What does it mean to prove a QED calculation?](docs/WHAT-IS-PROVED.md) explains the model, the rules, and what
such a theorem does and does not say about nature.

## Misprints found on the way

Checking the calculation formally turned up five misprints in the textbook draft that the one-loop calculation follows
(Srednicki, *Quantum Field Theory*). The most visible are a sign in the denominator of the Pauli form
factor (63.21) and a reversed condition on the width of a wave packet on p. 383. [Errata and deviations](docs/ERRATA-AND-DEVIATIONS.md)
lists them with the evidence, and says where our proof takes a different route from the book.

## What comes next

- **Four loops:** the remaining muon and tau terms (about $3.2\times10^{-14}$ in $a_e$).
- **Later:** an interval for the five-loop coefficient, and a verified comparison with the measured $a_e$. The
  [project outline](docs/PROJECT-OUTLINE.md) describes the plan.

## Finding your way in the repository

<!-- HQ:size:start -->
The repository has 17,095 Lean files with 5,325,123 lines, without the files that are too large for Git.
<!-- HQ:size:end -->

| Where | What is there |
| --- | --- |
| [docs/THE-COMPUTATION.md](docs/THE-COMPUTATION.md) | What $a_e$ is, its history, each loop, theory against experiment, references |
| [docs/WHAT-IS-PROVED.md](docs/WHAT-IS-PROVED.md) | What a proved QED calculation means |
| [docs/ONE-LOOP-DERIVATION.md](docs/ONE-LOOP-DERIVATION.md), [docs/TWO-LOOP-DERIVATION.md](docs/TWO-LOOP-DERIVATION.md) | The mathematics of one and two loops, step by step |
| [docs/campaign/FOUR-LOOP-GROUPS.md](docs/campaign/FOUR-LOOP-GROUPS.md), [docs/campaign/FOUR-V-478.md](docs/campaign/FOUR-V-478.md) | Four loops: all groups with their digits and methods; the largest group and the sum |
| [docs/CONVENTIONS.md](docs/CONVENTIONS.md), [docs/REGULARIZATION.md](docs/REGULARIZATION.md) | Signs, units and Feynman rules; the regulators and the order of the limits |
| [docs/definitions/](docs/definitions/README.md) | The definitions in ordinary notation, beside the textbooks |
| [docs/SOURCES.md](docs/SOURCES.md) | The books and papers we used |
| [QED/Frozen/](QED/Frozen) | The definitions, and the statements of the main theorems through three loops, reviewed and then kept unchanged. Start here to read the Lean |
| [QED/Frozen/WickModel/](QED/Frozen/WickModel), [QED/Frozen/Graded/](QED/Frozen/Graded) | In that folder, the model of QED: diagrams, signs, amplitudes, counterterms |
| [QED/Textbook/](QED/Textbook) | Theorems which show that our definitions agree with the usual textbook forms |
| [QED/OneLoop/](QED/OneLoop), [QED/TwoLoop/](QED/TwoLoop), [QED/ThreeLoopD/](QED/ThreeLoopD), [QED/ThreeLoopE/](QED/ThreeLoopE), [QED/FourLoop/](QED/FourLoop) | The proofs, loop by loop |
| [QEDChallenge.lean](QEDChallenge.lean), [QEDChallengeTwoLoop.lean](QEDChallengeTwoLoop.lean) | The one- and two-loop theorems written with Mathlib alone, for independent proof checkers |
| [certificates/](certificates) | Stored data for the numerical proofs, and the final four-loop theorems as text |

The [development guide](docs/DEVELOPMENT.md) has the complete map, the checks we run, and the rules for working on the code.

## Check it yourself

```bash
git clone https://github.com/scottnarmstrong/QED-dev
cd QED-dev
lake exe cache get
LEAN_NUM_THREADS=1 lake build
```

This checks everything except 478 of the 891 four-loop diagrams, whose files are too large for Git, and the sums that need them
([next section](#checking-all-four-loops-yourself)).
A fresh clone takes about 3.85 GB. The number after `LEAN_NUM_THREADS=` is the number of files compiled at the same time: with 16 GB of memory use 1,
with more memory use more. The stored numbers for 40 diagrams of group V alone take about 17.6 hours of processor time;
the [development guide](docs/DEVELOPMENT.md#build-and-validation) says how to leave them out.

### Checking all four loops yourself

This compiles every file behind the four-loop result, for all 891 diagrams. It includes the 478 diagrams of group V whose files
are not in Git. We have done this from an empty folder and the same archives.

| What you need | About |
| --- | --- |
| Processor time | 595 hours for all 891 diagrams, 504 of them for the files that are not in Git |
| Memory | 64 GB to compile the largest files one at a time, more when several run together |
| Disk space | 870 GB: 238 GB of source files, 615 GB compiled, and room for the archives; the download is 56 GB |
| Software | Lean and Mathlib at the pinned versions, Python 3.10 or newer, `zstd` |

```bash
git clone https://github.com/scottnarmstrong/QED-dev
cd QED-dev
lake exe cache get
python3 scripts/fetch_478.py
LEAN_NUM_THREADS=1 lake build +QED.Build478.WholeSumFinal
lake env lean certificates/group-v-478/CheckTheorems.lean
```

`fetch_478.py` downloads the archives, verifies them and unpacks them part by part. The last command compares the theorems for the
478 diagrams and for group V with their statements written out, prints the theorem for the sum of all 891 diagrams, and prints the axioms of all three. The answer is
right when it shows no error and each list of axioms is `[propext, Classical.choice, Quot.sound]`, Lean's standard axioms.

`python3 scripts/check_sealed_478.py` needs no archives. It checks that the
[three four-loop statements](certificates/group-v-478/statements) and the definitions behind them have not changed
([what this check can and cannot see](docs/DEVELOPMENT.md#four-loop-seal)).

**Optional: $g$ itself.** Two more commands check the theorem about $g$ through four loops. The answer is right under the same conditions:

```bash
lake build QED.Textbook.GFourSum
lake env lean certificates/group-v-478/GFactor.lean
```

**How long it took on our machine.** An AMD Ryzen Threadripper 3990X (64 cores, 128 threads) with 256 GB of memory. The compile of all 77,464 files from
an empty folder took 11.2 hours on the clock on 30 December 2026, beside other work on the same machine. Memory was the limit, not the number of cores.
We used our own program around Lake to choose the order of the files and how many ran at once, so a plain `lake build` will take a different time.

If you do not want to compile the 478 diagrams, the [record](docs/campaign/FOUR-V-478.md#reading-the-theorems-without-the-archives) says how to read the statements and
the general theorems without the archives.

## License

The project's own files are licensed under the [Apache License, Version 2.0](LICENSE). The books and papers listed in
[docs/SOURCES.md](docs/SOURCES.md) are not part of the repository; their own terms apply.
