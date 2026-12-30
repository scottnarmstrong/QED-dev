# QED-dev — campaign HQ

**Verified calculations in quantum electrodynamics, aimed at predictions that can
be compared with experiment.** We are building a Lean 4 + Mathlib development
around the electron's anomalous magnetic moment, $a_e=(g_e-2)/2$: from the QED
rules, through renormalized amplitudes, to certified numerical results and an
explicit uncertainty budget.

**One, two and three loops are finished.** Lean proves the coefficients of
$\alpha/\pi$, $(\alpha/\pi)^2$ and $(\alpha/\pi)^3$ from the rules of QED. Three loops fix the
first 7 digits of $a_e$, or 10 digits of $g/2$
([what each loop adds](#how-much-precision-does-each-loop-add)). For [four loops](#the-next-phase-four-loops), Lean proves the coefficient from all 891 diagrams. The compile of all files from an empty folder, starting from the published archives, is still to come.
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
  Lean proves that the coefficient of $(\alpha/\pi)^4$ exists, is unique and equals $-1.91224576492644557415264716743983$
  with an error below $10^{-31}$ ([theorem](certificates/group-v-478/theorems/WholeSumFinal.lean)). Every diagram belongs to a group or set with a proved number. The parts are: 55 diagrams contribute
  $-0.4777322672669\ldots$, the 6 of group II(b) $-0.0276752276967\ldots$ (44 decimals), the 3 of group I(c)
  $0.0111309139875\ldots$ (51 decimals), the 15 of group I(d) $0.0495132025595\ldots$ (59 decimals), the 18 of group IV(a)
  $0.5988420720314\ldots$ (50 decimals), the 150 of group III $1.4176872207118\ldots$ (50 decimals),
  the 60 of group IV(b) $0.8222844858110\ldots$ (50 decimals), the 48 of group IV(c) $-1.1388228764599\ldots$ (50 decimals),
  the 18 of group IV(d) $-0.9906072608645\ldots$ (50 decimals), and the 518 diagrams of group V, without electron loops,
  $-2.1768660277395\ldots$ (50 decimals). All files were compiled once, not yet from an empty folder.
  The checks on this build passed; the [record](docs/campaign/FOUR-V-478.md#the-build-and-its-checks) says what they cover and what is still to come.
  The proof files of 478 diagrams of group V are too large for Git. They are being uploaded as
  [archives](docs/campaign/FOUR-V-478.md) and are not public yet
  ([what was involved](#the-next-phase-four-loops) ·
  [progress by group](#four-loop-progress-the-891-diagrams-by-group) ·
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

**Each loop adds roughly two correct digits. Three loops give about 7 correct digits of $a_e$, which is about 10
correct digits of $g/2$.** The digits in bold agree with the measurement.

| Theory through | $a_e$ | $g/2$ | Distance from the measurement | Correct digits of $a_e$ |
| --- | --- | --- | ---: | ---: |
| 1 loop | **0.0011**6140973210 | **1.0011**6140973210 | 1.8 × 10⁻⁶ | 2.8 |
| 2 loops | **0.0011596**3742985 | **1.0011596**3742985 | 1.5 × 10⁻⁸ | 4.9 |
| 3 loops | **0.001159652**23396 | **1.001159652**23396 | 5.3 × 10⁻¹¹ | 7.3 |
| 4 loops (Laporta's value) | **0.0011596521**7829 | **1.0011596521**7829 | 2.3 × 10⁻¹² | 8.7 |
| **Measured (2023)** | **0.00115965218059**(13) | **1.00115965218059**(13) | | |

The coefficients for one, two and three loops are proved in Lean. The four-loop row uses the value that
Laporta published in 2017; the interval that
[Lean proves for it](#four-loop-progress-the-891-diagrams-by-group) contains this value. After three loops nearly all of the distance is the four-loop term
($-5.6\times10^{-11}$). After four loops most of it is the hadronic term ($1.7\times10^{-12}$, from quarks) and the
five-loop term (about $0.4\times10^{-12}$). At that level the value of $\alpha$ matters too: the values of
$a_e$ from the two best measurements of $\alpha$ differ by $1.4\times10^{-12}$.

The next table compares three loops with the experiments. The last column divides the
error of the three-loop theory by the uncertainty of the experiment: below 1, three loops are more precise than
the measurement.

| Year | Experiment | Uncertainty of $a_e$ | Digits of $a_e$ measured | Three-loop error ÷ uncertainty |
| ---: | --- | ---: | ---: | ---: |
| 1948 | Kusch, Foley | 5 × 10⁻⁵ | 1.4 | 0.000001 |
| 1961 | Schupp, Pidd, Crane | 2.4 × 10⁻⁶ | 2.7 | 0.00002 |
| 1963 | Wilkinson, Crane | 2.7 × 10⁻⁸ | 4.6 | 0.002 |
| 1971 | Wesley, Rich | 3.5 × 10⁻⁹ | 5.5 | 0.02 |
| 1977 | Van Dyck, Schwinberg, Dehmelt | 2 × 10⁻¹⁰ | 6.8 | 0.3 |
| 1981 | Schwinberg, Van Dyck, Dehmelt (positron) | 5 × 10⁻¹¹ | 7.4 | 1.1 |
| 1987 | Van Dyck, Schwinberg, Dehmelt | 4.3 × 10⁻¹² | 8.4 | 12 |
| 2006 | Odom, Hanneke, D'Urso, Gabrielse | 7.6 × 10⁻¹³ | 9.2 | 70 |
| 2008 | Hanneke, Fogwell, Gabrielse | 2.8 × 10⁻¹³ | 9.6 | 190 |
| 2023 | Fan, Myers, Sukra, Gabrielse | 1.3 × 10⁻¹³ | 10.0 | 410 |

So three loops are enough for every measurement up to about 1981. Since 1987 experiment needs the
four-loop term, and today's measurement is about 400 times more precise than three-loop theory.

The precision of what Lean proves is not the limit. The proved interval for the three-loop
coefficient, $1.181233$ to $1.181235$, leaves an uncertainty of only $2.5\times10^{-14}$ in $a_e$, a fifth of
today's experimental uncertainty. To catch up with experiment one needs the four-loop coefficient to
about $\pm0.004$, and then the small five-loop and hadronic terms.

These figures use the CODATA 2022 value of $\alpha$, and this comparison is ordinary arithmetic, not
yet a Lean theorem. [The computation](docs/THE-COMPUTATION.md#three-loops-against-75-years-of-experiments)
has the sources and the details.

## The next phase: four loops

At four loops, the part of $a_e$ that does not depend on lepton masses is a sum of **891 Feynman
diagrams**. Its coefficient, which multiplies $(\alpha/\pi)^4$, is

$$A_1^{(8)}=-1.912245764926\ldots$$

[Kinoshita and Lindquist (1981)](https://doi.org/10.1103/PhysRevLett.47.1573) published the first
numerical estimate, $-0.8(2.5)$. [Aoyama, Hayakawa, Kinoshita and Nio (2015)](https://arxiv.org/abs/1412.8284)
obtained $-1.91298(84)$ by numerical integration. [Laporta (2017)](https://arxiv.org/abs/1704.06996)
computed the value above to 1100 digits and fitted a semi-analytic expression, completing what he calls a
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

**What we are trying to do.** We want to formalize the four-loop calculation in Lean: to prove, starting from
the rules of QED as at one, two and three loops, that the coefficient exists and lies in an explicit interval.
Laporta's result is our guide and our comparison, not an assumption. A promising route follows his steps:

- **Check the reduction.** Finding the linear equations is the hard part. Lean only has to check the ones that
  are used, although they may be very large.
- **Bound the master integrals.** Each one needs a proved error bound. An interval needs far fewer digits than
  the search for exact formulas.
- **Connect it to our model.** Calculations of this kind use dimensional regularization. Our Lean model uses
  heavy regulator particles instead, so we must prove that both give the same coefficient.

This is much harder than three loops, where 72 diagrams had to be summed. Lean has now proved a number for every group and the sum of all groups.

### Four-loop progress: the 891 diagrams by group

The diagrams fall into 13 groups, according to where closed electron loops appear in them. Each group has its
own difficulty and its own meter.

<!-- HQ:fourloops:start -->
**Updated:** 2026-12-30. **All groups:** `██████████████████████████████` 891 of 891 diagrams (100%) have a proved number in the working study; 891 of them are checked and merged here. Still to come: the compile of all files from an empty folder, starting from the published archives.

#### Finished: 891 diagrams in 13 groups

| Group | What the diagrams look like | Contribution | Difficulty | Diagrams done | Meter | State |
| --- | --- | ---: | --- | ---: | --- | --- |
| **I(a)** | One-loop vertex; three separate electron loops on its photon | 0.0009 | Easy | 1/1 | `██████████` | Number proved and merged |
| **I(b)** | One-loop vertex; on its photon a plain electron loop and one with a photon inside it | 0.0153 | Easy | 6/6 | `██████████` | Number proved and merged |
| **I(c)** | One-loop vertex; an electron loop whose inner photon carries another loop | 0.0111 | Medium | 3/3 | `██████████` | Number proved to 51 decimals and merged |
| **I(d)** | One-loop vertex; one electron loop with two photons inside it | 0.0495 | Hard | 15/15 | `██████████` | Number proved to 59 decimals and merged |
| **II(a)** | Two-loop vertex; on one photon an electron loop with a photon inside it | −0.4205 | Medium | 36/36 | `██████████` | Number proved and merged |
| **II(b)** | Two-loop vertex; one electron loop on each of its two photons | −0.0277 | Medium | 6/6 | `██████████` | Number proved to 44 decimals and merged |
| **II(c)** | Two-loop vertex; two electron loops on the same photon | −0.0735 | Medium | 12/12 | `██████████` | Number proved and merged |
| **III** | Three-loop vertex without electron loops; one electron loop on one photon | 1.4177 | Hard | 150/150 | `██████████` | Number proved to 50 decimals and merged |
| **IV(a)** | Light-by-light; an electron loop on one of the photons | 0.5988 | Hard | 18/18 | `██████████` | Number proved to 50 decimals and merged |
| **IV(b)** | Light-by-light; an extra photon inside the closed loop | 0.8223 | Hard | 60/60 | `██████████` | Number proved to 50 decimals and merged |
| **IV(c)** | Light-by-light; an extra photon on the electron's own line | −1.1388 | Hard | 48/48 | `██████████` | Number proved to 50 decimals and merged |
| **IV(d)** | Light-by-light, with the external field on the electron's own line instead of on the closed loop | −0.9906 | Hard | 18/18 | `██████████` | Number proved to 50 decimals and merged |
| **V** | No electron loops at all: four photons on one electron line | −2.1769 | Hardest | 518/518 | `██████████` | Number proved to 50 decimals and merged; compile from an empty folder still to come |

`█` checked and merged here · `▒` proved in the working study, not yet checked here · `░` open
<!-- HQ:fourloops:end -->

For the 478 diagrams of group V outside set 3, "checked" means one complete build and the checks described in [their record](docs/campaign/FOUR-V-478.md).

A diagram counts as done when Lean proves an interval for the number that its group, or in group V its set, contributes, including the
counterterms and the removal of all regulators. An exact formula without a proved number does not count. The meters count diagrams, not effort: the diagrams of the groups I to IV
are much easier than most of the rest. The contributions are published values
([Laporta, 2017](https://arxiv.org/abs/1704.06996), Table 2, rounded), given for orientation;
no proof uses them. The difficulty column is our own judgment.

**What is proved so far.** With their counterterms, the groups I(a), I(b), II(a) and II(c) have a well-defined
contribution when the regulators are removed, and it lies between $-0.477732267266949$ and $-0.477732267266946$
([theorems](QED/FourLoop/Results/GroupCoefficients.lean), [audit](docs/campaign/FOUR55-AUDIT.md)). Each of the four groups has
its own theorem and its own coefficient, and these [statements are frozen](QED/Frozen/FourLoop). The groups are defined by the shape of their diagrams, and the counterterm parts that
belong to II(a) and II(c) are defined by the on-shell conditions, as at three loops. The coefficients of I(a), I(b) and II(c) are
exact formulas; that of II(a) is a one-dimensional integral.

Group II(b), with its counterterms, also has a well-defined contribution. It is
$-0.027675227696748088219826119099300416292261147$ with an error of at most $10^{-44}$
([theorem](QED/FourLoop/SetTwoB/TwinDecimals.lean), [audit](docs/campaign/FOUR-IIB-AUDIT.md)). The proof reduces the diagrams to
a system of linear differential equations and checks approximate solutions of it with exact integer arithmetic in Lean's
kernel.

Group I(c) contributes $0.0111309139875173888309565009205701481234460640064101$ with an error of at most $10^{-51}$
([theorem](QED/FourLoop/SetOneC/Decimals.lean)).

Group I(d) contributes $0.049513202559526235110472234651204851710453970905483753987023$ with an error of at most $2\cdot10^{-60}$
([theorem](QED/FourLoop/SetOneD/Decimals.lean), [audit](docs/campaign/FOUR-ID-DECIMALS-AUDIT.md)). Its proof writes the three-loop correction to the photon
in terms of 38 basic integrals, proves their differential equations in Lean and solves them with exact integer arithmetic.

Group IV(a), 18 diagrams, contributes $0.5988420720314218204646495132017477278361449958473783923$ with an error of at most $10^{-50}$
([theorem](QED/FourLoop/LoopA/NumA/Decimals.lean), [audit](docs/campaign/FOUR-IVA-DECIMALS-AUDIT.md)). It is light-by-light scattering with an electron
loop on one of the photons. Its proof writes the contribution as an integral over the mass of one photon, proves the differential equations of
57 functions of this mass in Lean and follows an approximate solution of the adjoint equations from infinity to the mass 0 with exact arithmetic.
The 144 files of this proof compile in 51 minutes of processor time.

Group III, 150 diagrams, contributes $1.4176872207118167212896498494741339359777867083841036$ with an error of at most $10^{-50}$
([theorem](QED/FourLoop/SetThree/Decimals.lean), [audit](docs/campaign/FOUR-III-DECIMALS-AUDIT.md)). Its proof writes the three-loop vertex with a
massive photon in terms of 91 basic integrals, proves the differential equations for them in Lean and follows the solution
through all photon masses with exact integer arithmetic.

Group IV(b), 60 diagrams, contributes $0.8222844858110343467198940487995984226061548580473461053$ with an error of at most $10^{-50}$
([theorem](QED/FourLoop/LoopB/NumB/Decimals.lean), [audit](docs/campaign/FOUR-IVB-DECIMALS-AUDIT.md)). It is light-by-light scattering with one more photon inside the
closed loop. Its proof writes the contribution as a limit of dimensionally regularized integrals, computes the traces in Lean, reduces them to
basic integrals with stored certificates, and follows a system of differential equations in the mass of the closed loop from the electron mass to infinity.

Group IV(c), 48 diagrams, contributes $-1.1388228764599745055631544311811117074240321807173871074$ with an error of at most $10^{-50}$
([theorem](QED/FourLoop/LoopC/NumC/Decimals.lean), [audit](docs/campaign/FOUR-IVC-DECIMALS-AUDIT.md)). It is light-by-light scattering with one more photon on the
line of the electron. Its proof has the same steps as the one for IV(b), with 210 basic integrals.

Group IV(d), 18 diagrams, contributes $-0.9906072608645523150411824758677619502137030203763828220$ with an error of at most $10^{-50}$
([theorem](QED/FourLoop/LoopD/NumD/Decimals.lean), [audit](docs/campaign/FOUR-IVD-DECIMALS-AUDIT.md)). Here the light-by-light loop is inside the line of the
electron, and the external field acts on that line. The proof has the same steps, with 298 basic integrals and one combination of eleven more. Two of the
basic integrals are known exactly for a heavy closed loop; the value of one of them contains $\zeta(5)$.

Set 3 of group V in Laporta's numbering, 40 diagrams, contributes $-0.621921063535072522104091223479317643540828610974672004396895089802$ with an error of at most $10^{-50}$
([theorem](QED/FourLoop/GroupV/SetThree/Coefficient.lean), [audit](docs/campaign/FOUR-V-SET3-AUDIT.md)). These are the diagrams in which one photon passes across the
external vertex, one photon lies on one side of it and two lie on the other. Their counterterms are included. The proof writes the contribution as a limit of
dimensionally regularized integrals, computes the traces in Lean, reduces them to 123 integrals with stored certificates, and solves the differential equations
of 358 functions of the momentum. It is one of the sets that Laporta lists as gauge invariant; Lean computes it in Feynman gauge and proves nothing about other gauges.

The other 478 diagrams of group V, sets 1, 2, 4, 5 and 6, are computed as one sum. Together they contribute
$-1.5549449642044675553391681324165762951294268235891631744640396548$ with an error of at most $8\cdot10^{-51}$
([theorem](certificates/group-v-478/theorems/FinalOtherFive.lean), [record](docs/campaign/FOUR-V-478.md)). The proof has the same steps as the one for set 3, with 283 final
integrals and a system of 857 differential equations. With set 3, all 518 diagrams of group V contribute
$-2.176866027739540077443259355895893938670255434563835178860934744602$ with an error of at most $10^{-50}$
([theorem](certificates/group-v-478/theorems/FinalGroupV.lean)). Lean also proves that the contribution of the group exists, is unique and is the sum of the
contributions of the six sets ([general theorems](docs/campaign/FOUR-V-GENERAL.md)).

**The sum of all groups.** Lean adds the groups: the four-loop coefficient without lepton masses exists, is unique and lies within $9.9\cdot10^{-32}$ of
$-1.91224576492644557415264716743983$. The error comes almost entirely from group II(a), whose number was proved to fewer decimals than the others. Laporta's published
value lies in this interval. The theorem is about the sum of the vertex diagrams that define the magnetic moment
([general part](QED/GradedProof/Lande/HeadlineFourPauli.lean), [final theorem](certificates/group-v-478/theorems/WholeSumFinal.lean)).
The compile of all files from an empty folder, starting from the published archives, is still to come.


The groups IV(b), IV(c) and IV(d), 126 diagrams, have exact formulas: the contribution of each group is an explicit, absolutely convergent
integral, proved from the Feynman rules ([IV(b)](QED/FourLoop/SetFour/LoopGroupB.lean), [IV(c)](QED/FourLoop/SetFour/OpenGroup.lean),
[IV(d)](QED/FourLoop/SetFour/InnerGroup.lean); audits [IV(b), IV(c)](docs/campaign/FOUR-IVBC-AUDIT.md), [IV(d)](docs/campaign/FOUR-IVD-AUDIT.md)).
Decimals are proved for all three. Every group now has proved decimals.

For these three groups Lean also proves the step from which the decimals are computed: a number is the contribution of the group exactly when
an explicit finite sum of dimensionally regularized integrals tends to it as the dimension goes to four, through irrational values above four ([IV(b)](QED/FourLoop/LoopB/LinkGroup.lean),
[IV(c)](QED/FourLoop/LoopC/LinkGroup.lean), [IV(d)](QED/FourLoop/LoopD/LinkGroup.lean)). This gives no decimals by itself.

The statements for the groups I(c), I(d), II(b), III, IV and V and for the sum of all groups are not frozen yet.
Every one of the 891 diagrams belongs to a group or set with a proved number.

**What makes a group easy or hard**

- **Groups I and II: electron loops on a one- or two-loop vertex (79 diagrams).** An electron loop on a photon
  line acts like giving that photon a mass and then averaging over the mass. This turns a four-loop diagram into a
  one- or two-loop diagram with a massive photon, which we know how to handle from three loops. The exception is
  I(d), with I(c) close behind: they need the three-loop correction to the photon itself, as a function of energy.
  All 79 diagrams have a proved number now.
- **Group III: one electron loop on a three-loop vertex (150 diagrams).** The same idea works, but the vertex is now the
  hardest part of the three-loop calculation, the 50 diagrams without electron loops. We need it for every
  photon mass, not only for mass zero. All 150 diagrams have a proved number now.
- **Group IV: light-by-light scattering (144 diagrams).** Here photons are joined through a closed electron loop with four or
  more photons attached. At three loops there were 6 such diagrams, and most of these are the same diagrams with one more loop. Single
  diagrams have infinities that cancel only in the right sums, so the diagrams must be grouped before they are
  estimated.
- **Group V: no electron loops (518 diagrams).** This is the real obstacle. No electron loop means that the massive-photon
  idea does not apply. All four photons are attached to one electron line, in 74 basic
  patterns (47 up to mirror image), with overlapping infinities. This is where Laporta's reduction is needed, and
  this group has the largest contribution. Laporta divides
  it into six sets by the number of photons on the two sides of the external vertex and across it. Set 3 in his numbering, 40 diagrams, has a number of its own. The other five sets, 478 diagrams, are computed as one sum.

## Progress

The meters count completed, explicitly listed milestones, and for four loops completed
diagrams. They measure neither effort nor experimental precision, and they are not an
estimate of how much of QED has been formalized. Campaign setup is kept separate from
mathematical work.
The longer-term milestone lists will be refined as their sources and statements
become precise; changes to their scope must be recorded.

<!-- HQ:progress:start -->
**Ledger updated:** 2026-12-28. Only milestones marked `done` contribute to the meters; the four-loop row counts diagrams.

| Workstream | Complete | Milestone meter | State |
| --- | ---: | --- | --- |
| Campaign setup | 4/4 | `██████████` 100% | Complete |
| Sources and exact specification | 4/4 | `██████████` 100% | Complete |
| Complete one-loop calculation | 8/8 | `██████████` 100% | Complete |
| Numerical certification pilot | 4/4 | `██████████` 100% | Complete |
| Complete two-loop calculation | 5/5 | `██████████` 100% | Complete |
| Complete three-loop calculation | 9/9 | `██████████` 100% | Complete |
| Muon and tau terms at three loops | 5/5 | `██████████` 100% | Complete |
| [Four loops](#four-loop-progress-the-891-diagrams-by-group) (diagrams) | 891/891 | `██████████` 100% | Numbers merged; still to come: the compile of all files from an empty folder, starting from the published archives |
| Experimental comparison | 0/4 | `░░░░░░░░░░` 0% | Planned |

**Tracked Lean source files:** 16312. **Total lines of Lean code:** 5,195,184.
<!-- HQ:progress:end -->

The [progress ledger](docs/campaign/progress.json) is the source of these meters, and
[four-loops.json](docs/campaign/four-loops.json) of the [four-loop table](#four-loop-progress-the-891-diagrams-by-group).
Update an item's status and evidence, then run:

```bash
python3 scripts/update_hq.py
python3 scripts/update_hq.py --check
```

`--check` checks ledger consistency, evidence paths, and synchronization with HQ;
it does not verify Lean proofs. Formal milestones need Lean evidence and a
validation record before they may be marked complete. No scheduled updater is
installed.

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
the limits stated [below](#scientific-targets); the experimental comparison has not started.

## Scientific targets

1. **One loop (done):** derive the magnetic form factor and prove its first QED
   coefficient, including the connection to the measured observable.
2. **Two loops (done):** prove the complete contribution, including counterterms,
   cancellations, and the muon and tau terms.
3. **Three loops (done):** prove the complete electron coefficient exactly, and bounds
   for the total with the muon and tau.
4. **Four loops (started), then five:** prove an explicit interval for each coefficient,
   including lepton-mass dependence.
5. **Prediction (planned):** assemble certified coefficient bounds with independent physical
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
complete four-loop goal is a definition, not a theorem.

**Scope of the two- and three-loop headlines.** These theorems are statements about the
one-particle-irreducible electron–photon vertex at orders $e^5$ and $e^7$, with the counterterms of
lower order fixed by the on-shell and charge conditions. Its magnetic form factor $F_2$ tends to
$e^4A_1^{(4)}/(16\pi^4)$ and $e^6A_1^{(6)}/(64\pi^6)$, in the stated order of regulator limits. The
electric form factor $F_1$ is not covered. At one loop the headline goes further, to the $g$-factor itself, through
the model's own amplitude for an electron in an external field (the LSZ amplitude). At two loops $g$ is proved
through order $e^4$ from the same amplitude, including heavy leptons (decisions D-57 and D-88). At three loops
$g$ is proved through order $e^6$ from the same amplitude, for the electron alone (decision D-91) and with the muon and
the tau or any number of other heavier leptons (decision D-93).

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

- **Four loops.** Compile all files once more from an empty folder, starting from the published archives, and
  then freeze the statements.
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
| [FOUR55-AUDIT.md](docs/campaign/FOUR55-AUDIT.md) | Audit and checks of the first 55 four-loop diagrams |
| [FOUR-IIB-AUDIT.md](docs/campaign/FOUR-IIB-AUDIT.md) | Audit and checks of the four-loop group II(b) (6 diagrams) |
| [FOUR-GROUPS-AUDIT.md](docs/campaign/FOUR-GROUPS-AUDIT.md) | Audit and checks of the four-loop groups I(c), I(d), III and IV(a) |
| [FOUR-ID-DECIMALS-AUDIT.md](docs/campaign/FOUR-ID-DECIMALS-AUDIT.md) | Audit and checks of the decimals of the four-loop group I(d) |
| [FOUR-IVA-DECIMALS-AUDIT.md](docs/campaign/FOUR-IVA-DECIMALS-AUDIT.md) | Audit and checks of the decimals of the four-loop group IV(a) |
| [FOUR-III-DECIMALS-AUDIT.md](docs/campaign/FOUR-III-DECIMALS-AUDIT.md) | Audit and checks of the decimals of the four-loop group III (150 diagrams) |
| [FOUR-IVD-AUDIT.md](docs/campaign/FOUR-IVD-AUDIT.md) | Audit and checks of the exact formula of the four-loop group IV(d) (18 diagrams) |
| [FOUR-IVBC-AUDIT.md](docs/campaign/FOUR-IVBC-AUDIT.md) | Audit and checks of the exact formulas of the four-loop groups IV(b) and IV(c) (108 diagrams) |
| [FOUR-IVB-DECIMALS-AUDIT.md](docs/campaign/FOUR-IVB-DECIMALS-AUDIT.md) | Audit and checks of the decimals of the four-loop group IV(b) (60 diagrams) |
| [FOUR-IVC-DECIMALS-AUDIT.md](docs/campaign/FOUR-IVC-DECIMALS-AUDIT.md) | Audit and checks of the decimals of the four-loop group IV(c) (48 diagrams) |
| [FOUR-IVD-DECIMALS-AUDIT.md](docs/campaign/FOUR-IVD-DECIMALS-AUDIT.md) | Audit and checks of the decimals of the four-loop group IV(d) (18 diagrams) |
| [docs/campaign/DECISIONS.md](docs/campaign/DECISIONS.md) | Decisions, author rulings, and pending questions |
| [docs/ERRATA-AND-DEVIATIONS.md](docs/ERRATA-AND-DEVIATIONS.md) | Errors found in the sources and how the formal route departs from them |
| [docs/campaign/FINDINGS.md](docs/campaign/FINDINGS.md) | Source errata, gaps, and deviations with evidence |
| [docs/campaign/progress.json](docs/campaign/progress.json) | Milestones, statuses, and completion evidence |
| [docs/campaign/four-loops.json](docs/campaign/four-loops.json) | The 13 groups of four-loop diagrams and their progress |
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
| [scripts/update_hq.py](scripts/update_hq.py) | Render or check the progress meters |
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
that are not in Git. The compile of all files from an empty folder, starting from the published archives, is still to come.

**The archives are being uploaded and are not public yet.** Until the release `group-v-data-1` is published, `python3 scripts/fetch_478.py` cannot fetch them, and nobody can recheck the 478 diagrams.

| What you need | About |
| --- | --- |
| Processor time | 491 hours for the 478 diagrams of group V outside set 3, 17.6 hours for set 3; the total for all 891 diagrams will be measured in the compile from an empty folder |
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
