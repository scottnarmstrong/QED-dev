# Audit of TOT-M, the counterterm total on the model side

Independent audit, 2026-12-24. The orchestrator reran the first point of the numerical test, with the same result. Programs: set-e-study-scripts, folder totm.

# Audit of TOT-M (refute-first)

Read: `origin/he6-scheme-notes` 2e2cf01, `origin/he6` af5fb9b. No Lean build. Marks: [C] by computation, [H] by hand, [S] suspected.

## Verdicts

| object | verdict |
|---|---|
| Theorem TOT-M | **HOLDS** for m > 0, e != 0, 0 < lambda < Lambda, lambda < 2 (e != 0 is missing from the statement) |
| `ctCoeff` = what TOT-M uses | **HOLDS**, term by term |
| input (i) | **HOLDS**; can be promoted from numerical to proved |
| input (ii) | **HOLDS**; proof below, no circularity |
| input (iii) | **HOLDS**; Lean theorem `total_ward` (read, not rebuilt) |
| use in M1 | **HOLDS WITH GAPS**: the list of hypotheses in row M1 is incomplete |

## 1. Rederivation [H]

S^-1 = kslash - M. Counterterms: vertex 1+d, line (1+d)kslash - (1+dm) = (1+d)(kslash - M0), M0 = 1+h = (1+dm)/(1+d).
- n-photon vertex graph: 2n photon vertices, one external vertex, 2n lines: F_i,R = (1+d) F_i,bare(M0). n-photon self-energy: 2n vertices, 2n-1 lines: Sigma_R = (1+d) Sigma_bare(M0).
- Pole: 1 = M0 + Sigma(1;M0). Residue: (1+d)(1 - Sigma'(1;M0)) = 1. Charge: (1+d)(1 + F1(M0)) = 1.
- Z1 = Z2: dS/dp = -S gamma S on the open line gives Lambda(p,p) = -dSigma/dp for any internal mass M0 and p on the shell of mass 1. One subtraction suffices: the photon falls like k^-4, so an n-loop open-line self-energy has degree -(2n-1), a vertex -2n; every subgraph is negative, so shifts and differentiation are legal. No closed loop occurs.
- With d = x z1 + x^2 z2, h = x h1 + x^2 h2:
  a3 - F23 = z1 F22 + h1 dF22 + z1 h1 dF21 + h2 dF21 + h1^2 (1/2)d^2F21 + z2 F21,
  z1 = -F11, h1 = -Sigma1, h2 = -Sigma2 - h1 dSigma1, z2 = F11^2 - F12 - h1 dF11.
- mu' = dm2 - z2 = h2 + z1 h1, so the terms are exactly those of `ctTotalValue`. Agrees with ASSEMBLY section 2 in all signs and factors.

## 2. Lean

- `ctTotalLink P0 (he : e != 0) : CtTotalLink P0 (ctCoeff P0)`. For all M1, M2 > m with the two PV conditions, 0 < m_gamma < Lambda, m_gamma < 2m, every D renormalized through order 2 and every inner split x: the sum of the 66 level-0 and 5 level-1 counterterm graphs is a covariant family, and its canonical Pauli projection at zero transfer tends to e^6 ctCoeff/(64 pi^6).
- It says nothing about a3, a bare mass, Z2, the ten families' diagrams, or lambda -> 0, Lambda -> infinity. TOT-M is what connects it to a3.
- Terms: 5 d1 - 4 d2, mu on two loops; 3(d1-d2)^2, 3(d1-d2)mu, mu^2 on one loop; 3 d1' - 2 d2', mu' at level 1. With d1 = d2 this is section 1. Prefactor: 64 pi^6/e^6 * x^3 = 1/64; level n carries e^(2(n+1)).
- Mass: all insertions at internal mass m; the shift enters only through the level-0 insertions inside the level-1 conditions (`innerSE` contains F, C1, C2). This gives h2 with -h1 dSigma1.
- `ctSplitTotal` is a choice with default 0. The default is not used: existence of D from `existsUnique_withLevel_zero/one`, of x from `existsUnique_isInnerSplit`; independence from `IsCtSplit.unique` [H, read].
- No `sorry`/`native_decide` in the files searched (SetE*, SetECt*, GradedProof). Axioms not checked.

## 3. Inputs

**(i)** `onePv`, `twoPv` are the bare functions and their unit insertions, with factor i e x^n.
- One loop: Lean's `oneNum`/(48 y^4) equals minus my integrand for 0, 1, 2 insertions (`pointwise.out`); the minus is the metric sign of one photon. [C]
- Two loops: Lean's completed target lists times k1^2 k2^2/48 equal my integrand for f2a, f2b, with 0 and 1 insertion, at 60 random points (`pw2.out`, `pointwise.out`). Without the `Rem` lists they do not. [C]
- Prefactors: e^3/(2pi)^4 * pi^2 = e x, e^5/(2pi)^8 * pi^4 = e x^2, all powers of m cancel. [H]
- Proof available in Lean: `tendsto_twoG`, `tendsto_twoF`, `tendsto_levelOneG/F`, `tendsto_oneFF` hold for arbitrary counterterms D, so one can read off the values at (d1,d2,dm) = (1,0,0) and (0,0,1). Then d_h S = S*S under the absolutely convergent integral; the two-insertion words are (1/2) d_h^2. [H]

**(ii)** `IsShellZero` for the summed inner classes is Sigma2 + (level-0 insertions) - d2' pslash - dm' m = 0 with zero slope; `IsChargeZero` is F1,2 + insertions + d1' = 0. By the counting of section 1 these are the x^2 coefficients of the pole, residue and charge conditions. Uniqueness is in Lean, also independence of the closed-loop regulators. Only coefficients through x^2 are needed. The vacuum-polarization share is removed (`total_eq_noLoopRemainder`). [H], and [C] through side A below.

**(iii)** `level_zero`, `total_ward`: hypotheses e != 0, both PV conditions, m_gamma < 2m. Numerically confirmed below from independent definitions.

## 4. Numerical test (`eng.py`, `e2e.py`; own traces and own parametrization)

Side A: every counterterm graph with explicit insertions d kslash - dm on lines and d at vertices; d1 from the vertex, d2 and dm from pole and slope of Sigma, at both levels. Side B: Z2(x) F2(x; M0(x)) from bare functions evaluated at shifted internal mass only.

| | (11/13, 40/13) | (0.4, 6) |
|---|---|---|
| two loops a2: A / B | -1.086797726121 / -1.086797725960 | -3.4461923005 / -3.4461920957 |
| ctCoeff: A / B | 0.542335844479 / 0.542335844228 | 8.270919641 / 8.270918811 |
| relative difference of ctCoeff | 4.6e-10 | 1.0e-7 (finite differences near the lambda = 0.4 threshold) |
| d1/d2 - 1, one and two loops | -1.0e-10, -4.4e-9 | -5.0e-8, 7.1e-8 |
| control: factor 1/2 dropped | -0.2118 | -2.2276 |
| control: dm2 at the unshifted mass | 0.2159 | 5.6204 |
| control: Z1 = 1, Z2 kept | 0.6875 | 9.2828 |
| control: vertex kept, Z2 on lines dropped | 0.5080 | 7.9304 |
| control: cross term z1 h1 dropped | 0.4663 | 7.8004 |

- Level 0 from the Lean definitions `onShelldelta2`, `onShelldeltam` directly: -0.98129546898601 and -6.15468908826; mine -0.98129546899 (d1) and -6.1546890884 (dm). [C]
- Physical limit: a2(lambda, 20/lambda) = -5.755..-5.828, -5.627..-5.665, -5.589 at lambda = 0.05, 0.025, 0.0125, consistent with -5.50666 plus about -6 lambda. The quadrature is only good to 1e-2 there; a consistency check of sign and normalization. Without Z the values run away. [C]
- The first version of side A failed (a2 differed by 78 percent): I had omitted d/dq of the kslash insertion. The test is sensitive to one missing term.
- Not done: the bare three-loop F23. It cancels in TOT-M.

## 5. Use in M1 [H]

- TOT-M is exact at fixed (lambda, Lambda); no order of limits is involved.
- No double counting: the counterterms occur once, in ctCoeff. The on-shell mass row occurs only inside I_f, as a subtraction, and is returned by the lower functions of ROUTE-B Lemma 4 (algebra rechecked). TOT-M does not use Proposition I and is independent of the damping and of the choice of soft letters.
- For the *bare* functions and the UV block constants (I') is provable on the model side at d = 4: on the contour of Lean's `Gap` condition Re D >= c(1+|q|^2) and |photon parameter integral| <= C/(1+k^2)^2, so the integral over momenta and all parameters converges absolutely; Fubini gives electrons first, dominated convergence gives eta -> 0. For the subtracted J_f one needs (FAM). So on the model side (I') need not be an independent assumption, given (FAM). This is a sketch, not a refereed proof.

## 6. Findings

No critical or major finding.

| # | severity | place | finding | repair |
|---|---|---|---|---|
| 1 | medium | ASSEMBLY-GAP-v3 section 5, row M1 | "exactly, given (I')" omits inputs: the identity Sum a_f = F23(h=0)/64, i.e. (F3)/`hdiag` with the bare densities; (H1)-(H3) of Theorem S; (N); (FAM) for the existence of I_f | list them in the row |
| 2 | minor | ASSEMBLY section 2, Theorem | e != 0 is missing. At e = 0 Lean's division gives ctCoeff = 0, and the right side is not 0 | add e != 0, m > 0 |
| 3 | minor | ASSEMBLY section 2, table; `totm.out` | the printed ctCoeff 0.54233707 is wrong from the 6th digit. Correct: 0.542335844. Cause: d_h F_{2,2}[f2a] = 0.37199837 there, correct 0.3720134738; F_{2,2}[f2a] = 1.6179975135, correct 1.6179976187 | replace. p10d row s = 0: 3.83134243e-5 and 8.80910448e-6. The "agrees to 16 digits" remark tests algebra only, as they say |
| 4 | minor | section 2, inputs (i), (ii); section 5 table | status is weaker than possible | (i): proof from Lean theorems, section 3 above; (ii): write out the three conditions |
| 5 | minor | ROUTE section 3a against PROOF-SOFT-v4 section 9 | (I') has two forms: termwise in ROUTE, only for the subtracted sum in v4 | fix one form; the termwise form is what Proposition I uses |

## 7. Not checked

Lean build, axioms, transitive imports; the ten families' diagrams and F23; E = 0, (H1)-(H3), (N), Proposition I itself; j2, y2; the DR side (TOT-D, CTDR recomputation); joint limits. Pointwise identities in section 3 are floating-point at random points, not symbolic.
