# I₁ (packet A1): offline route report

Offline notes (2026-12-23); the scripts named below are not in the repository. The target
`i1PInt 0 = setELaurentI1 0` is open and no complete route is known yet.


## 1. Summary

**Status: NOT a complete checked route.** The target passes a direct numerical check to 12 digits.
A new parametric route avoids the old obstruction and reduces everything to one-variable integrals,
but only **at the level of symbols** (exact rational prefactors, leading transcendental part). Two
steps are not done, so a Lean worker cannot start on the value yet:

- **O1 (gluing).** The route splits the density into two parts, {group 0} and {groups 1-7}. Each part
  diverges logarithmically at the boundary; only the sum converges. A regulator that makes both
  converge is known (section 6). The finite corrections it leaves are not computed.
- **O2 (lower-depth terms).** Symbols do not see terms with a factor pi^2 or zeta(3). The target
  5 zeta(5) - pi^2 zeta(3)/2 has a vanishing symbol, so nothing here derives it independently. The
  intermediate functions still have to be computed as functions and checked to 20+ digits.

**Target.** `i1PInt 0 = -int J3 = 5 zeta(5) - pi^2 zeta(3)/2 = -0.747274275175038722934...`

**Recommended route (parametric, new charts).** Start from the proved three-photon reduction, whose
density J3 is a sum of eight groups, group i carrying log v_i (v_i = `i1LastAffine i`, i = 0..7).

| Part | Variables, in order | Size after each step (symbol words) | Final letters |
| --- | --- | --- | --- |
| groups 1-7 | y=(u t, p, 1-t, t, q), p=c^2 s-1, q=s-1; order t, u, s, c | 747, 2112, 380 (c>1) / 356 (c<1) | c, c-1, c+1, c^2+1 |
| group 0 | y=(x, p, 1-t, t, q); order x, p, q, t | 189, 113, 10 | t, t-1 |

Independent rational prefactors for groups 1-7: 18 after t, 5 after t,u, 3 after s.

**Why it avoids the obstruction.** The old route met F0 = `i1LastAffine y 6`.1, which is quadratic in
every electron parameter. On y=(ut,p,1-t,t,q) F0 is linear in t. One letter quadratic in u is left; its
discriminant is 4(p+1)(q+1)(p+q)^2, a square once p+1 = c^2 s, q+1 = s.

**Next step.** One more offline packet for O1 and O2 (section 8). No Lean before it closes.

## 2. The old route and its exact obstruction

There are 145 files `SetEMastersI1[A-Z]*.lean`, 21,469 lines. (The glob `SetEMastersI1*` also matches I10 and I17:
168 files.) D-67 says only that the route "has a measured obstruction"; I found no record of the measurement
under `docs/`. What follows is read from the files and recomputed here.

Proved and reusable (namespace `QED.ThreeLoopE`):
- `analyticAt_i1PInt`, `hasTruncLaurent_setEMasterI1_of` (wiring);
- `i1PInt_zero_eq_photonPeriod` (one photon done), `i1PInt_zero_eq_twoPhotonPeriod`,
  `integrableOn_i1TwoPhotonPeriod`, `i1PInt_zero_eq_lastPhotonIntegral`;
- `i1TwoPhotonKernel_eq_fourTerms`, `i1TwoPhotonKernel_eq_fourAffine` (four log rows, table `i1LastAffine`);
- `integral_Ioi_i1FourPhoton` (closed last-photon integral `i1FourPhotonClosed`);
- `i1PInt_zero_eq_unitElectronPeriod`, `i1PInt_zero_eq_electronPeriod`,
  `i1PInt_zero_eq_groupedElectronPeriod` (**the starting point of any continuation**: a 4-dimensional
  integral of a weight-2 function);
- the generic tools in `...AffineLogPrimitive`, `...AffineLogHighPole`, `...RadialHyperlog`, `...RadialWord*`.

Then the route integrated the radial scale in a "square" chart that rationalises the pair fraction
(`...SquareRadial`, `...ScaleChart`), or a scale ratio (`...Adjacent*`, `...Fraction*`, `...Ratio*`). Its last
files stop at a fixed-shape radial value (`...ScaleEndpoint`) and at the quadratic logarithm
(`...RatioQuadratic`, `...Quadratic*`). No file integrates a second electron variable.

The obstruction, recomputed:
1. *Quadratic letters.* The compatibility-graph reduction of {U,F} (`reduc.py`) eliminates only the
   three photons. The 25 letters left include F0 (28 monomials, degree 2 in each y_i), y1^2+... and y3^2+...
2. *The radial step does not help.* In the square chart (as I reconstruct it, `explore/rat1.py`) the 33
   letters are linear in the scale, but its elimination leaves 109 letters, nonlinear in every remaining variable.
3. *Splitting creates divergences.* Each group i alone is log-divergent along boundary rays
   (scan of integer rays with entries 0..3, `reg.py`: 257, 101, 288, 144, 262, 88, 293, 131 rays for i = 0..7);
   for the full J3 no ray with entries 0..2 fails (`conv.py`).
So the obstruction is quadratic letters, made worse by non-integrable pieces. I found no evidence that
certificate size was the first cause.

## 3. Numerical check of the target

- Definitions: U, F, Q transcribed from Lean equal those rebuilt from the momenta (`common.py`).
- Raw 7-dimensional simplex integral, quasi-Monte Carlo (`mc2.py`): -0.7479 +- 0.0049. A different
  variable map gave -0.728 +- 0.011; a first map gave -0.643 +- 0.010, which is 10 standard errors off.
  That map leaves boundary peaks unresolved, so its error bar is not trustworthy. The raw check is weak.
- J3 closed form against quadrature of the proved kernel: 30 digits at one point, 20 at another (`g3.py`).
- 4-dimensional integral of J3, double-exponential trapezoid, quad precision (`run4q.sh`):

| h | value | value - (-target) |
| --- | --- | --- |
| 0.15 | 0.74727427790997 | 2.7e-9 |
| 0.12 | 0.74727427540022 | 2.3e-10 |
| 0.10 | 0.74727427519771 | 2.3e-11 |
| 0.08 | 0.747274275176009 | 9.7e-13 |

The error falls by a factor 10 to 25 per step. The agreement is about 12 digits. Points that were not finite were
skipped: 2 of 6.3e7 at h = 0.10 and 69 of 1.6e8 at h = 0.08; the cause was not investigated. This is the strongest check obtained; the 20+ digits asked for were **not** reached.

## 4. The density J3

With alpha = y0y2+y0y3+y1y3, beta = y1y3+y1y4+y2y4, delta = alpha-beta, v_i = a_i + b_i x (the table), r_i = a_i/b_i:

    T(P,Q;i) = log a_i log|r_Q/r_P| + Re Li2(1-r_P/r_i) - Re Li2(1-r_Q/r_i)     (Li2 terms absent if b_i = 0)
    J3 = y2/(2 delta) [ Gb/beta^2 + Ga/alpha^2 ]
         + sum_rows d_(r,P) sum_i sign_i [ log a_i / r_P + log|r_P/r_i| / (r_P - r_i) ]
    Gb = T(10,8;0)-T(10,8;2)+T(8,13;4)-T(8,13;6)+T(9,10;1)-T(9,10;3)+T(9,13;7)-T(9,13;5)
    Ga = T(8,11;0)-T(8,12;2)-T(8,11;4)+T(8,12;6)+T(11,9;1)-T(12,9;3)-T(11,9;5)+T(12,9;7)

Rows (r,P) = (0,8),(1,9),(2,12),(3,13); the coefficients d are printed by `j3.py`, the signs are in `g3_data.py`.
Only interior pole of {group 0} and of {groups 1-7}: a_8 = 0, i.e. y1y3 = y0y4 (simple; it cancels in the sum).

## 5. The two chains

**Groups 1-7** (`pipe.py`, `sc.py`). Domain t in (0,1), u > 0, p, q > 0; measure t dt du dp dq, dp dq = 2cs ds dc.
- After t the only letter not linear in u is
  L13 = u^2(pq+p+q) + 2upq - (p^2+pq+q^2+p+q). It is really present (48 words), and
  (p+1)(q+1)(p+q)(u+1) - (u+p+q+1)(upq+up+uq+pq) = -L13.
- After t,u the letters are c, s, c+-1, s-1, sc+-1, sc^2-1, sc^2+s-1, sc^2+s-2, sc^2+-sc+s-1. Prefactor basis:
  1/(c^2 s^2 (c^2-1)), 1/(c^2 s(s-1)), 1/((s-1)(c^2 s-1)), 1/(s(c^2-1)(s-1)), 1/(s^2(c^2-1)^2).
- s runs over (1,oo) for c > 1 and (1/c^2,oo) for c < 1. After s the prefactors are 1/c, 1/(c(c^2-1)), c/(c^2-1)^2.

**Group 0** (`a0terms.py`). The ten weight-4 words after x,p,q have prefactors that are combinations of 1/t and
1/(1-t), so the last integral has the alphabet {0,1} (multiple zeta values).

**Test of the engine** (`integr.py`). A symbol of a true function satisfies d^2 = 0. The outputs after t and after
t,u satisfy all 355 and 722 conditions; one corrupted coefficient breaks 10 and 3 of them. This tests the
algebra. It does not test terms that symbols drop.

## 6. The gluing problem (O1)

- *Why two parts.* a_0 is quadratic in t on the F0 chart. F0 is linear only on pencils through points where its
  Hessian has rank <= 2; an enumeration over F_7 and F_11 (`pencil.py`) shows that asking also for
  a_0 = 0 leaves (1,-1,n,-1,1) and the y2 axis. On the first family alpha = n, which forces n = 0, and I found no
  usable chart there. This is evidence, not a proof.
- *A regulator that works.* Multiply by (y0y1y2y3y4)^eta / (y0+...+y4)^(5 eta). Along a ray w >= 0 with min w = 0 this adds
  eta*sum(w) > 0, and every measured slope is >= 0 up to fit error. So each part converges for eta > 0 away from
  a_8 = 0, where a principal value is needed, and the sum tends to the integral of J3 as eta -> 0+.
  *Missing:* the poles in eta and the finite terms of each part.
- *Counterterms tried* (replace v_0 by something simpler; number of failing rays with entries 0..2):

| Replacement for a_0 | Failing rays | Verdict |
| --- | --- | --- |
| none | 89 | |
| (c+w)(d+w) | 16 | all on y2 >> others |
| (c+w)(d+w)(c+d)/(c+d+w) | 4 (two primitive) | closest; adds letters quadratic in u (u^2+up-q-1) and in x |
| three-term mixture (`split7.py`) | 13 | also quadratic in t |
| rational x log subtractions (`explore/split2-5.py`) | 19 to 96 | worse |

  Here c = y0+y1, d = y3+y4, w = y2.

## 7. The candidate routes

- **(a) New order or gauge: best.** Sections 4 to 6. Photon-current variables (`explore/zred.py`), the effective
  resistance V/U (`rvar.py`, `rvar2.py`) and random searches in monomial and shift charts all stopped at F0.
- **(b) Finish the old reductions.** Use them up to `i1PInt_zero_eq_groupedElectronPeriod`, then change chart. Continuing
  the radial scale fails at its next variable (section 2).
- **(c) Hyperspherical.** Laporta, hep-ph/9404203, did this for the scalar triple cross: the angular integral of the box
  has a square root of a quadratic in q^2, the last angular integration is elliptic, and he leaves the radial
  integrations as work in progress. Not carried further here.
- **(d) Dispersive or differential equations.** Not computed. Off shell the family contains the equal-mass three-electron
  cut, so I expect elliptic functions in p^2. This is a judgement, not a test.
- **(e) Integration by parts: does not lower the difficulty.** The landed certificate
  `QED.ThreeLoopE.SetECert.f3cI1_reduction_of_den` reduces 2 I1 to 46 masters. `cert_i1.py` reads it:
  2 I1 = (3d-13)/(d-4) J0 + lower masters, with J0 the scalar triple cross and nothing else above 6 lines.
  - *Consequence.* At d = 4 the pole forces J0(4) to be given by lower masters. I1(4) is then fixed by the first
    derivative of J0 at d = 4, which is int F^-2 (4 log U - 3 log F) up to elementary factors, plus lower masters.
  - *Why this does not help.* (i) That integrand is no easier (`j0prime.py`): its F part, letters {C,D}, still contains a letter
    quadratic in every electron parameter; the sets {C,D,B} and {Q,C,B} are not even reducible in the photons.
    (ii) The coefficients of the 3- and 4-line masters have poles up to (d-4)^-4, of the 5-line ones up to (d-4)^-3, so those
    masters are needed to order eps^4 and eps^3. The Laurent data in `SetEMastersLaurent.lean` for I3, I4, I6, I7, I10, I17 stop at eps^1.
  - *No other integral of the family does better (hand computation).* On the maximal cut the Baikov polynomial is z^3(z+2), z = p.k2 up to sign, so with
    M_n = int z^n [z^3(z+2)]^((d-5)/2) dz, M_(n+1)/M_n = -2(n+1+3(d-5)/2)/(n+2+2(d-5)). For n = 0 this is
    -(3d-13)/(2(d-4)), which agrees with the certificate up to the sign convention. At d = 4, M_2/M_1 = -1, the coefficient of I1 in LR96 eq. (15).
    No M_n/M_1 is singular at d = 4, so no finite integral gives I1(4) from lower masters alone.
- **(f) Laporta-Remiddi 1996.** The paper gives eq. (12) as "a straightforward extension" of Phys. Lett. B356 (1995) 390,
  with no derivation. It mentions unsubtracted dispersion relations for that kind of calculation. I could not get
  the 1995 paper; worth obtaining.

## 8. What remains, and packets

**Offline first (A1b).**
1. O1: Laurent expansion in eta of both parts, or a counterterm with letters linear in both charts.
2. O2: a function-level integrator (iterated integrals with constants) in place of symbols.
3. Compare J4, J5 and the final integrand with quadrature to 20+ digits; list the one-variable integrals with values.
Stop if the finite terms bring in a letter that is not linear.

**Lean packets, provisional, only after A1b.** P1: J3 on the two charts, from `i1PInt_zero_eq_unitElectronPeriod`. P2: the
regulator limit and the principal value at a_8 = 0. P3: group 0. P4a-d: groups 1-7, one packet per variable. P5: the
one-variable values (letters 0, +-1, and c^2+1 if it survives) from `QED/Polylog`. P6: assembly. Exact targets for P2 to P6 need O1 and O2.

**Size.** Rough guess 15,000 to 30,000 lines, low confidence. Basis: the old attempt used 21,469 lines and
integrated one electron variable at fixed shape; this route needs four integrations of functions with up to about 2,100 symbol
words but few prefactors. A reflective hyperlogarithm checker (the "shared integrator" of HE6-LAUNCH) would
change this estimate most, and I would not start P3 or P4 without it.
