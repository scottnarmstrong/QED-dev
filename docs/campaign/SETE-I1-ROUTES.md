# I₁ (packet A1): offline route report

**Update 2026-12-23, late: there is a complete checked derivation, but it is too large for Lean.** The split
parametric route is carried out at function level (A1e, version 1): the parts add up to the target to 50 digits,
nothing fitted; a few parts have numerical values only. The worker's estimate at the rate of I₇ is about 180,000
lines. A cheaper version (A1f) starts with one integration by parts, J3 = I1 - div(K v), to weight one
(checked independently by the orchestrator at seven
points, 56 digits), so int J3 = int I1 + 2 int B3. The boundary term B3 is done: three absolutely convergent
pieces, no gluing, value to 130 digits. The main piece I1 is
NOT done. In the conic chart (A1g) all its letters are multilinear except those of log q1, log q2, and without these
two logs three of four steps go through for D > 0 and two for D < 0. Exact convergent splits
I1 = P + Q (A1h, variants A, B, C; convergence tested independently on 132 rays each) separate them. For A and B, P
integrates exactly through three of four steps, and the last step is known numerically (about 40 digits, no closed form yet).
With separate splits for
D < 0 and D > 0, Q is integrated exactly up to two one-variable integrals for D < 0 (A1i). For D > 0 all six
convergent splits tried fail by the third step; a time-limited search is running (2026-12-24). The estimate of 15,000 lines is withdrawn until a version integrates completely.

**Update 2026-12-23 (A1b, below).** The gluing in the inner integral holds, now also numerically at two base
points. The parametric route with its last integral split in two charts is viable in principle and is the
fallback: every letter is linear, but constants at the golden ratio and at i appear in the parts, one corner
correction is not computed, and the two largest steps have about 2,000 words each. No complete route yet.

**The Laporta-Remiddi route (A1c and A1d, last parts of this file) is confirmed numerically but stalls at the
explicit form of its key function H1.** The cuts reproduce the two-loop vertex at four points to 11-13 digits,
and the two outer integrals, done numerically, give the target to 12 digits. A derivation from the real
parameters agrees with the cuts at five points to 3-4 digits. No integration order with linear letters was
found on the parametric side, and the cuts are not separately pure. The other slicing idea fails its test
(genus 1). The main line is therefore the parametric route split in two charts (A1b, section 9).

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

# Follow-up A1b (offline, 2026-12-23)

# A1b: offline route for I1 at zero regulator (2026-12-23)

## 0. Status

**No complete route. STOPPED at the base integral, with the obstruction located and measured.**
Target: `i1PInt 0 = setELaurentI1 0 = 5 zeta(5) - pi^2 zeta(3)/2 = -0.747274275175038722934...`,
starting from `i1PInt_zero_eq_groupedElectronPeriod` (4-D integral of the weight-2 density J3 of A1's section 4).

| Candidate | Result |
| --- | --- |
| Parametric, A1's split route (gluing O1) | Fibre: one common chart, no correction (checked to 13-14 digits at two points). Base: no common chart (section 3). Separate base charts: viable in principle (section 9), with sqrt5 constants (group 0), i constants (groups 1-7) and an uncomputed corner correction. |
| Laporta-Remiddi 1995 | OPEN (earlier 'rejected' withdrawn, see the correction in section 5): the function H1 it needs has not been computed. |
| IBP: a finite integral other than I1 | Rejected as no cheaper. The order question is undecided for lack of an IBP solver (section 6). |

Nothing here is checked to 20 digits at function level: O2 (a function-level integrator) was NOT built. All statements about
integrated stages are at the level of symbols, except where a numerical check is named. Every coefficient below was derived, none fitted.

## 1. What was verified from packet A1

- A1's scripts run here and reproduce its stated letters: `orders.py` (plain gauge), `j0prime.py`, `cert_i1.py` (2 I1 = (3d-13)/(d-4) J0 + lower;
  pole orders up to (d-4)^-4).
- The 90-piece form of J3 (`pieces.py`) equals A1's `g3.J3` to 30 digits at a test point.
- The 69 non-finite points are explained and harmless (section 7).
- A1's account of the obstruction (quadratic F0) is consistent with what I see: group 0 needs u = y0/y3 first and group 6 needs t first (section 3).

## 2. Gluing in the fibre: solved at symbol level (no split, one chart)

Chart (A1): y = (u t, p, 1-t, t, q) in the gauge y2+y3 = 1, measure t du dt dp dq. Fibre = (u, t), base = (p, q).

- **Groups 1-7**, order t then u (A1 `pipe.py`): 747 words, then 2112 (base letters in c, s with p = c^2 s - 1, q = s - 1).
- **Group 0**, order u then t (`j5sum.py`, `g0r.py`), with the base rationalized by p = (q+1) r (r+1):
  344 words, then 2006. Every letter is linear at each step (`g0r.py`: also continues in q, 383 words).
- **Why the sum needs no correction.** Both parts are integrated over the same fibre with the same tangential base points
  (t at 0 and 1, u at 0 and infinity), so the regularized fibre integrals add up to the fibre integral of J3. The only overlap of
  the divergences, t -> 0 with u -> infinity, is a product in t and u, so the order of the two steps does not matter there.
  This is an argument, not yet a numerical check (it needs the O2 integrator).
- **Common base function J5(p,q)** (`j5sum.py`, data in `data/J5.pkl`): 1904 words (504 of weight 3, 1400 of weight 4). Every
  weight-4 word has the single prefactor 1/(p-q)^2 (times 1/((c^2-1)^2 s^2)). Letters in (s,c): c, c+-1, s, s-1, sc+-1, sc^2-1,
  sc^2+s-1, sc^2+s-2, sc^2+-sc+s-1, and o1 = log((e-1)/(e+1)), o2 = log((se+s-2)/(se-s+2)) with e = rho2/(q+1).
- **Two square roots, both forced.** rho1 = sqrt((p+1)(q+1)) comes from groups 1-7 (A1's L13); rho2 = sqrt((q+1)(q+1+4p)) is the
  discriminant of the t-step letter t^2+tq-pq-t-p-q of group 0. The 88 words with o-letters always contain two odd entries, so they are
  even under rho2 -> -rho2, but they do not cancel.

Counterterm searches for a split (sections 4) are superseded by this, but they are recorded because one result is negative and corrected.

## 3. The base integral: where it stops

The order scan over all 24 orders on the F0 chart, per group (`ordersF0.py`, `ordersF0.log`):
group 0 works only with u first, and then its t-step needs rho2; group 6 works only with t first, and then its u-step needs rho1.
**So no fibre avoids both roots; J5 has both.** The base charts tried:

| Base chart | First variable | Letters not linear in it (`baseLam.py`, `baseMu.py`) |
| --- | --- | --- |
| (c,e): c = rho1/(q+1), e = rho2/(q+1), q+1 = 4/(1+4c^2-e^2) | c or e | 1+4c^2-e^2, 3-4c^2+e^2, 1-2c^2+e^2, 3+-4c+e^2, e^2+3: roots sqrt(e^2-1), sqrt(e^2+3), sqrt((e^2+1)/2) in c; sqrt(1+4c^2), sqrt(4c^2-3), ... in e |
| p first: e-2c = lambda, e+2c = k/lambda, k = (q-3)/(q+1) | lambda | 5 quadratics, discriminants q+1, (q+1)(5q+1), (q-3)(q+1); 4 quartics (from p+q, p+q+1, p+q+1 +- rho1) |
| q first: p+1 = pi^2, q+1 = pi^2 z^2, conic in z by mu | mu | 5 quadratics, discriminants 4pi^2-3, 5pi^2-4, pi^2-1; 4 quartics |

In each chart at least three independent square roots appear in the second variable, so no further substitution rationalizes them
together. **This is the stop-rule letter: J5 has no base chart tried in which all letters are linear.**

**What would still work, and its cost (not done).** Split J5 only in the base: the group-0 part in the chart (q, e), with e = 2r+1, where the order
q then e is linear (`g0r.py`: final letters e, e+-1, e^2+3, e^2-5), and the groups 1-7 part in (s,c), order s then c (A1: final
letters c, c+-1, c^2+1). Each part then diverges at the base boundary (rays (0,1,0,0,1) and (1,0,0,1,0) of section 4), and the two
regularizations (tangential base points in different charts) differ by computable boundary terms. Cost: the final one-variable
integrals have letters over Q(sqrt5, i sqrt3, i). sqrt5 must cancel in the sum, since the target has no golden-ratio part. For Lean
this needs polylogarithms at sixth roots of unity and at the golden ratio, none of which `QED/Polylog` has.

## 4. Counterterm searches (split in the 5-D domain)

Ansatz: (group-0 pieces) + K, K a rational combination of logarithms and dilogarithms with letters linear on both charts. Test: the
leading behaviour on every boundary ray (entries 0..2) and on the two interior poles (a8 = 0, delta = 0) must be matched.
- **Retracted:** `span2.py`-`t8.py` reported such a K. It came from too few sample points; its coefficients were irrational, and with
  24 to 260 points per stratum (`t9.py`-`t11.py`) the ansatz is inconsistent.
- **Measured (`t11.py`, `t12.py`, `t13.py`):** with the letter L2 = y0y2+y0y3+y1y3+y2y3 added, EVERY stratum alone is matched with
  rational coefficients, but not all together. The pairwise conflicts all involve rays (0,1,0,0,1) and (1,0,0,1,0), with one exception: (1,1,0,0,1) against (0,1,1,1,1).
- `t14.py`: subtracting those two rays by their exact leading terms (`lead.py`), localized, does not remove the conflict either.
- Also negative: no Stokes identity removes U (`stokes1.py`) or F (`stokes2.py`) at the orders tried; the chart through the
  triple point (1,-1,0,-1,1) leaves 26 letters, 6 of them quadratic in its first variable (`tau.py`).

## 5. Laporta-Remiddi 1995 (PLB 356, 390), as a third candidate

> **CORRECTION (follow-up).** Two claims below were wrong or unsupported. (a) The discontinuity of the two-loop vertex has weight at most 3, so
> H1 has weight 3 (not 4), and the two outer integrals give 3 + 2 = 5. (b) The rejection by genus 1 assumed that sqrt(u(u-4)) occurs in H1's
> letters. That was NOT shown. What was shown points the other way: with the numerator p.k the prefactor 1/sqrt(u(u-4)) disappears, and the paper's
> letters K1..K12 without that root are rational in (v,w) and linear in w. So this route is OPEN, not rejected; H1 has not been computed.

- **Routing confirmed.** In eq. (1), the photons p-q, k, p-r join vertices (1,4), (2,5), (3,6) along the electron line (q, q-k,
  -(p-q-r+k), r-k, r), as Lean's y5, y6, y7 do. The numerator p.k2 of I1 is p.k with k the MIDDLE photon, which lies INSIDE the
  inserted vertex V, not in the outer q loop.
- **The numerator changes the set-up (`lr_cut.py`).** On the six-line cut of V, the Baikov polynomial in the free product z = p.k is
  z^2 (2z-u)(2z-u+4)/4, u = t+q^2+1 (m = 1). At d = 4 the cut integrand is z^(n-1) dz / sqrt((2z-u)(2z-u+4)).
  The scalar (n = 0) has a pole at z = 0, which gives the prefactor 1/sqrt(u(u-4)) of LR eq. (7); this check confirms the computation.
  I1 (n = 1) has no pole: the cut is a logarithm containing sqrt(u(u-4)), so Im V1 = H1/R with H1 of weight 4. The paper's
  mechanism (the square root in the prefactor and in every derivative, eqs. (20)-(22)) and its I5 = 0 (eq. (26)) both use the scalar
  prefactor, so neither transfers. Weight: 4 in H1 plus 1 from the outer integrals gives 5, as the target requires.
- **Roots (`lr_letters.py`).** t = (v+1/v)^2 and q^2+1+t = sqrt(t)(w+1/w) rationalize R and sqrt(t(t-4)) together; the paper's
  K1..K12 become 13 letters, all linear in w. But then u(u-4) = (v^2+1)(w^2+1)(v^2w^2+v^2-4vw+w^2+1)/(v^2w^2), of degree 4 in w with distinct roots,
  so the fibre at fixed v has genus 1. In the paper's own order (u, then b^2 = u^2-4t) the quartic is (u^2-b^2)(u^2-16-b^2), with u+4 not a square:
  genus 1 again. The three roots cannot be rationalized together in either order.
- **Not done:** H1, and the 20-digit check of the 2-D form (question 2): H1 is a new function, the paper gives no data for it, and the
  root obstruction already bars this route from linear letters. Question 4 (real variables): t is the ratio of the two coefficients of (p-q)^2 in the parametric
  F of V, and in the Euclidean setting with p^2 = -1 no continuation is needed, so the contour step (15) is avoidable; the H1 problem is not.
- **Use:** an independent check of J0(4). The quasi-Monte Carlo run (`j0num.py`) gives 2.61 +- 0.14 against 64 x 0.042698065 = 2.733: consistent but weak.

## 6. IBP alternative: another finite integral

- **The derivative is not intrinsic.** On the maximal cut, the top sector has two masters, J0 and I1. A1's recursion
  M_(n+1)/M_n = -2(n+1+3(d-5)/2)/(n+2+2(d-5)) gives M_0/M_1 -> 0 at d = 4: J0(4) is a combination of lower masters. So any finite top-sector
  integral X with X = a(d) I1 + b(d) J0 + lower and a(4) != 0 gives I1(4) from X(4), lower masters and J0(4), with no derivative.
- **But X is no cheaper.** Every top-sector X (dots, numerators, d = 4 or 6) has a parametric integrand with letters in {U, F}; with
  U^0 (dotted scalars at d = 4, or d = 6) only F remains. Measured (`a1/j0prime.py`, rerun): the F part {C,D} after the photons has a letter quadratic in
  every electron parameter, no reducible subset in the plain gauge, and only t in the F0 chart. That is no better than I1's {U,F}.
- **Undecided:** whether some X also keeps the lower-master orders within the proved ones (eps^1). Settling it needs the full reduction
  of X, and no IBP solver is installed (Kira, FIRE and Reduze are absent); the landed certificates hold only the reductions of I1, I6 and I7.
  Since X's evaluation is no cheaper, I did not pursue it.

## 7. A1's 69 non-finite points

`j3bad.c` (A1's `j3q.c` with a print on each skipped point) at h = 0.08 finds the same 69 points. All of them lie in one extreme corner:
y0 and y4 between 1e-19 and 1e-14, y1 and y3 between 1e15 and 1e20 (y2 = 1). Ratios there reach 1e-35 to 1e-40, beyond quad
precision, so a cancelling difference rounds to 0 and its logarithm is infinite. At 80 digits (`badpts.py`, using `g3.J3`) the 69
points contribute 1.6e-85 in total. **Skipping them was harmless; A1's 12-digit agreement stands.**

## 8. Recommendation and size

No Lean packet for I1 yet. The cheapest open direction is section 3's split in the BASE only (the fibre is already common), with
(a) the O2 function-level integrator, (b) the boundary terms between the two base charts, and (c) the final one-variable integrals
over Q(sqrt5, i sqrt3, i). Before that, one more offline check is worth its cost: whether sqrt5 (the letter e^2-5) already cancels
within group 0. If it does not, the final values need polylogarithms at the golden ratio, which `QED/Polylog` does not have.
**Size: none can be given honestly.** There is no complete route. The only basis available is A1's: 15,000 to 30,000 lines for a
four-stage hyperlogarithm route, and the fields Q(i sqrt3, sqrt5) would add to it.

## Files (all in this directory; Python: `venv/bin/python`)
`pieces.py` J3 as 90 pieces; `span*.py`, `t5.py`-`t14.py`, `lead.py` counterterm searches; `g0xt.py`, `ghostxt.py`, `g0r.py`, `g0even.py`,
`g0odd.py` group 0 on the common fibre; `j5sum.py` J5 (writes `data/J5.pkl`); `oddtot.py` its root words; `ordersF0.py` order scan;
`baseLam.py`, `baseMu.py` base charts; `tau.py`, `stokes1.py`, `stokes2.py` negative tests; `lr_cut.py`, `lr_letters.py`, `j0num.py`
Laporta-Remiddi; `j3bad.c` non-finite points. `laporta-remiddi-1995.pdf` and `lr95/` must stay out of git.

## 9. Follow-up: is "separate charts in the base" viable? (symbols, plus numerical checks)

**Verdict: VIABLE IN PRINCIPLE, not yet shown viable at acceptable cost. No step needs a non-linear letter in its integration variable,
and nothing is non-integrable.** The surviving extra letters are sqrt5 (group 0) and i (groups 1-7). Neither is shown to cancel within its
own part, and the corner correction at p, q -> 0 is not computed. (An intermediate claim of a double pole at p = q was REFUTED by the
delta = 0.01 point, see 3(a).)

1. **Group 0 alone, best chart** (base (q,r), p = (q+1)r(r+1); order u, t, q, then r; `g5save.py`, data `data/G6r.pkl`).
   - After u, t: 344 then 2006 words. After q: 433 words (123 of weight 4, 310 of weight 5).
   - Final alphabet in r: r, r+1, 2r+1, r^2+r+1, r^2+r-1.
   - The golden letter r^2+r-1 occurs in 134 words (only in the last two entries), and 1/(r^2+r-1)^2 in 429 of 433 prefactors. r = (sqrt5-1)/2 is
     where the line p = q runs off to q = infinity. The function is finite there (see 3(a)), so these poles cancel in the sum of terms, but not term by
     term: the formal sum has a pole at a POSITIVE point inside the range.
   - With the moving-word library this means splitting r at r_g = (sqrt5-1)/2. The letters then become x + (r_g - root), real and positive, and the
     regularized constants are polylogarithms at golden-ratio arguments. **sqrt5 does not cancel within group 0 at the level of terms; whether it cancels
     in group 0's value is not decided** (that needs the r-integration over Q(sqrt5)). r^2+r+1 has complex roots and is only a kernel; if it cancels
     in the grouped sum it costs nothing (as s^2+s+1 did in I7).
2. **Groups 1-7 alone** (A1's (s,c), order t, u, s, then c; rerun of `a1/sc.py`): confirmed. 380 words (c > 1) and 356 (c < 1), weights 4 and 5;
   final alphabet {c, c+1, c-1, c^2+1}, prefactor denominators c, (c-1)^2, (c+1)^2. The pole at c = 1 (the line p = q) sits at the split point of A1's two
   c-ranges, so it becomes the base letter 0 after the shift c = 1 +- x. c^2+1 gives constants at i (Catalan-type) unless it cancels in the grouped sum.
3. **Where the parts meet.**
   - (a) The line p = q: NO correction needed. Fibre integrals at p = 1.9+delta, q = 1.9 (`pq_chk.py`): J5[group 0] = -1.1017 (delta = 0.02) and -1.0309
     (delta = 0.01); J5[groups 1-7] = +1.1097 and +1.0390; total 0.0079744 and 0.0080458. Halving delta changes each part by 7%, while a double pole would
     multiply it by 4. So each part is finite, or at most logarithmic, hence integrable, at p = q. The symbol's prefactor 1/(p-q)^2 is cancelled by the
     numerators. (I first misread delta^2 J5 at one delta as a double pole; the second point refutes that.)
   - (b) The base corner p, q -> 0 (ray (0,1,0,0,1) of section 4): each part diverges logarithmically there. The two charts regularize this corner
     differently (group 0: r -> 0 with p ~ (q+1) r; groups 1-7: s -> 1/c^2). So a corner correction is needed. It is a lower-dimensional integral of the
     leading coefficient. **Not computed.** Its alphabet is expected to be rational (both charts are rational near the corner), but that is unverified.
   - (c) The fibre: no correction needed (checked below). The other divergent ray of section 4, (1,0,0,1,0) = (t -> 0 at fixed u), is a fibre ray and is covered by this check.
4. **sqrt5, sqrt(-3), i in the sum.** The total value 5 zeta(5) - pi^2 zeta(3)/2 (checked to 12 digits) contains none of them, so they cancel in
   group 0 + groups 1-7 + corrections. Groups 1-7 have no sqrt5 and the corner correction is expected to have none, so sqrt5 should cancel within
   group 0's value. That argument is heuristic: it assumes that golden-ratio and Gaussian polylogarithm constants are independent.
5. **Under the moving-word library's rules.** Every integration step has linear letters in its own variable: group 0 u, t, q, r (r split at r_g);
   groups 1-7 t, u, s, c (c split at 1). The non-linear factors (L13 before the c-chart, r^2+r+1, c^2+1) appear only as kernels or as removable poles.
   The costs are new constant theorems for letters in Q(sqrt5) (group 0) and Q(i) (groups 1-7), while `MovingWordConst` has only {0,-1}, plus the
   corner correction 3(b). The common-base verdict of section 3 is unchanged: the letters tested there were those of the TOTAL J5.
6. **Sizes (symbol words, per step).** Group 0: 344, 2006, 433, then one 1-D integral over two ranges. Groups 1-7: 747, 2112, 380 + 356, then one
   1-D integral over two ranges. By the library's measurements (256 -> 112 terms in 35 s and 5.2 GB per kernel check), the 2006- and 2112-word steps
   are about 8 times its largest check, so they would need splitting into groups.

**Fibre regulator, checked numerically** (`fibre_gl.py`: Gauss-Legendre panels; finite parts by fitting polynomial plus e^-x polynomial
asymptotics; test integrals exact to 1e-14). Groups 1-7 regularized in the engine's order (t then u) and in group 0's order (u then t):
- (p,q) = (0.7, 1.9): R_tu = 1.360061285577784, R_ut = 1.360061285577794, difference 1e-14, fit errors <= 1e-15.
- (p,q) = (2.3, 0.4): R_ut = 5.011805168245418, R_tu = 5.011805168245376, difference 4e-14, fit errors <= 7e-15.

**So summing the two parts' fibre symbols with the common tangential base points needs no correction term**, to 13-14 digits at both points. This
was not obvious: for f = g(ut) log t/(ut) the two orders differ by pi^2/6. The runs `fibre_chk*.log` used too coarse exponential-decay nodes and are superseded.


# Independent search A1c (offline, 2026-12-23)

# A1c: a different route for I1(0) (working file, 2026-12-23)

STATUS: STOPPED. VERDICT: NONE. No genuinely different route was found; every candidate is rejected with the evidence below.

> **CORRECTION (a1c, follow-up, 2026-12-23).** "Every candidate is rejected with the evidence below" overstates what was done.
> Candidate 4 was NOT fully tested. One slicing was derived by hand and never checked numerically or reported:
> take K = k1+k2+k3 as the last loop. With e3 removed, the rest is a planar ladder DB(K) with rungs k1,k2,k3. It is dual conformal at d = 4 and depends only on
> s = K^2 and B = K^2 - 2p.K. Its leading singularity 1/(sqrt(c^2-4)(B-s)R), with c = 2B-2-s and R^2 = (B-s)^2+4s, makes the outer
> measure dlog B dlog t_c (c = t_c + 1/t_c), and for c < -2 the parametrization N = v+1/v, c-2 = -N^2 makes B, s and R rational in (v,w).
> But I1 = J0[p.K] - 2 J0[p.k1] also needs 7-line integrals with e1 contracted, which may be elliptic at fixed K. STATUS: OPEN,
> hand-derived, unchecked. This is a derivation, not a route.
The parametric route of A1/A1b (two-root base function J5) remains the only live line.
Target: `i1PInt 0 = 5 zeta(5) - pi^2 zeta(3)/2 = -0.747274275175038722934...`
Scripts in this directory; run with `venv/bin/python <script>` (each < 1 min).
`reduc.py`, `common.py` are copies of A1's (path changed to this worktree); `common.py` re-checks U, F, Q against the momenta: True, True, True.

## 0. Literature fact (read, not relied on for the value)
Melnikov-van Ritbergen, hep-ph/0005131, App. C: their master I1 is exactly ours, (-1)<p.k2>/(D1...D8), same D's as `i1F`,
with I1 = C(eps)(-5 zeta5 + pi^2 zeta3/2 + O(eps)). They take it from Laporta-Remiddi 1996 (ref. [10]); it is not recomputed there.
Their own method for new masters (I10, I18) is a large-mass Taylor series in p^2/M^2 whose coefficients are vacuum integrals
evaluated by Gamma functions, then summed on shell with harmonic sums. See 4(b) for why that fails for I1.

## 1. Notation and structure used below
F = U*S - Phi, S = y0+...+y4 (electron parameters), Phi = 2-forest polynomial = Kirchhoff polynomial of G/(v0=v5) (massless graph).
Equivalently F = U * B^T A^-1 B (A = photon-loop matrix, B = sum of electron vectors). The graph closed by the external line is K_{3,3};
it is bipartite, so its girth is 4: every one-loop subgraph is a box, there is no triangle or bubble.

## 2. Ranking (best first) -- all candidates fail; see verdict
| # | Candidate | Quick test | Verdict |
|---|---|---|---|
| 1 | Other integrand of the same family (IBP, dims, dots, numerators) | argument + reducibility tests (3a) | rejected: every such integrand has letters in {U,F} of this graph |
| 2 | Known masters fix I1 by an exact d=4 relation | argument (3b) | rejected: I1 is the top-sector master; no lower-only relation exists |
| 3 | One-parameter deformation + DE | cut/sector analysis (3c), reducibility (`deform.py`) | rejected: every deformation brings elliptic/K3 sectors |
| 4 | Momentum / position space, sub-integrals, series | (3d) | rejected |
| 5 | New orders of the proved reductions | Cremona and linear changes (`crem.py`, `gram.py`) | nothing new; the nonlinear charts are A1b's |

## 3. Evidence

### 3a. Reducibility tests (compatibility graphs with Fubini over all orders; output = largest reducible variable sets)
| Polynomial set | Largest reducible sets | Script |
|---|---|---|
| {U,F} original | {5,6,7} only (photons) | `crem.py -` |
| {U,F} after Cremona y_s -> 1/y_s, all 256 subsets S | {5,6,7} for every S | `crem.py` -> `crem_all.log` |
| {U,F} in worldline/Gram variables (A_jj, overlaps; linear, unimodular) | {A1,A2,A3} only (= photons), with or without domain facets | `gram.py` |
| {F} alone (dotted scalars at d=4, or d=6: U^0) | {5,6,7} | `fonly.py` |
| {U, F + l y_i U}: mass l on line i (l a parameter) | electrons: {567}; photon i: the two other photons only | `deform.py` |
| off-shell {U, U S - x Phi} | {5,6,7} | `deform.py` |
| {U, Phi} (massless propagator graph) | ALL 8 | `xvar.py` |
| {Phi, S} (4-loop vacuum G/(v0=v5), electrons massive) | ALL 8 | `fonly.py` |
| {U, Phi, S} | 4 (one electron + photons) | `xvar.py` |
| 4-loop vacuum K_{3,3}, closing line a0: {a0 U + Phi, S + a0} / {a0 U+Phi, S} | 4 (+a0) | `v6.py` |
So the obstruction is exactly the mass term coupling U and S in F = US - Phi; neither the massless problem nor the glued vacuum graph has it.
No variable change of Cremona or linear type removes it.

### 3b. IBP (candidates 1 and 2, the coordinator's question)
- The certificate gives 2 I1 = (3d-13)/(d-4) J0 + lower (A1 `cert_i1.py`): I1 and J0 differ by lower masters, so the top sector has ONE master.
- Any top-sector integral X (any numerator, dots, any d) is X = r(d) I1 + lower. Its Feynman-parameter integrand is
  N * U^a * F^b with the SAME U, F (numerators and dots change only N and the exponents); compatibility graphs depend only on the
  polynomial set, and 3a shows {U,F} and {F} are not reducible beyond the photons. So X(4) is exactly as hard as I1(4).
- "Lower masters only to proved orders" is trivially met by X = I1 itself; the question is only X's value, which is no easier.
- A relation fixing I1(4) from lower masters alone would make I1 reducible, contradicting the single top master
  (A1's maximal-cut recursion: no M_n/M_1 singular at d = 4). Symmetric/antisymmetric numerators reduce with zero top coefficient.
- Gram-determinant (dimension-specific) relations: only 4 independent vectors (k1,k2,k3,p) in d = 4, so none.
- No IBP solver was written: the answer does not depend on the reduction.

### 3c. Deformations (candidate 3)
Cuts separating v0 from v5 (enumerated by hand): electron counts 1 or 3, so off shell (p^2 = -x) has thresholds x = 1 and x = 9;
the 3-electron cuts {e1,e3,e4}, {e2,e3,e5}, ... are sunrise/banana type: elliptic in x. Rejected.
Photon mass l on k2: the sector {e2,e3,e4,k2} (contract e1,e5,k1,k3: vertex classes {v0,v1,v3} and {v2,v4,v5}, all four kept lines
cross, p enters the first class and leaves the second; checked by hand) is a 3-loop banana with masses (m,m,m,l) at p^2 = m^2.
Four-mass 3-loop bananas are K3-type periods (literature, not computed here); this one degenerates only where p^2 hits a pseudo-threshold,
(m-l)^2 = m^2, i.e. l = 0 or 2m. Electron mass mu on e3: the same sector is a banana (m,mu,m,0); I expect it elliptic in mu
(sunrise-type curve, degenerate at mu = m) but did not compute it.
So every one-parameter path from an easy boundary to the target crosses non-polylogarithmic sectors, unless they decouple from I1's DE,
which needs an IBP reduction of a new massive family (not available). Lean cost of any DE route: proving the DE, boundary and
analytic continuation for ~50+ masters: far above the parametric route. Rejected.

### 3d. Momentum / position space (candidate 4)
(a) Sub-integrals: girth 4, so the smallest sub-integral is a box with >= 3 off-shell legs (weight 2 with a Kallen root);
the 2-loop subgraphs are LR's crossed vertex V (6 lines, genus 1 per A1b) or a 7-line double box with two off-shell legs.
(b) Taylor series in p^2 (MvR's method): rigorous here (only the hard region contributes, since every soft photon region is scaleless),
radius = on-shell point. But at p = 0 the graph is a tetrahedron with two subdivided edges; massive edges e2, e3, e4 form a Hamiltonian path,
e1 and e5 are in series with photons k1, k3. Coefficients are 3-loop vacuum tetrahedra with >= 3 massive lines (sixth-root-of-unity
constants, not Gamma functions), needed in closed form for all n. MvR succeeded for I10, I18 only because their vacuum graphs are Gamma functions.
(c) Gegenbauer: needs massless lines; with five massive electrons each propagator brings sqrt(K^2(K^2+4m^2)) and the last angular
integration is elliptic (Laporta, hep-ph/9404203, as reported by A1).
(d) 5-D picture: on shell, (p-K)^2 + m^2 = (P - K~)^2 with P = (p, m) null in 5-D and loops in 4-D; the graph is non-planar, so no
dual-conformal shortcut.

### 3e. Checks of the facts used
- `phichk.py`: U = Kirchhoff polynomial of G and Phi = U S - F = Kirchhoff polynomial of G/(v0=v5), by spanning-tree enumeration: True, True.
- All reducibility statements are exact computations (python-flint factorization); they are upper bounds on the letters (a set that is
  not reducible by compatibility graphs may still integrate by luck), which is why A1/A1b checked the letters that really occur.

## 4. Verdict and what I am unsure of
- NONE of candidates 1-5 gives a route. The obstruction is structural: the mass term in F = U S - Phi. Massless {U,Phi} and the glued
  4-loop vacuum {Phi,S} are each fully linearly reducible, but every representation of I1 inside its own IBP family keeps {U,F}, and
  Cremona, linear (worldline) changes, mass or off-shell deformations do not remove it.
- Non-parametric methods either need non-polylogarithmic sectors (DE in any mass or p^2), closed forms of massive vacuum tetrahedra
  for all n (Taylor series), or the genus-1 vertex V (Laporta-Remiddi, A1b now lists it OPEN, not rejected).
- Unsure: (i) whether the banana sectors really enter the DE of I1 in a deformation (needs an IBP reduction of a new massive family);
  (ii) the elliptic claim for the (m,mu,m,0) banana is expected, not computed; (iii) compatibility graphs can overstate letters.
- Recommendation: do not open a new line from this packet. If the I1 effort continues, the cheapest remaining options are A1b's base
  split and, as a check of feasibility only, Laporta-Remiddi's H1 (A1b section 5).


# Laporta-Remiddi route (A1c, offline, 2026-12-23)

# A1c: does the Laporta-Remiddi 1995 method work for I1? (working file, 2026-12-23)

STATUS (update 2): step 1 DONE (11-13 digits at 4 points; end-to-end I1 to 10 digits). Assumptions (A), (B) checked at max-cut level. Candidate-4 slicing: NOT rational (elliptic in its chart).
VERDICT: UNDECIDED, but leaning positive on the deciding question (step 2). A derived argument, with one numerical ingredient and two
assumptions, says sqrt(u(u-4)) does NOT survive in the TOTAL H1 (it is present in single cuts). Steps 3 and 4 were not started,
apart from a size basis.
Paper: `plans/a1b/laporta-remiddi-1995.pdf` (LR), read via pdftotext. Never put it in git.
Run scripts with `venv/bin/python <script>` (each < 1 min).

## 0. Set-up (derived; checked where marked)
V = crossed two-loop vertex of LR eq. (4) with the numerator p.k (k is the middle photon). Lines: k2 = k, e2 = q-k, e3 = p-q-r+k,
e4 = r-k, e5 = r, k3 = p-r. In Minkowski with m = 1: p^2 = 1, q^2 = -Q, P = p-q, P^2 = t, u = t+Q+1 = 2p.P, R^2 = u^2-4t = lambda(t,-q^2,1).
- Parametric form (`vert_red.py`, derived, NOT yet checked numerically): V1 = Int delta(1-sum a) N/(U F^2), F = A s + C with s = -t
  (Euclidean), A and U given in the script, N = N0 + N1 s.
- Gram of the externals: G(p,q) = -R^2/4 (exact). So every cut of V carries the prefactor R^(-1+2eps) (Baikov).

## 1. Step 1: dispersive representation. DONE, checked to 11-13 digits
**Representation (derived by hand, the code `imv.c` is the reference):** with the Euclidean V1 of `HVALUES.md` (measure d^4l/pi^2 per loop),
  V1(s,Q) = (1/pi) Int_4^oo dt ImV1(t,Q)/(t+s),  ImV1 = (2 pi/R) [ virt + tri + real + b + c1 + c2 ],  R = sqrt((t+Q+1)^2-4t).
- Cut (a) {e3,e4} (two-body, one variable x = p.l2 on [x-,x+]): the box with the numerator, reduced to (1-x) Box0 + triangles.
  virt = the Feynman-parameter part, tri = the two triangles, real = the soft part of cut (c) integrated analytically with a photon
  mass lambda on k3. The log(lambda) terms of (a) and (c) cancel analytically, so lambda never enters the code.
- Cut (b) {e3,k2,e5} (three-body, IR finite) = b. Cut (c) {e2,k3,e4} = c1 + c2, with c1 the eikonal-subtracted soft part.
  Three-body phase space: invariant mass M^2 of the pair in [1, (sqrt t - 1)^2], then x; angular averages <1/k.A>, <1/(k.A k.B)> in closed form.
  End-point values come from exact products (`imv_poly.py`), so nothing cancels catastrophically up to t = 1e16.
- Signs and factors are fixed by the check below. No constant was fitted.
**Numerical check (`imv.c` 128-bit double-exponential; `direct.c` = the parametric form of `vert_red.py` with a3 done analytically, 4-D DE rule):**
| (s, Q) | dispersion, n = 90 / 120 | direct, h = 0.04 / 0.03 | agreement |
|---|---|---|---|
| (1, 1) | -0.14987998086461 / -0.149879980864609 | -0.14987998086463 / -0.14987998086461 | 13 digits |
| (2, 0.5) | -0.295184348599162 / same | -0.29518434859917 / -0.29518434859916 | 12 digits |
| (0.5, 3) | 0.0766392645054435 / same | 0.076639264505409 / 0.076639264505442 | 11-12 digits |
| (1, -0.5) (q timelike, below threshold) | -0.49428954236762 / same | -0.49428954236669 (h=.05) / -0.49428954236763 (h=.04) | 12 digits |
(logs: `disp.log`, `direct.log`, `direct2.log`.) The direct value is limited by the 4-D double precision rule; the dispersion values
converge to 15+ digits.
**End-to-end check (numerical, not asked for):** the two outer integrals done on ImV1 directly (`imv outer`: dt/t and dQ with the
hyperspherical kernel of LR eqs. (14)-(15), including the -1 < q^2 < 0 strip) give I1 = -0.747274232 (N=35), -0.7472742732 (N=50), -0.74727427511 (N=60); target
-0.74727427517504: 10 digits at N=60, converging monotonically (N=70 running in the background, `outer.log`). So this ImV1 and its normalization are the right input for I1.

## 2. Step 2: letters of H1. Derived argument; one ingredient numerical
**Numerical (`baikov.py` exact; `maxcut_de.py`, agreement to 1e-14 and 1e-25 at (u,eps) = (7,0.13), (5.5,-0.21)):**
- On the six-line cut the Baikov polynomial in z = p.k is z^2 (u+2z)(u+2z-4)/4. It is independent of t.
- Put s = u+2z and K(m) = Int_0^4 (u-s)^(m-1-2eps) (s(4-s))^(-1/2-eps) ds (m = 1: numerator p.k; m = 0: scalar). Then
  dK(1)/du = -2 eps K(0) and dK(0)/du = [4 eps K(1) - (u-2)(1+6eps) K(0)]/(u(u-4)), exactly in eps.
- At eps = 0: K(1) = pi for every u, and K(0) = pi/sqrt(u(u-4)). So the maximal cut of V1 is pi/R with no sqrt(u(u-4)): the
  prefactor is ABSENT (this confirms the brief). a1b's line "the cut is a logarithm containing sqrt(u(u-4))" used an incomplete
  contour; on the closed cycle the cut is the constant pi.
- Canonical form on the max cut: g1 = K(1), g2 = sqrt(u(u-4)) K(0) give dg1 = -2 eps g2 dlog xi, dg2 = eps (4 g1 dlog xi - 3 g2 dlog(u(u-4))),
  with xi = (u-2+sqrt(u(u-4)))/2. So sqrt(u(u-4)) IS a letter of the family. It couples V1 to the scalar V0 only at relative order eps.

**Derived argument (parity under sigma: sqrt(u(u-4)) -> -sqrt(u(u-4))):**
1. V1 and V0 are finite at d = 4: no UV subdivergence, and a soft photon meets one eikonal line only. So in a common normalization eps^4,
   g1 and g2 start at eps^4 (weight 4). The coupling eps*g2*dlog xi reaches g1 first at weight 5 (derived from the eps-exact DE above).
2. IBP coefficients are rational. If sigma is odd ONLY on the scalar top master (normalization sqrt(u(u-4))), then the DE entries from
   g1 to every lower master are sigma-invariant, so they are dlogs of letters free of sqrt(u(u-4)), and so are all lower masters.
3. Then d(weight-4 part of V1) has no sqrt(u(u-4)), and neither has its discontinuity: H1 has weight 3 and its letters are free of
   sqrt(u(u-4)). Individual cuts contain it (cut (a) has log s_b with s_b = (xi^2-(u-2)xi+1)/xi, roots xi+-), so it cancels in the TOTAL.
**Assumptions:** (A) no master below the top sector has a leading singularity containing sqrt(u(u-4)). I checked only the 5-line Baikov
cuts (`baikov.py`), and they are constant, 1/z, 1/(u-t+2z) or 1/sqrt(quadratic in z) without u(u-4). (B) The family has a dlog
canonical form (no elliptic sector). Supporting evidence for both, read not computed: LR eq. (29) for the scalar, dH/dy = sum_i
(dL_i/dy) D_i, where all odd letters L1..L3 sit in the last entry and the D_i have only the K1..K12 letters. That is exactly the
parity structure of item 2 with an odd top master.
**Not established:** that H1's letters are K1..K12. They are only free of sqrt(u(u-4)). LR's eq. (29) only constrains the letters.

### 2b. Assumptions (A) and (B), checked at maximal-cut level (`sectors.py`, log `sectors.log`; exact, loop-by-loop Baikov)
- Only sectors with a cut in t contribute to Disc_t V: a sector without a t-cut has zero discontinuity and drops out of the system
  satisfied by Disc_t. So the elliptic equal-mass sunrise {e5,e4,e2} in the q^2 channel does NOT enter H1.
- All 14 non-factorizing sectors with 4 or 5 lines and a t-cut were enumerated: one chain with both lines cut and one free invariant z,
  the other loop integrated in closed form. In every sector the polynomial under the root has degree <= 2 in z, so the genus is 0.
  Every leading singularity (leading coefficient, residues at the zeros of the twist factors) is RATIONAL in (v,w). None contains sqrt(u(u-4)).
- The 3-line sectors with a t-cut are the sunrises {k2,e3,e5} and {e2,k3,e4} with masses (0,1,1): genus 0. The bubble {e3,e4} has
  sqrt(t(t-4)), which is rational in v. Two on-shell bubbles vanish (lambda = 0).
- One extra root appears, only as a discriminant (a possible letter, not a leading singularity): w(v^2-vw+1)(v^2w-v+w) = -Q v^2 w^2,
  i.e. sqrt(q^2). LR's K1..K12 do not contain it, so presumably it cancels as well. Not checked.
- So (A) holds and (B) holds for every sector that can enter H1, at the level of maximal cuts. The existence of a dlog form is
  inferred from this, not constructed. The parity argument of section 2 then gives: no sqrt(u(u-4)) in H1. To be tested against a1d's H1.

## 2c. Candidate-4 slicing (last loop K = k1+k2+k3), bounded test: FAILS in its chart (`sectors_K.py`, log `sectors_K.log`)
- Chart: N = v+1/v, B = N(v-w)(1-vw)/(vw), s = (2w-N)(Nw-2)/w. Exact checks: c-2 = -N^2 and R = N(1/w-w).
- The inner ladder DB(K) at fixed K, all 29 sectors: the top sector's leading singularity is rational (this confirms the hand derivation),
  but two 5-line sectors are not:
  - e2 (or, by mirror symmetry, e4) contracted: root of (v^2+1)(w^2+1)(v^2w^2+v^2-4vw+w^2+1), degree 4 in w;
  - e5 contracted, mirror of e1 contracted: root of w(v^2+1)(v^6w-5v^4w+4v^3w^2+4v^3-5v^2w+w), degree 3 in w.
  The second one is the TOP sector of the e1-contracted integral that I1 = J0[p.K] - 2 J0[p.k1] needs. Its fibre in w is genus 1.
- Verdict: in this chart the letters are not rational in (v,w), and the e1-contracted term is elliptic in w. Another chart was not
  tried. With step 1 done for LR, this slicing is not worth more time.
- (The "outer Gram (fixed)" line for e1+e4|e5+e2|k2 in the log is a tooling artifact: that sector has a free variable.)

## 3. Step 3: not started (H1 is derived by a1d; my side is HVALUES.md)
Expected shape (derived, unchecked): the outer measures are dq^2/R = dw/w (with q^2+1+t = sqrt(t)(w+1/w)) and a dlog in v, so with
rational letters each outer step is one mlib integration. Unknown: the letters in v after the w-integral, and whether they are positive
on the range.

## 4. Step 4: size, weak basis
A Lean proof needs: (i) the dispersion as a real integral. Take the parametric pushforward nu = C/A, so no contour is needed; t is the
ratio of the coefficients of s in F, as the brief says. (ii) H1 = rho as iterated integrals. That needs either the parametric DE in Lean
or the integrals done chart by chart. (iii) two outer integrals, one mlib kernel check per group each (measured: 256 -> 112 terms, 35 s,
5.2 GB). The basis I have: A1's 15,000 to 30,000 lines for a four-stage hyperlogarithm route. LR replaces two of its stages with mlib
steps but adds (i) and (ii), for which I have no measured analogue. Estimate: 10,000 to 25,000 lines, low confidence.

## 5. Next steps, in order
1. (done) Step 1. 2. (done) (A), (B) at maximal-cut level. 3. (done) candidate-4 bounded test.
4. Compare HVALUES.md with a1d's H1; if they agree, his H1 is the function and its letters decide step 2 for good.
5. H1 from the cut representation, Int dxi/xi of weight-2 functions, with its symbol; check K1..K12 and linearity in w with mlib's `gen.py`.

# Laporta-Remiddi route, real spectral form (A1d, offline, 2026-12-23)

# A1d: Laporta-Remiddi route for I1, real spectral form (working file, 2026-12-23)

STATUS: STOPPED, INCOMPLETE. Step 1 is derived, and rho was checked numerically against the independent cut values to 3-4 digits.
Step 2 (an explicit H1) was NOT obtained. Steps 3 and 4 were not done (a1c has the outer integrals numerically to 12 digits).
VERDICT: the spectral function is confirmed by two independent methods. The parametric route to an EXPLICIT H1 is blocked
in the charts tried: no linearly reducible order (section 2). No Lean plan can be sized from this packet.

## 0. Conventions (derived, exact; `polys.py` checks them symbolically)
- Lean: i1PInt 0 = Int_Delta7 (-Q) U^-1 F^-2 = I3 := Int d^4k1 d^4k2 d^4k3/pi^6 (p.k2)/prod D, Euclidean, p^2 = -1.
- Outer loop = {electron y0, photon y5}. Write q for the outer ELECTRON momentum (p-k1 in Lean labels), so
  x := q^2+1 (Euclidean), s := (p-q)^2 = k1^2 (outer photon). Then I3 = Int d^4q/pi^2 V(s,x)/(x s).
- V = Int d^4k2 d^4k3/pi^4 (p.k2)/(6 lines) = Int_Delta5 (N/U) F^-2 (Gamma(2) = 1, U^0), params
  a1:e2 (q-k2), a2:e3 (q-k2-k3), a3:e4 (p-k2-k3), a4:e5 (p-k3), b2: photon k2, b: photon k3.
  F = U*(a1+a2)*x - B^T adj B, N = p.(shift of k2) = (x-s) al/2 - ga, linear in s and INDEPENDENT of b2.
- t := -s (dispersion variable, threshold 4 = two electrons). u := t + x (= LR's t+q^2+m^2 with LR q^2 Euclidean),
  R^2 = lambda(t,-q^2,1) = u^2 - 4t.

## 1. Step 1: real spectral form of V (derived; numerics in progress)
- F, U, N are linear in b2 (photon k2): F = F0 + b2 F1, U = U0 + b2 U1, N independent of b2. Exactly (`polys.py`):
  W := U0 F1 - U1 F0 = -Y+ Y-, Y(r) = ga - r al, with t = P M, x = P + M - P M (P = 1+X, M = 1+Z: t = (1+X)(1+Z), x = 1-XZ,
  u = 2+X+Z, R = |X-Z|). The b2 integral is closed form: Int_0^oo db2/(U F^2) = U1 log(U1F0/(U0F1))/W^2 + 1/(F0 W)
  (stable form `vnum.py`: U1/(U0F1)^2 phi(W/(U0F1)), phi(y) = (log(1-y)+y/(1-y))/y^2).
- Coefficients of s: A0 = a3(a1+a2) >= 0, A1 = a2(a3+a4) >= 0, so F0, F1 have positive s-slope.
- **Real spectral form, no derivative (exact change of variables nu = C/A, coarea):**
  V(s,x) = Int dnu [rho_a(nu,x)/(s+nu) + rho_b(nu,x)/(s+nu)^2], rho_a = Int delta(F_t) N1/(U A), rho_b = Int delta(F_t)(N0-N1 t)/(U A),
  F_t := F at s = -t, N = N0 + N1 s, N1 = -al/2. Solving delta(F_t) for b2 (Moebius): b2* = -F0t/F1t > 0. Both are absolutely
  convergent 4-dim integrals (pinch where F0t = F1t = 0 is codimension 2 with a 1/r integrand).
- **Single spectral function** rho = rho_a + d rho_b/dt (V = Int rho/(s+t), the true Im V/pi). With b2 integrated first:
  rho(t,x) = Int_{a1..a4,b} [ N U1/W^2 (th(F1t<0) - th(F0t<0)) + N delta(F0t)/W ]   (all at s = -t).
  Checked pointwise against -Im V(-t+i eps)/pi at eps = 1e-4 (`dbg6.py`, 4 digits). The b integral is closed form (`rhonum.G`,
  checked against mpmath quadrature to 1e-15, `dbg1.py`). The remaining 3-dim integrand has a PRINCIPAL-VALUE pole on the
  surface Res_b(F0t,F1t) = 0 (b0 = b1), and jumps where b0, b1 cross 0: rho is a conditionally convergent integral in this form.
- Chart (exact, `chart.py`, measure checked `chartchk.py`): a = (mu(1-pq), p(1+q mu), q(mu+p), 1-pq), J = (mu+p)(1+q mu)(1-pq),
  p > 0, 0 < q < 1/p, mu > 0. All break loci are low degree: in mu the roots of f00 (quadratic), f10 (linear), Res (quadratic);
  f01 ~ (mu+p)^2 (q^2+(2-t)q+1), f11 = x(mu+p) > 0. Singular curves in (p,q) and points in p: `land.py`, `land2.py`.
- Numerical rho: `rho3.py` (PV by mirrored tanh-sinh windows, root polished in long double, all breakpoints).

- **Numerical check (CHECKED to 3-4 digits):** `HVALUES.md`. rho agrees with a1c's ImV1/pi (sum of cuts, 20 digits) at 5 common
  points, to within 1e-4 to 5e-4 (my quadrature spread). rho(3.8, 2) = 0 exactly (threshold). Normalization and sign agree.
- Precision limits (measured): rho3 stalls at about 3e-4. It contains a 1/r ridge at the corner (p, pq) = (p-, 1), p- = (t-2-sqrt(t(t-4)))/2,
  and PV poles near mu = 0 that need long double (`dbg18`-`dbg23`). I did NOT do a direct V-vs-dispersion check at 10 digits;
  a1c did one (11-13 digits).
- Recommendation for Lean: use the two-piece form (rho_a, rho_b) with kernels 1/(s+nu) and 1/(s+nu)^2. It is an exact
  change of variables, absolutely convergent and with no derivative. The single-rho form is a conditionally convergent PV integral.

## 2. Step 2: explicit H1 - NOT obtained (measured obstruction, upper-bound tests)
Compatibility-graph reductions (`reduc.py` of a1c), all exact:
- Original parameters with (P,M) (`red1.py`): only b reduces (25 letters, nonlinear in every a_i).
- Chart (p,q,mu,be) with (P,M) or (v,w) (`red2.py`, `red3.py`): be reduces, then q, mu and p each carry 1-4 quadratic letters
  (in (v,w): 24 letters, 15 nonlinear in v).
- The pieces split by the F1 and F0 roots (`red4.py`): one step each.
- Outer-first, (X,Z) integrated with the inner variables (`red5.py`, chart (p,q,om,ze)): the F1 piece reduces in {q,om,ze,X} (4 variables,
  letters then quadratic in p and Z). The F0 piece (variables p,q,nu,ze) stops after 2. With F/U = g(x + h(1-pX)(1-pZ) + j(ze-X)(ze-Z))
  (`jj.py`, exact) in variables (p,ze,Q,h,j,X,Z) (`red7.py`): it stops after 2.
- Lean's 3-loop F with photon y6 deleted or contracted (`red8.py`): the deleted part reduces {y0,y4,y5,y7}; the contracted part {y5,y7}.
So in no chart tried do the inner variables integrate with linear letters. a1c reports that the cut integrands are genus 0 in (v,w)
and free of sqrt(u(u-4)). The cut route, not the parametric route, is where an explicit H1 should be sought. My parametric
data do not decide the sqrt(u(u-4)) question.

## Files
`polys.py` (V polynomials, exact checks), `chart.py`, `chartchk.py`, `bp.py`, `res.py`, `rho.py`, `rhonum.py` (G = b-integrated
discontinuity), `rhopv.py`, `land.py`, `land2.py`, `rho3.py` (rho), `vnum.py` (direct V, `V2` 120 ordered sectors: V(1,2) = -0.1498800
to about 5e-7), `red*.py` (reducibility), `run_*.log`, `cmp_*.log`. `ends.py`, `psi.py`, `d0num.py`, `f0lin.py`, `chart2.py`, `jj.py`: an earlier
endpoint formulation, NOT validated (d0num gives nan). The PDF text copy was deleted; the paper must never enter git.

# Split parametric route, function level: the complete version 1 (A1e, offline, 2026-12-23)

# A1e: the split parametric route for I1, function level (working file, 2026-12-23)

## 0. Status
**The derivation is complete and checked: the sum of all parts equals the target to 50 digits (int J3 = pi^2 zeta(3)/2 - 5 zeta(5) = 0.74727427517503872...;
difference 2e-59 at 50 working digits; derivation 1, with the golden chart. Derivation 2, section 4: 1.3e-41).** No constant was fitted in any step. All functions are exact (weights with zeta(2), zeta(3) terms), from an
exact integrator (`hy.py`); the six one-variable integrals at the end are evaluated numerically (50 digits).
Open: the Lean form (term counts of the grouped sums), and a way to PROVE the closed values of the last one-variable integrals (section 4).

## 1. Parts (values of int J3; i1PInt 0 = - total)
| part | what | value | closed form |
| --- | --- | --- | --- |
| A | group 0, order u, t, q, r; p=(q+1)r(r+1) | 42.115265818550136465 | 45/2 z5 + 19/2 z2 z3 (PSLQ, 48 digits) |
| B> | groups 1-7, order t, u, s, c; c>1; c-cut log(2(c-1))=0 | 5.900608481856620393 | not in alternating sums |
| B< | same, c<1 | 6.245710149022361289 | not in alternating sums |
| E1 | edge p->0, q fixed (c<1): regulators differ by c^4 | -30.986146489571142903 | -7 z5 - 12 z2 z3 (PSLQ) |
| C4 | corner q->oo, p fixed | -1.458840472725611155 | z5/2 - z2 z3 (PSLQ) |
| C6 | corner p,q->0 | -21.069323211957325367 | alternating sums |
| **sum** | | **0.747274275175038722934** | -5 z5 + 3 z2 z3 |
**The golden ratio does not survive in A's value** (it is 45/2 z5 + 19/2 z2 z3, numerically identified). B> + B< + C6 = -21 z5 + 13/2 z2 z3.

## 2. Corrections to A1b
- The common fibre regulator is right for the TOTAL (J5 total agrees with A1b's quadrature at two points to 12 digits), but A1b's separate values
  1.36006... and 5.0118... of groups 1-7 are wrong: each part has a principal-value pole at u=p/q, which `fibre_gl.py` ignored; both of its orders use the
  same grid, so they agreed with each other. Correct: J5[groups 1-7](0.7,1.9) = 2.944827934687713, (2.3,0.4) = 3.687164965258222.
- The corner p,q->0 is NOT the only place where the parts diverge. The parts diverge at all six edges of the (p,q) hexagon
  (p->0; q->0; p,q->0; p->oo; q->oo; both ->oo). The two charts use the same regulator at q->0, p->oo and p,q->oo, and different ones at p->0, p,q->0 and
  q->oo. Hence three corrections, E1, C6, C4. p=q (c=1) needs none.

## 3. Better partitions (function-level sizes; `grpscan.py`, `g2.py`; (terms, words) after each step)
Every group EXCEPT 6 integrates completely with rational letters linear in the variable, in the plain charts, with small sums; group 6 alone needs the c-chart.
Charts: 'x' y=(u,p,1,t,q), 'ut' y=(ut,p(1+t),1,t,q(1+t)), all variables on (0,oo). Best orders (first three steps; the fourth is one-dimensional):
0: x, u p q t: 30, 196, 128, 38 (against 35, 428, 6773, 1523 with the golden chart). 1: x, u p q t: 30, 134, 54, 13. 2: x, q t u p: 97, 615, 481, 86.
3: ut, u p t q: 73, 250, 98, 15. 4: x, u q t p: 58, 867, 478, 46. 5: x, u q t p: 16, 114, 151, 17. 7: ut, t q p u: 98, 784, 1447, 207.
Common orders: {0,1,2,3,4,5} x, q u t p. {1,2,3,4,5,7} ut, t q p u or q t p u. With the fibre (u,t) first: u t p q for {1,3,4,5,7}, u t q p for {1,2,3,4,5}.
Price: the regulators of different orders differ on faces of the 4-dimensional domain, so more corrections (section 4, in progress).

## 4. THE GOLDEN RATIO IS GONE: group 0 in the order u, p, q, t with exact gluing terms (`swap.py`, `base2.py`)
Universal region for both parts: u, t regularized at fixed (p,q); then p in (delta,1/delta) at fixed q, delta->0 first; then q in (eps,1/eps).
Swap lemma: FP(x then y) - FP(y then x) = sum over mixed rays x^sx = rho z, y^sy = rho of Reg int dz/z sum_k h_k(z)(-log z)^(k+1)/(k+1).
Only ONE mixed ray exists for each swap: (t->oo, p->0) and (t,q->0).
| piece | exact value (derived, not fitted) | terms of the last 1-D integrand |
| --- | --- | --- |
| A in order u,p,q,t | 21/2 z5 + 4 z2 z3 | 44 (sizes 30, 199, 130, 44) |
| S1: swap t,p | 11/4 z5 + 3/2 z2 z3 | 17 |
| S2: swap t,q | -2 z2 z3 | 1 |
| C3: c->oo, q fixed | 5/4 z5 - 11/2 z2 z3 | 18 |
| C4': q->oo, p fixed | -15/4 z5 - z2 z3 | 36 |
| E1': edge p->0 | -10.24230485026176680703391411 (numerical) | 75 |
| C6': corner p,q->0 | 117/16 z2 z3 + 67/16 z5 + (weight 4, alternating) = -6.371799822341514506 (exact, `fin01.py`) | 429+436 |
| B>, B< (groups 1-7) | 5.90060848185662, 6.24571014902236 (numerical) | 1047, 778 |
| **total** | 0.747274275175038722934428892170, target to 41 digits | |

## 5. Cut-off region and correction formulas (derivation 2)
Region: (u,t) regularized at fixed (p,q) (log-divergent ends, log 0 := 0); then p in (delta,1/delta) at fixed q, delta->0 first; then q in (eps,1/eps).
The same region is used for group 0 and for groups 1-7, so the regulator logs cancel in the sum. Corrections from the variables of the B chart to this region:
- E1' = -int sum_k f_k(c) (-2 log c)^(k+1)/(k+1),   f_k = coefficient of log^k(s) ds/s at s->0 (c<1).
- C3 = int dq sum_k g_k(q) (-(1/2) log(q+1))^(k+1)/(k+1),   g_k: c->oo, q fixed.      C4' = -int dp sum_k e_k(p) ((1/2) log(p+1))^(k+1)/(k+1),   e_k: q->oo, p fixed.
- C6' = int dz sum_k h_k(z) [(-log|1-z|)^(k+1) - (-log z)^(k+1)]/(k+1),   z=q/p, h_k: p,q->0.      B>, B<: cut 2|c-1|=1.
No correction at p=q (c=1).

## 6. What is checked and what is not
- DERIVED: all functions and edge coefficients (exact arithmetic); closed values of A, S1, S2, C3, C4', C6'. NUMERICAL: B>, B<, E1' (last one-variable integrals). Total 0.7472742751750387229344288..., diff 1.3e-41.
- Edge coefficients of the two parts cancel to 1e-36 (`chk3.py`). Inner function J5=A+B: exact 0.0321680190355220890 at (0.7,1.9), 0.0191674496902421713 at (2.3,0.4);
  direct 2-D quadrature of the density (`chk4.py`, no engine, h=0.1): 0.032168019048, 0.0191674496906 (9-10 digits). The separate values of the parts have no independent quadrature.
- `chk2.py` had a stale chart map after the base point of c was moved, and gave a wrong sum (-6.35) on a rerun; corrected 2026-12-23, the pickles and totals were not affected.
- OPEN: B> + B< + E1' + C6' = -63/4 z5 + 6 z2 z3 is true to 40 digits but NOT proved. It is a relation among 555 words over {0,1,-1,1+y^2} (`finB.py`); shuffle, inversion, y->y^2 and the
  alternating table do not reduce it (`lev4*.py`: 1, 8, 39 free symbols left at weights 3, 4, 5).

## 7. Constants Lean would need for v1
Iterated integrals on letters {0,-1} up to weight 5 (the library has up to 4); alternating sums with letters {0,1,-1} up to weight 5, including Li4(1/2), log 2 (they cancel in the total); the open relation above.
No golden-ratio constants.


# A cheaper version: weight one after one integration by parts (A1f, offline, 2026-12-23)

# A1f: a cheaper version of the split parametric route for I1 (offline, 2026-12-23; working file)

Status words: DERIVED (exact computation), NUMERICAL (digits given), ASSUMED. No constant is fitted here.

## 0. Checked improvements, newest first
- **(N-8) EXACT OBSTRUCTION for I1' = I1 - C0 after its convergent t-step (third task; `ip1.py`..`ip7.py`, data `data/ip1.pkl`, `data/ip6_RZ.pkl`).**
  * t-step, chart ut, y=(ut,p(1+t),1,t,q(1+t)): 37 -> 882 terms, 170 words (weight 2, plus zeta(2)); prefactors have simple poles only.
    CHECKED: the result F(u,p,q) at (0.7,1.9,0.45) equals direct quadrature over t to 20 digits (0.01043905316233687881; `ipchk.py`, a1e's `ev.py`).
  * F = sum_{k=1..9} R_k Li2(1-z_k) + rest. Nine letters are quadratic in u; each occurs ONLY in the words z_k (x) L_k of one dilogarithm with ONE rational
    coefficient R_k (DERIVED: all words of each L_k proportional). z_k are ratios of linear letters (N=u+p+q+1, M=upq+pq+pu+qu, p+u, p+u+1, u+1, p+q, pq+p+q, p, q, p+1, q+1):
      k  L_k (1-z_k = +-L_k/den)                      z_k                                   interior poles of R_k     divergent rays (of 120)
      1  u^2pq+u^2p+u^2q+2upq-p^2-pq-q^2-p-q   (p+1)(p+q)(q+1)(u+1)/(N M)               u=1, uq=p, up=q           64
      2  u^2pq+u^2p+u^2q+3upq+uq^2+up-p^2+uq   p(p+q)(q+1)(u+1)/(N M)                   uq=p                      20
      3  u^2pq+u^2p+u^2q+p^2                   (p+1)M/((p+u)(u+1)(pq+p+q))              u=1, uq=p                  5
      4  u^2+up+2u+2p+q+1                      (p+u+1)N/((p+q)(p+u))                    none                       6
      5  u^2pq+u^2p+u^2q+upq+up+p^2+uq+pq      pM/((p+u)(u+1)(pq+p+q))                  none                      27
      6  (cubic in u)                          (p+u+1)N M/((p+1)(p+q)(p+u)(q+1)(u+1))   none                       3
      7  (quadratic, 18 terms)                 pN M/((p+1)(p+q)(p+u)(q+1)(u+1))         none                      27
      8  (quadratic, 18 terms)                 qN M/((p+1)(p+q)(q+1)^2(u+1))            none                      15
      9  (quadratic, 20 terms)                 (pq+p+q)N M/(p(p+1)(p+q)(q+1)^2(u+1))    none                      68
    Z1, Z2 are a1e's two; Z3..Z9 are NEW and come from the t-integral of R_{a0} log(a6/(a2 a4)), the part of C0 that a1e's partition did not have.
  * Every R_k Li2(1-z_k) diverges (log or log^2: slopes 0 and -0.07) on the rays listed, and their sum D diverges on 82 of 120 rays and has nonzero residues at
    u=1, uq=p, up=q (NUMERICAL, `ip6.py`, `ip7.py`). So no split "dilogarithms + rational rest" is convergent as it stands.
  * No functional equation removes an L_k (each appears in one symbol term z_k (x) L_k only), so a convergent version needs AT LEAST nine subtractions W_k,
    each matching Li2(1-z_k) on its rays and poles. In the a6 chart Z1 becomes linear (1-z1 = c(xy-1)/(xy-c)), but other letters of F are quadratic in all of x, y, c (`ip3.py`).
  * Restrictions useful for W_k: on uq=p: z1 = q(p+1)/(p(q+1)), z2 = q/(q+1), z3 = q(p+1)/(pq+p+q); on up=q: z1 = p(q+1)/(q(p+1)); on u=1: z1 = 2(p+1)(p+q)(q+1)/((p+q+2)(2pq+p+q)),
    z3 = (2pq+p+q)/(2(pq+p+q)). All products of linear letters, so the POLE part of each subtraction is u-independent and cheap; the RAY part is the open work.
- **(I-7) a_0 is absorbed by an absolutely convergent piece: I1 = C0 + I1'.** (task: every part absolutely convergent)
  C0 = R_{a0} log(a0 a6/(a2 a4)), because **a0 a6 - a2 a4 = a8^2** (DERIVED, sympy; a2 = the cubic letter, a4 = (y0+y1+y2)(y2+y3+y4)(y0+y1+y3+y4)).
  So C0 = R_{a0} log(1 + a8^2/(a2 a4)): the pole of R_{a0} at a8 = 0 (= uq-p in the ut chart) is removed exactly, and power counting on all 720 primitive
  rays with entries 0..3 gives slope >= 0.99999 (NUMERICAL, `c0.py`): C0 is absolutely integrable. I1' = I1 - C0 contains NO log a0
  (coefficients: a6: R6-R0; y2+y3+y4, y0+y1+y2, y0+y1+y3+y4, a2: R_l+R0) and is absolutely integrable as a difference.
  I1' integrates in t first in chart ut, y=(ut,p(1+t),1,t,q(1+t)): 37 -> 882 terms (170 words, 16 prefactors) (`tf.py`). This is the convergent first step.
  OPEN: C0 itself integrates in NO tested chart (x, ut: all 24 orders; a6 chart regions A, B with fibres ut and x: all 96 orders fail at the first step, `sp1.py`, `tq.py`);
  no constant direction makes a0 and a6 linear at once (`lines2.py`).
- **(N-7) Negative results for the new task** (all exact linear algebra on leading forms, `ct1.py`..`ct5.py`):
  * No product counterterm h (library of 52 letters: I1 letters and poles, all subset sums, factors of the v-table, binomials) gives log(a6/h) -> 0 on all
    70 divergent rays of R_{a6} AND on a8 = 0. Minimal conflict: rays (1,0,0,0,1), (0,2,2,2,1), (2,1,1,2,0) together with a8 = 0. Rays alone: solvable.
  * For a0 WITHOUT a6 there is none either, even without the surface: minimal conflict (0,2,2,2,1), (1,2,0,0,2), (2,1,1,2,0). With a6 there is the solution C0 above (its uniqueness in this library is NOT checked; an earlier version claimed it).
  * Idea 1: all eleven letters in the a6 chart: the scan `xyc2.py` was stopped after 45 of 192 jobs; all 45 fail at the first step. (C0, which contains a_0 and a_6, was scanned
    completely, 192 jobs, `sp1.py`, and always fails at the first step.) CORRECTED: an earlier version said 'every order'.
  * Idea 2, rational potential: R_{a6} = v(phi) with phi rational is impossible: R_{a6} on the v-line has nonzero residues, also at roots of quadratic factors (`phi6n.py`).
    The general freedom is w -> w + w', w'^i = eps^{ijklm} d_j y2 d_k delta d_l beta d_m psi (divergence free, tangent), one free function psi; killing log a6 is a
    first-order PDE for psi. Not pursued.
  * Idea 4 (one-sign parts) does not help: a sum of +oo and -oo parts is undefined, and R_{a6} log a6 changes sign at a8 = 0 (simple pole).
  * I1' (no a0) in the a6 chart (regions A, B; x or y first; fibre ut): t integrates (35-54 -> 753-1114 terms), the SECOND step fails in all 24 orders (`i1p.py`, `i1p.log`).
    So after the convergent t-step a split (idea 5) is unavoidable in every chart tested.
- Idea 5 data. L13 (numerator of 1-z1) on the interior pole surfaces: u=1: (p-q)^2; uq=p: q(q+1)(1-u)(1+u)^2; up=q: p(p+1)(1-u)(1+u)^2 (DERIVED).
- Interior pole surfaces after t (for idea 5): R1 has poles u=1, uq=p, up=q; R2 only uq=p. On them z1, z2 are products of letters linear in each variable:
  u=1: z1 = 2(p+1)(p+q)(q+1)/((p+q+2)(2pq+p+q)), 1-z1 = -(p-q)^2/(..);  uq=p: z1 = (uq+1)/(u(q+1)), z2 = q/(q+1);  up=q: z1 = (pu+1)/(u(p+1)).
  In the a6 chart z1 = xy(1-c)/(xy-c), 1-z1 = c(xy-1)/(xy-c): all letters linear in each of x, y, c.
- **(I-6) MAIN IMPROVEMENT. All double poles go away by ONE integration by parts, before any electron integration, and the density drops from weight 2 to weight 1.**
  Let v = (y2+y3) d/dy4 + (y1+y2) d/dy0. Then v(delta)=0 and v(alpha)=v(beta)=(y1+y2)(y2+y3), and v commutes with the reversal y -> (y4,y3,y2,y1,y0). With
  K = y2/(2(y1+y2)(y2+y3) delta) (Gb/beta + Ga/alpha):   **J3 = I1 - div(K v),  I1 = sum over 11 letters l of R_l(y) log l(y)** (weight ONE).
  All R_l have only simple poles. The 11 letters are positive: y0+y3, y1+y4, y0+y1+y2, y2+y3+y4, y1+y2+y3, y0+y1+y3+y4, y0y1+y0y2+y0y3+y1y3+y2y3 and its
  mirror, a_0, a_2, a_6 (table `i1LastAffine`). The logs of a_8, a_10..a_13 and all dilogarithms cancel. DERIVED (`flow2.py`, data `data/I1.pkl`: letter -> (num, den));
  identity NUMERICAL to 30 digits at one point. By parts is one-dimensional: y0=a+m(y1+y2), y4=b+m(y2+y3).
  So int J3 = int I1 + 2 int B3, B3 = K (y2+y3) at y4=0 (3-dim, weight 2). Power counting on all rays with entries 0..2: no divergent ray for I1 or B3 (`ray2.py`, NUMERICAL slopes).
  Values (`genc.py`, `run.sh`, NUMERICAL): int B3 = -1.1800269650110913 (three grids agree to 16 digits); int I1 = 3.107328192898, 3.107328204379 (h=0.15, 0.12) against
  the value 3.107328205197 = target - 2 int B3: the total agrees with the target to 9 digits.
- **(I-6b) Function-level sizes with I1** (`w1.py`, engine `hy.py`; (terms, words, prefactors) after each of the first three steps; plain charts, letters linear, no c-chart):
  log a_0 alone, chart ut, order u,p,t: (63,33,4), (222,116,4), (28,19,2).   The nine letters other than a_0 and a_6 together, chart ut, order q,u,p: (452,121,7), (565,168,4), (44,25,2);
  chart x, order u,q,p: (445,109,7), (514,166,4), (41,25,2).   Compare groups 1-7 now: 293, 7833, 7483, 1047 and 328, 6959, 8306, 778.
  **Ten of the eleven letters (all but a_6) integrate TOGETHER, chart x: y=(u,p,1,t,q), order u,q,p,t: (38,10,10) -> (470,111,7) -> (531,171,4) -> (40,24,2)**
  (terms, words, prefactors; `a0b.py`, set 'n6'); same in order q,u,p,t, and in chart ut. All letters rational and linear; no c, no square root, no golden letter.
  log a_6 alone fails in every order of charts x and ut (`a6.py`: quadratic letter in u, p or q). It integrates in the chart (`xyc.py`)
  p+1=x/c, q+1=y/c, u+1=(x+y-2c)/(1-c) (0<c<1; then M=xy-c, N=x+y-2c, up-q ~ x-1, uq-p ~ y-1, L13 = xy-1), region A: y=1+e, c=1/(1+g), x=c+f,
  order t,f,g,e: 6 -> 282 -> 1415 -> 205 terms, last letters e, e+-1, e+2, 2e+1; region B: y=1/(1+e), c=y/(1+g), x=1+c-y+f: 6 -> 288 -> 1509 -> 247 (adds e^2+e+1).
  OPEN: the a_6 part and the other part diverge separately (log divergence on ~70 rays, `split5.py`), so the two charts need gluing terms,
  and region A u B must be checked to cover the domain once. Not done.
- **(I-5) Symbol-level effect on groups 1-7 after t** (`ibpall.py`): 747 words with double poles become 99 weight-2 words with simple poles only;
  after u 289 weight-3 words (was 2112 of weight 4) plus the L13 part (6 words); after p or q 88-100.
- **(I-4) The square root sits in ONE dilogarithm, and only 96 weight-2 functions occur after the t step.** DERIVED at symbol level (`l13.py`, `tot_eo.py`, `restord.py`).
  After t, groups 1-7 have 747 words; the quadratic letter L13 occurs in 48 of them, all of the form [z (x) L13] (x) g with the single
  z = (p+1)(q+1)(p+q)(u+1)/(N M), N = u+p+q+1, M = u(pq+p+q)+pq, and N M - num = L13. So L13 enters only through Z = Li2(1-z), z > 0 on the whole range.
  The other 699 words are rational: order u, p, q in the PLAIN chart (no c, no c^2+1) gives 1243, then 32 words (prefactor 1/q; letters q, q+-1, q+2, q^2+q+1).
- **(I-1) Group 0 in the order u, p, q, t, on the SAME chart y=(ut,p,1-t,t,q)** (measure t; no r-chart, no square root). Symbol words after
  each step 205, 112, 10, 0; function level (engine `hy.py`, `fA.py`): 35, 279, 201, 44 terms, or order u,p,t,q: 36, 280, 201, 16 with one prefactor 1/q; letters after q: t, 1-t only. So no golden ratio and no double pole at p=q; the current order u,t,q,r has 344, 2006, 433.
  DERIVED at symbol level (`g0ord.py`, all 24 orders). NOT yet done: the gluing terms, because groups 1-7 need t first.
- **(I-2) Rows instead of log groups.** The four rows R_r L_r of the proved kernel (`i1TwoPhotonKernel_eq_fourAffine`) are each of ONE SIGN, so they can
  be split and integrated in any order by Tonelli. Power counting over all rays with entries 0..2 in (y0..y4,X) (`rows6.py`): rows 0 and 2 have
  no divergent ray; rows 1 and 3 have one each, y0 -> oo (ray (0,1,1,1,1,1)), where only their sum converges. NUMERICAL slopes.
- **(I-3) Each row is a positive rational integral** (DERIVED from v0v6-v2v4=V8^2, v1v7-v3v5=V9^2, v3v6-v2v7=V12^2, v4v7-v5v6=V13^2; checked to 20 digits, `rat7.py`):
  row0 = 1/2 int_0^oo ds v0^2/(v10 v11 (v0 s+v2)(v4 s+v6)),  row1 = -1/2 int ds v1^2/(v10 v11 (v1 s+v3)(v5 s+v7)),
  row2 = -1/2 int ds v10/(v11 (v2+v3 s)(v6+v7 s)),  row3 = 1/2 int ds v11/(v10 (v4+v5 s)(v6+v7 s)). The double poles and the interior pole a8=0 disappear.
- Row 1 alone is linear in every variable in many orders of the F0 chart (306, 109, 18, 0 words; `rowscan.py`).

## Status of the six ideas (2026-12-23, a1f)
1. Other partition: counterterms R0 log h fail (no product of linear letters fits the 62 divergent rays; minimal conflicts listed above). SETTLED negative. The partition that works is I-6 (letters of I1).
2. By parts before the base integration: DONE as I-6 (one vector field, whole integrand; weight 2 -> 1, no double poles, boundary term 3-dim). Numerically checked.
3. Reflection symmetry / split at p=q: J3 = H + H^rev exactly, but the halves have a non-cancelling pole at delta=0 (new nonlinear letters). SETTLED negative. v of I-6 is reversal-invariant.
4. Other orders for group 0: u,p,q,t (I-1); a1e has adopted it with gluing terms.
5. log as an integral (rows as rational integrals, I-3): checked identity, but rows 0,2,3 stop at depth 2 in all plain charts and in 6000 of 10185 pencil charts (scan incomplete). Not fruitful.
6. Counts: the large steps are the u and s steps of groups 1-7 (7833 / 7483 terms); the c^2+1 and L13 letters enter only through one dilogarithm Z (I-4). With I-6 the largest step is 1415-1509 terms (log a_6), 531 for the other ten letters.

## Status of the second task (absolutely convergent parts), 2026-12-23
Not found. Settled: idea 1 (negative), idea 3 (negative for a6; positive for a0 = I-7), idea 4 (negative in principle), idea 2 (rational potential negative;
psi-freedom not pursued). Open: idea 5 (weight-2 subtraction after t) for I1', AND an integration chart for C0. In the a6 chart the poles of R1 are
x=1 (up=q), y=1 (uq=p), x+y=2 (u=1); W1 = Li2(c(y-1)/(y-c)) + Li2(c(x-1)/(x-c)) equals Z1 on x=1 and y=1 but not on x+y=2 (there xy-1 = -(x-1)^2).


# The cheaper version, continued: the boundary term B3 and the two dilogarithms (A1e, offline, 2026-12-23)

# A1e, version 2: I1 through a1f's I-6 (working file, 2026-12-23). Version 1 (complete, total to 41-50 digits): ROUTE-v1.md

Status words: DERIVED (exact computation), NUMERICAL (digits given), OPEN. No constant is fitted.

## 0. Status
Not complete overall. New exact results: E-1 (section 1), the domain check (section 2), and B3 DONE (section 3c: an absolutely convergent split, value to 130 digits). Open: the Z part (section 4, a1f).

## 1. (E-1) After t, everything except TWO dilogarithms is rational (DERIVED, `z1.py`, `z2.py`)
Chart ut, density I1 without the letter a_0, t integrated at fixed (u,p,q) (log t := 0 at the ends). Collected by WORD the result has 112 weight-2 words and zeta(2); all coefficients have simple poles.
Every quadratic letter sits in one of two terms R1 Z1, R2 Z2, one rational coefficient each (all 12 words checked to be proportional):
- Z1 = Li2(1-z1), z1 = (p+1)(q+1)(p+q)(u+1)/(N M);   Z2 = Li2(1-z2), z2 = z1 p/(p+1);   N=u+p+q+1, M=u(pq+p+q)+pq.
- R1 = L13 (..)/(2(p+1)(q+1)(u-1)(uq-p)(up-q) N M),  R2 = L' (..)/(2u(p+1)(q+1)(p+q)(uq-p) N M);  L13, L' = numerators of 1-z1, 1-z2 (`Zcoef.pkl`).
- In a1f's coordinates p+1=x/c, q+1=y/c, u+1=(x+y-2c)/(1-c):  **1-z1 = c(xy-1)/(xy-c),  1-z2 = c(xy+y-cy-1)/(xy-c)**: linear in each of x, y, c.
So a_6 needs the new chart only for this 3-dimensional weight-2 term (2 dilogarithms), not for a 4-dimensional one.
- All divergent rays of R1 Z1 and R2 Z2 in (u,p,q) have slope 0 (logarithmic); on every one of them z1, z2 become a product of LINEAR letters, 1 or 0 (`z2.py`).
  Hence a subtraction by weight-2 functions of linear letters is possible in principle (more freedom than logs times R in 4 dimensions). OPEN; interior poles u=1, uq=p, up=q also need it.

## 2. Domain (DERIVED)
c=(u+1)/(u+1+p+q) in (0,1), x=c(p+1), y=c(q+1) is one to one from (0,oo)^3 onto {0<c<1, x>c, y>c, x+y>1+c}; region A = {y>1} = {uq>p}, region B = {y<1} = {uq<p}: disjoint, together everything
except the null set uq=p. In A (y=1+e, c=1/(1+g), x=c+f): p=f(1+g), q=e+g+eg, u=(f+e)(1+g)/g.  In B (y=1/(1+e), c=y/(1+g), x=1+c-y+f): q=g, p=(1+g)(e+f(1+e)), u=f(1+e)(1+g)/(e+g+eg).
- Z part in a1f's chart, after t (`z3.py`; (terms, words, prefactors) after each step; regions with x first): A, order f,g,e: 25 -> 463 -> 80, or g,f,e: 25 -> 334 -> 95; last letters e, e+-1.
  B, order g,f,e: 34 -> 799 -> 171, or f,g,e 34 -> 816 -> 174 (y first: 45 -> 918 -> 116); last letters e, e+1, 2e+1, e^2+e+1. Other orders fail (quadratic letter).
- The RATIONAL rest (10 letters after t minus R1 Z1 - R2 Z2) does NOT integrate in that chart (`x2.py`: 3 (A) or 5 (B) letters nonlinear in f, g or e in all six orders;
  in x,y,c they are u+p+1 -> x-c-c^2+cy and up+u+p -> c^2-2cx-c+x^2+xy). It does integrate in the plain chart. So the two pieces live in different charts.

## 3. The boundary term B3 (3-dim, weight 2): chart obstruction (`b3l.py`, `b3c.py`, `b3m.py`, `b3n.py`)
y2=1, y4=0, (a,b,c)=(y0,y1,y3). Input 96 terms, 60 words, 17 letters; one quadratic letter, linear only in b. After b (230 terms, 150 words) three bad letters remain,
in projective (y0:y2:y3): C1 = y0y3+y0y2-y2^2, C2 = y0y3+y3^2+y0y2, Q2 = y0y3(y0+y3)+y2(y0^2+y0y3+y3^2) (cubic, double point [0:1:0]).
No chart of a family of 55 rational maps (monomial maps composed with a/(1+c), a c/(1+c), a(1+c), ...) or the pencil through [0:1:0] or [1:0:0] (common point of C1, C2, Q2)
makes all three linear in one variable: always exactly one stays quadratic. OPEN: a Cremona map, or splitting B3 by words (then gluing).

## 3b. B3 at function level after the b-step (coordinator's idea 4: SETTLED) (`b4.py`, `b5.py`, `b9.py`, `b16.py`)
Variables y2=1, y4=0, (a,b,c)=(y0,y1,y3); the engine density is 2 B3 (2 int B3 = -2.3600539300221826, a1f's quadrature).
- After b (230 terms, 150 words): **G = W1/(a c (c+1)) + W2/(a (c+1)(ac+a-c))**, with W1, W2 PURE weight 3 (plus zeta(2) times weight 1); 103 and 99 words. DERIVED.
- Q2 = a^2c+ac^2+a^2+ac+c^2 enters ONLY through one dilogarithm: Q2 = (a+1)(c+1)(a+c) - (ac+a+c), so zeta-1 = Q2/(ac+a+c) with
  **zeta = (a+1)(c+1)(a+c)/(ac+a+c)**; all Q2 words are [x (x) Q2 (x) g] with x running over the letters of zeta (16 words in W1 and in W2).
- C1 = ac+a-1 = a(c+1)-1 sits only in the middle slot (4 words in W1, 8 in W2): the dilogarithm of xi = a(c+1). C2 = ac+c^2+a only in the last slot (16 words, W2), a log.
  No word contains both Q2 and C1, and none contains both C1 and C2.
- Checks: the input density against a1f's B3 at two points (20 digits); G against direct b-quadrature at (a,c) = (0.7,0.4), (2.1,1.7) (20 digits).
  G is regular on the pole curve ac+a-c=0 of W2 (numerical, both sides).
- Chart a=l, c=l t: words WITHOUT C1 (P1) integrate l first (159 -> 61 terms; then the letters are t, t+-1, 2t+1, t^2+t+1); the C1 words (P2, 15 terms) integrate t first.
  So each piece has an integration order, but the two orders differ, and each piece diverges alone (P1: up to log^4 at t->0, log^3 at l->oo).
- GLUING NOT RESOLVED. The swap lemma gives ZERO correction at all four corners at 0/oo and at the points where the pole curve l t+1-t=0 meets t=1 and t=oo (`b8.py`, `b11.py`).
  The first sum was invalid: the engine places a root by its sign at the base point, and the l-root (t-1)/t changes sign at t=1 (P1 had a spurious pole there, imaginary part 25).
  With splits at t=1 (P1) and l=1 (P2) the four pieces are -0.630511153680770228, -8.374478139945569469 (P1) and -5.220184643657643836, 14.876813896466189457 (P2),
  sum 0.651639959182205924 against -2.360053930022183: a missing -3.0116938892 (no small rational combination of zeta values). One check fails:
  P2 after t at l=1.5 gives 1.244 from the engine and about 5.59 from quadrature, though the quadrature has not converged. OPEN; the next step is a fast density evaluator to test each 1-step function.
Ideas 1-3 of the coordinator (second integration by parts, freedom in I-6, combination with I1) were NOT attempted.

## 3c. B3 DONE: an absolutely convergent split, total to 130 digits (`c1.py`, `c2h.py`, `c3.py`, `c4.py`, `c5.py`)
**2 int B3 = -2.36005393002218263095461310126167495556603745154194995484375014745194826358357310878151570878215235426847176389818814147330296922 (+-3e-130)**,
against a1f's quadrature -2.3600539300221826 (17 digits). No constant fitted; nothing glued; every piece converges absolutely.
- Why 3b failed (DIAGNOSED, `c0.py`): the words after b are based at a<<c; the substitution a=l, c=l t was read at the base point t->0, i.e. a>>c, without transporting
  the base. All four pieces disagree with direct evaluation at one point (e.g. P2<: 4.3618 against 2.6480). Not an order or gluing effect.
- Step 1, b first (230 terms, 150 words): G = W1/(a c (c+1)) + W2/(a (c+1)(ac+a-c)) (section 3b).
- Step 2, by parts in a at fixed c, with w = a(c+1): W1 da/(a c(c+1)) and W2 da/(a(c+1)(ac+a-c)) = dlog(w/c) W1/(c(c+1)), dlog((w-c)/w) W2/(c(c+1)) (sign included). No boundary terms:
  W1(oo)=0, and log(w/c), log|1-c/w| vanish where W1, W2 do not. Integrand: -1/(c(c+1)) [log(w/c) dW1 + log|1-c/w| dW2], weight 3 with simple poles.
- The Q2 dependence is EXACTLY T = Li2(1-zeta) * Lam,  zeta=(a+1)(c+1)(a+c)/(ac+a+c),
  Lam = -1/(c(c+1)) [ (1/a + 1/(a+c)) log(w/c) + (2/a + (c+1)/(ac+c^2+a)) log|1-c/w| ]   (coefficients n_g read off the words, DERIVED).
- Counterterm S = Li2(1-(1+a+c)) * Lam = Li2(-(a+c)) * Lam. zeta = 1+a+c - ac/(ac+a+c), so zeta - (1+a+c) -> 0 on every divergent ray of the quadrant:
  T-S is absolutely convergent (numerical power counting over all rays with entries -3..3: no slope < 0.5, `c4.py`).
- R = (integrand) - T + S: all letters linear in w; w first: 1140 -> 109 terms (one-variable letters c, c+-1, c+2, 2c+1, c^2-c-1, c^2+3c+1; prefactors 1/c, 1/(c+1)).
  T-S: chart a=l, c=l t, t split by the sign on the ACTUAL range (t<1: t=g/(1+g); t>1: t=(1+g)/g); l first: 322 -> 495 and 322 -> 538 terms
  (letters g, g+-1, g+2, 2g+1, 3g+1, 3g+2, g^2-g-1, g^2+3g+1, 3g^2+3g+1).
- All end-log coefficients of the three final one-variable integrals are ZERO (exact): no regulator is used anywhere. Pieces: R = -7.5973693831934498810,
  T-S (t<1) = 6.0187901108875344484, T-S (t>1) = -0.7814746577162671984.
- Checks of the one-step functions against quadrature without the engine (`c4.py`, `c5.py`): T-S after l at t=0.6 and 1.8: 0.217767235655178863, -0.478917924446941961 (18 digits);
  R after w at c=0.4, 1.7: engine -3.9900487577470, -0.7006559549030; quadrature of G - (T-S) -3.9900487573, -0.7006559548 (10 digits, limited by the nested b quadrature, step h=0.08).
- Closed form: NOT identified (PSLQ against small bases with zeta5, zeta2 zeta3, level-3 Clausen values and golden-ratio polylogarithms finds nothing).
  The final letters carry golden-ratio and sixth-root constants; they must cancel against I1, since int I1 + 2 int B3 is the target.
- Lean cost of B3: 3 steps of at most 1,140 terms, then three one-variable integrals of 109, 495, 538 terms; one by-parts step in a (one dimension);
  NEW: constants with letters c^2-c-1, c^2+3c+1, 3g^2+3g+1 (golden ratio, cube roots of unity), unless the final sum is first reduced.

## 4. Gluing for version 2: what is needed (not done)
Pieces: (i) a_0 (needs t NOT first: chart ut order u,p,t,q, or x order u,p,q,t); (ii) the rational rest of the other ten letters (t first, plain chart);
(iii) R1 Z1 + R2 Z2 (t first, a1f's chart, regions A, B); (iv) B3. Each of (i)-(iii) diverges logarithmically (Z1 alone: 57 rays with entries in -2..2, `z2.py`).
- (i) against (ii): same chart up to fibre scalings, so the swap lemma (v1 `swap.py`) and a rescaling lemma (FP of int du/u under u -> s u changes by sum_k c_k log^(k+1) s/(k+1)) suffice. Computable.
- (iii) against (ii): the charts are not monomially related (c = (u+1)/(u+p+q+1)); the regulator difference is spread over the faces of the 3-dim fan (all divergent rays above).
  No exact formula yet. The clean alternative is a counterterm G_i of weight 2 with letters linear in BOTH charts and Z_i - G_i -> 0 on every divergent ray
  (on each ray z_i tends to a product of linear letters, 0 or 1, so G_i exists ray by ray; a global G_i is not constructed). That is a1f's "no regulated pieces" task.
So version 2 has NO total yet. Version 1 (ROUTE-v1.md) stays the only complete derivation.

## 5. Lean plan (for version 1, the only complete one; version 2 sizes for comparison)
Basis of the estimates: I7 took 18 files, 3,054 lines for three integration steps of at most 256 terms; a 256 -> 112 term step costs 35 s and 5.2 GB in the kernel.
That is about 5 lines per term of the input to a step. Term = (rational prefactor, word, coefficient) in the engine; mword objects were not counted.
| step | library theorem | terms in -> out | check |
| --- | --- | --- | --- |
| input = J3 on each chart | new: chart lemma (change of variables, the J3 table) | A 30; B> 293, B< 328 | ring identity |
| A: u,p,q,t | MwordFamily.expand_eq, MwordSum.integral, mwordInf_hasDerivAt per step | 30 -> 199 -> 130 -> 44 | small |
| S1, S2 (swap t,p and t,q) | NEW: swap lemma for regularized iterated integrals (one mixed ray each) | 17, 1 | small |
| B>, B<: t, u, s | same; the u step needs the PV pole u=p/q (NEW: principal-value step) | 293 -> 7,833 -> 7,483 -> 1,047; 328 -> 6,959 -> 8,306 -> 778 | 30x the I7 step: must be cut into ~30 chunks of 256 |
| corrections E1', C3, C4', C6' | NEW: cut-off change lemma (edge coefficients, MwordFamily.limit_reg) | 75, 18, 36, 162 words | small |
| last 1-dim integrals | mword_integral, hpl_eq_mwordK | 44 + 17 + 18 + 36 + 865 + 1,047 + 778 + 75 | |
Constants Lean needs: MZVs on letters {0,-1} up to weight 5 (the library has weight 4), alternating sums with letters {0,1,-1} up to weight 5 (Li4(1/2), Li5(1/2), log 2: they cancel),
and ONE unproved relation: B> + B< + E1' + C6' = -63/4 z5 + 6 z2 z3 over 555 words with letters {0,1,-1,1+y^2} (true to 40 digits; shuffle, inversion, y -> y^2 and the alternating
table do not prove it). No golden-ratio constants.
Estimate: about 36,000 terms in all, 5 lines per term: about 180,000 lines, of which 165,000 for the two B charts. The kernel memory of the B steps is the real limit.
Version 2 (if the gluing of section 4 is found): ten letters 38 -> 470 -> 531 -> 40 (a1f), Z part 25 -> 334 -> 95 and 34 -> 799 -> 171, so about 2,500 terms plus B3 and the gluing:
about 15,000 lines, steps all below 1,000 terms (4 chunks at most). New constants then: letters e^2+e+1 (sixth roots of unity) at weight <= 4 in region B.

# The split I1 = P + Q and the integration of P (A1h, offline, 2026-12-23)

# A1h: the blended counterterm for log q1, log q2 in I1 (offline, 2026-12-23)

Status words: DERIVED (exact computation), NUMERICAL, ASSUMED. Nothing fitted.

## 0. Current result: variant A (supersedes the first version with S = y0+y1+y2+y3)
a = y1+y2, b = y3, q1 = y0 a + y0 b + a b, K1 = q1 - y0y1, C1 = y4 q1 + y0y1y3 (a pole of R_q1), M' = K1 + y3^2 + y3y4 (already a pole of I1).

    phi = y3y4/M',   1-phi = (K1+y3^2)/M',   psi = y0/(y0+w),  1-psi = w/(y0+w)
    P = R_q1 { log q1 - phi log(C1/y4) - (1-phi) [ log(y0+y3) + psi log(y1+y2+y3) + (1-psi) log(y1+y2) ] } + mirror,   Q = I1 - P.

| variant | w | new poles in Q | new log letters in Q (same for all) | P at function level |
|---|---|---|---|---|
| **A** `Mp_b_B3` | y3 | y0+y3, y1+y4 (simple) | C1, y4, y1+y2 and mirrors C2, y0, y2+y3 | chart x, order y4,y0,y1: letters of the last variable only t, t+-1, 2t+1 |
| B `Mp_a_B3` | y1+y2 | none (but y0+y1+y2, y2+y3+y4 become DOUBLE) | same | as A (section 1) |
| C `Mp_y1_B3` | y1 | none, all poles simple | same | FAILS (quadratic letters in both charts, orders starting with y4) |

- Data: `data/Q_<variant>.pkl` and `data/P_<variant>.pkl`, format of I1.pkl (letter -> (num, den)); Q has 15 letters, no q1, q2, S, S', and no Sigma. I1 = P+Q checked at 4 points, 57+ digits (`mkv.py`).
- Convergence, DERIVED (`conv4.py`): every term is R_q1 * weight * (+-)log(1+x) with
  C1/(y4 q1) = 1 + y0y1y3/(y4 q1);  q1/((y0+y3)(y1+y2)) = 1 + y0y3/((y0+y3)(y1+y2));  (y0+y3)(y1+y2+y3)/q1 = 1 + y3^2/q1.
  log(1+x) <= 2 sqrt(x); all polynomials have coefficients >= 0; s(w) >= 1/2 on every ray of each common normal fan (21-29 rays, 48-69 cones). So P (each of the three terms) is absolutely integrable
  for A, B, C, and Q = I1-P is as integrable as I1.
- Multilinearity (`lin2.py`): in a1g's chart (a,b,x,w), region D>0, every new letter and pole of A, B, C (and mirrors) has degree <= 1 in each variable. For D<0 the same rescaled chart fails for
  y1+y2, y1+y2+y3, K1, which are in I1 already; in (A,B,p,q) all are multilinear in both regions.
- Also available with a Sigma pole: `Sig_b_B3` (phi = y4/Sigma), and `M_b_B3` (phi = y4(y1+y2)/(y1 Sigma + y2y4)).

### Answers to the coordinator's questions
- (1) yes: A, B, C. (2) yes: phi needs no Sigma pole, M' is a pole of I1; B and C have no new pole at all (B has double ones).
- (3) **C1 cannot be replaced by a2 or another letter of I1** (DERIVED, `noa2.py`; for phi's whose denominators are products of poles/letters of I1, C1, or sums of y's).
  Conflict: rays (1,1,1,1,0) (y4->oo) and (1,0,0,0,0) (y0->0). At y4->oo the letters with q1 in the leading form are C1, a2, a6 only, so without C1 (and without a6, not allowed in P) log a2 has weight 1 there.
  On y0->0, R_q1 has a log divergence, q1 -> y3(y1+y2), a2 -> y3(y1y2+y1y4+y2y4), and no other letter contains this quadratic factor, so the weight of log a2 must vanish identically on y0=0.
  But every denominator D has a top y4-coefficient that survives at y0=0, so the weight restricted to y0=0 still tends to 1 as y4->oo. Contradiction.
- log S -> log Sigma (idea a) fails: at y3->0 with y4 finite (ray (0,0,0,1,0)) R_q1 has a log divergence and (S/Sigma) log(S/Sigma) is not 0 there (`conv2.py`: s = 0).

## 1. Integral of P at function level (exact three steps; last step an exact one-dimensional integrand, evaluated numerically)
Chart x: y = (u,p,1,t,q); int P = 2 int P_half by the mirror. Engine `hy.py` (unchanged copy of a1e's), `gen4.py`, order q (y4), u (y0), p (y1), then t (y3).
| variant | (terms, words, prefactors): input, after q, after u, after p | int P_half (NUMERICAL, `last.py`) | quadrature (`pq.c`, h=0.04) |
|---|---|---|---|
| A | (10,6,3), (74,39,3), (1034,165,13), (255,57,6) | 1.9034917876685374598234148179038540696 | 1.9034917876685 |
| B | (10,6,3), (74,39,3), (1196,165,13), (303,60,6) | 0.0180707027102326554492188430253873626 | 0.0180707027101 |
- Letters after q: u, t, p, u+t, p+1, p+t+1, ut+pt+u+t, up+ut+pt+u+t, and ut+pt+t^2+u+t (quadratic only in t, the last variable); after u: p, t, t+1, p+1, p-t, p-t+1, p+t+1 and t^2-p-1
  (linear in p); after p: t, t+1, t-1, 2t+1. Weight at most 4. t-1 and p-t are spurious (F is analytic at t=1: imaginary part 0 below). Same letters for A and B.
  Prefactors after p (A): denominators t, t+1, 2t+1 only. Exact data of the 1-dim integrand: `data/F_A.pkl`, `data/F_B.pkl`.
- Checks: F_A(t=0.2) = -0.64048776367462760 against 3-dim quadrature -0.64048776367463; the last integral is taken on the ray t = s e^{0.6i}, its imaginary part is 1e-43 (it must be 0).
- **int P = 3.8069835753370749196468296358 (A), 0.0361414054204653108984376861 (B).**
- **int Q = int I1 - int P = -0.699655370140011 (A), 3.071186799776599 (B)**, NUMERICAL, only as good as int I1 = 3.107328205197064 (about 10 digits confirmed).
- OPEN: closed form of the last step. The engine stops there ("several constants at one scale"): in x = t/(1+t) the letters are 0, 1, 1/2, -1, so the constants are iterated integrals on {0,1,-1,1/2}
  of weight <= 5, not in the engine's table. The letter t-1 occurs in 50 (A) / 108 (B) terms and in no prefactor. No fit was made.
- Orders tried: variant C, all orders starting with y4 in charts x and ut, all fail (`gen4b.log`); first version (S, Sigma), all 24 orders in x and in ut, all fail (`pint_AB.log`).
  Reason S is bad: at q1 = 0, S = (a^2+ab+b^2)/(a+b).
- Numerical power counting, 8040 rays with entries -3..3, 400 digits (`rayschk2.log`): A, B, C: no divergent ray for P or Q (finite-scale slopes >= 0.9).

## 2. For a1g and a1f
Use `data/Q_Mp_b_B3.pkl` (A) or `data/Q_Mp_a_B3.pkl` (B): the full Q, format of I1.pkl. The extra terms alone are minus the entries of `data/P_*.pkl` for the letters other than q1, q2.
Q has NOT been integrated here in either region.

## 3. Separate counterterms for D < 0 and D > 0 (state 2026-12-23 late; D>0 search PAUSED by the coordinator)
Resume from here. Scripts: `h_reg.py` (bad cones per region), `convreg.py`/`convU.py` (fan proofs on a half space), `mkreg.py` (P, Q pkl), `regint.py`/`reg4.py` (exact P per region),
`pqn.c`, `pqt.c`, `qq.c` (quadrature), `possearch.py`, `possel2.py`, `both.py`, `both2.py` (D>0 weight searches), `negsearch.py`, `negG.py` (D<0 searches).
Region fan proof (DERIVED method): D < 0 <=> y1y3 > y0y4 <=> f(w) = w0+w4-w1-w3 > 0 in valuation coordinates. This is exact, because D is a binomial, so each region is a polyhedral cone in log coordinates.
Add the Newton polytope of D to the fan (this puts the wall f = 0 into it), then require s > 0 on every ray with f >= 0 (D<0) or f <= 0 (D>0). R_q1 has no pole at D = 0, so the cut costs nothing.

### 3.1 Bad directions of R_q1 log q1 per region (DERIVED, `h_reg.py`)
- closure of D<0: cones {(0,0,0,1,1),(0,0,1,1,1),(1,0,0,1,0),(1,0,0,1,1)} and {(1,0,0,0,1),(2,1,1,1,0)} (18 directions with faces).
- D>0: {(0,0,0,1,1),(0,0,1,1,1),(0,1,1,1,1),(1,1,1,1,0)}, {(0,0,0,1,1),(0,0,1,1,1),(1,0,0,1,0),(1,1,1,1,0)}, {(1,1,1,1,0),(2,1,1,1,0)} (25 directions).
- (1,0,0,1,0) lies on the wall. y4->oo alone, (1,1,1,1,0), lies only in D>0; y0->0 alone, (1,0,0,0,0), only in D<0.

### 3.2 D < 0: variant N1 (ACCEPTED by the coordinator; a1i passes two steps in chart Aq: 43 -> 1365 -> 1785 terms)
    P_minus = R_q1 log( q1/((y0+y3)(y1+y2)) ) + mirror = R_q1 log(1 + y0y3/((y0+y3)(y1+y2))) + mirror  (>= 0).
- The only product of the 40 library letters that is right on all 18 directions. No C1, no y4. New log letters in Q_minus: y1+y2, y2+y3; no new pole.
- Fan proof on D<0: DERIVED, min s = 1/2 (19 rays, 17 with f >= 0). Data: `data/P_Dneg_N1.pkl`, `data/Q_Dneg_N1.pkl` (I1 = P+Q at 4 points to 57+ digits).
- **int_{D<0} P_minus = 2 [ L2^5/60 - (5/3) z2 L2^3 - (49/40) z2^2 L2 + (11/8) z2 z3 + (365/64) z5 - 2 Li5(1/2) ] = 8.81573134320884328127749303151.**
  DERIVED by the exact engine; the same value comes out of 52 complete orders in 6 (chart, variable) pairs (`reg4.py`).
  Best example: chart x, y1 = y0y4(1+z)/y3, order y4, z, y0, y3: 3 -> 72 -> 210 -> 14 -> 1 terms. NUMERICAL check: 4-dim quadrature (`pqn.c`) 4.40786567160372 for the half (12 digits).
  Note: chart ut with t eliminated is not a valid region chart (there D = t(1+t)(uq-p)). Its orders gave other numbers; they were discarded as my error, not the engine's.
- In a1i's chart C*, Q_minus fails at step 2 in all 24 orders (`qneg.log`). By isolation, the cause is R_q1 log(y0+y3) (pair y0+y3 / pole C1).
  It passes in chart Aq (a1i).

### 3.3 D > 0: variants and their status
| variant | counterterm (+ mirror) | fan proof on D>0 | new in Q_plus | P exact (plain chart) | a1g (chart a,b,x,w) |
|---|---|---|---|---|---|
| T `Dpos_TMp` | phi log(C1/y4) + (1-phi) log((y0+y3)(y1+y2+y3)), phi = y3y4/M' | DERIVED, s >= 1/2 | letters C1, y4; no pole | yes, value below | FAILS at the a-step (mixed (a,tau) quadratics from its letters) |
| U0 `Dpos_U0` | phi log(a2/y4) + (1-phi) log((y0+y3)(y1+y2+y3)), phi = y3y4/G0, G0 = y0y1+y1^2+y3^2+y3y4 | DERIVED, s >= 1/2 | letters y4, y0; pole G0 | NO: G0 is quadratic in p and t | FAILS at the x-step (pole G0) |
| U, U4 (other G) | the same with 9 other G (`possel2.log`) | DERIVED | y4, y0; pole G | not tried | all fail at x (a1g, gtest.log) |
| A, B (section 0) | whole orthant | DERIVED | C1, y4, y1+y2 | yes (section 1) | not passed (a1g) |
- **int_{D>0} P_T = 2 x (1/128)[ (136/15) L2^5 + (160/3) z2 L2^3 - (64/3) L2^4 - (1352/5) z2^2 L2 - 160 z2 L2^2 - (168/5) z2^2 - 322 z2 z3 + 192 z2 L2 + 144 z3 + 1056 z5 - 512 Li4(1/2) - 1088 Li5(1/2) ]
  = -10.41466839570210403215254781.** DERIVED (8 orders agree, e.g. chart ut with y1 = uq/(1+z)); NUMERICAL check `pqt.c`: half -5.207334198004 against -5.2073341978510.
- P_U0 in the plain charts with y0 or y4 first and y1, y3 last (`pu.py`): all 16 such orders fail. The best reach step 2 (y4/z first: 8 -> 457 terms) and then fail ("polynomial part": the prefactor does not decay in the next variable).
  Orders with y0 or y4 first fail at step 1 (G0 nonlinear after the substitution). So P_U0 is NOT exact in charts x/ut.
- a1g's rule for a phi denominator G in chart (a,b,x,w), D>0 (a1g, `plans/a1g/resrule.py`, function bad(G), about 20 s per G): multilinear is not enough.
  Every b-dependent chart factor of G must already be a factor of I1/R_q1 in the chart, or else all its b-resultants with the existing b-factors must be linear in x.
  M' passes (its factors a, b, a+b, aw+a+bx+b, bx+b+x are all old); G0 gives the new factor ax+bw and fails.
- Weights good in BOTH charts with h1 = a2/y4 (`both.py`, `both2.py`): phi = A/(A+B), A, B products of at most 2 allowed linear forms; 120 pairs pass the valuation conditions.
  None is good in both charts. 8 are multilinear in a1g's chart but all contain y1^2 and y3^2 (G0 family). 2 are linear in the plain charts but have degree 3 in a1g's chart:
  y3y4/((y0+y1)(y2+y3)+y3y4) and y3y4/((y2+y3)(y0+y1+y2)+y3y4). The conditions that fix phi: phi -> 1 on (1,1,1,1,0),(2,1,1,1,0),(3,2,2,2,0); phi -> 0 on
  (1,0,0,1,0),(0,0,0,1,0),(0,1,1,1,1) and on the rest of the directions where a2/y4 is wrong (list in `h_reg.py` output). These are valuation results, not a proof for all G.
- **Can D>0 be split with single-variable letters y0..y4 only? NO** (DERIVED, short argument). (1,1,1,1,0) lies in D>0 (f = -1). R_q1 log q1 diverges logarithmically there (s = 0),
  so the counterterm must satisfy sum_i phi_i log h_i = log q1 + o(1) on that ray, with generic leading coefficients c.
  There lead(q1) = q1(c0..c3) itself, which is irreducible and not a monomial. With monomial letters the sum is sum_j psi_j(c) log c_j with bounded rational psi_j.
  That cannot equal log q1(c): put all c_j = s; then log(5 s^2) = log 5 + 2 log s would need sum psi_j = 2 + log 5/log s, which is not rational in s.
  The same holds on (1,0,0,1,0) (lead (y0+y3)(y1+y2)) and on (0,0,0,1,1) (lead y0(y1+y2)). So D>0 NEEDS a letter whose leading form on (1,1,1,1,0) contains q1:
  among the letters and poles of I1 these are only C1, a2, a6. It also needs letters carrying y0+y3 (or C1/y4) on (1,0,0,1,0) and y1+y2 on (0,0,0,1,1).
  a1g's single tests with coefficient R_q1: log y4 passes; log a2, log(y1+y2+y3), log(y0+y3), log C1 fail at the a-step.
- OPEN for the author: a D>0 split with one of C1/a2/a6 that a1g's chart accepts (perhaps a different coefficient than R_q1 times a weight, since the failures are coefficient-dependent), or another chart for D>0.

### 3.4 Consistency check (NUMERICAL)
int_{D<0} P_N1 + int_{D>0} P_T (exact, -1.59893705249326) + quadrature of Q_minus over D<0 and of Q_plus over D>0 (`qq.c`, long double, chart x with y1 eliminated)
should equal int I1 = 3.107328205197064. Quadrature results are in the table below.
| h | Q_minus over D<0 | Q_plus over D>0 | P (exact) + Q | minus int I1 |
|---|---|---|---|---|
| 0.15 | -8.00694969221458 | 12.7132175976095 | 3.10733085291 | 2.6e-6 |
| 0.11 | -8.00694954117445 | 12.7132149196372 | 3.10732832597 | 1.2e-7 |
The sum converges to int I1 as h decreases. Agreement is about 7 digits, limited by the Q_plus quadrature.

# The conic chart and the integration of Q for D > 0 (A1g, offline, 2026-12-23; search paused)

# A1g (offline, 2026-12-23; working file)

Status words: DERIVED (exact computation), NUMERICAL (digits given), OPEN. Nothing fitted.

## RESUME HERE: D>0 search for the q1,q2 counterterm (PAUSED by the coordinator pending the author's decision)
All DERIVED with the exact engine (hy.py copy), region D>0, chart (a,b,x,w): y2=1, A=1/a, B=1/b, p=b(1+x), q=a(1+w); steps b, x, then w = tau^2/(1+tau), then a.
Q0 = I1 without its q1,q2 terms (diverges; stand-in). Each variant is fed as Q0 + its small extra terms (`qvx.py`), checked against a1h's Q_*.pkl at 3 random
points to 37-45 digits. Driver `qv.py` (fast collect during b,x via `fastcollect.py`, FULL collect before a; without the full collect spurious mixed letters survive).
Sizes = terms after b / after x / after tau / after full collect (prefactors).

**Bottom line: T (a1h `Q_Dpos_TMp`, 12,553 terms) is the best CONVERGENT variant, and it still fails at the a-step (step 3).**

### (1) One row per variant
| variant | step reached | sizes | blockers at the a-step |
|---|---|---|---|
| Q0 (stand-in, divergent) | all 3 pass | 1561 / 1093 / 2177 / 2169 (9) -> 744 terms, 230 words, 4 prefactors | none; 1-dim letters tau, tau+1, tau+2, tau^2+tau+1, tau^2-tau-1, tau^2+2tau+2 (data_Q0_after3.pkl) |
| first version (log S, log S', 1/Sigma) | fails at b (or x in other orders) | - | S = y0+y1+y2+y3 quadratic in a (S' in b) |
| first version without log S (diagnostic) | fails at a | 4442 / 7168 / 11743 | a^2+a+1 plus 6-9 mixed, one cubic (from 1/Sigma) |
| A (`Q_Mp_b_B3`) | fails at a | 1392 / 8028 / 13832 / 31705 (66) | B1..B4 |
| B (`Q_Mp_a_B3`) | fails at a | 1374 / 7480 / 12797 / 29819 (59) | B1..B4 |
| C (`Q_Mp_y1_B3`) | fails at a | 1387 / 8458 / 14028 / 27191 (61) | B1..B4 |
| **T (`Q_Dpos_TMp`)** | fails at a | 1131 / 4685 / 8651 / **12553 (31)** | B2, B3, B4 as letters (428, 225, 396 words), B1 as a pole only |
| U (`Q_Dpos_U0`) | fails at x | 1174 / - | pole G0: new chart factor ax+bw gives x^2+x-w after b |
The four blockers (t = tau; second form with w = t^2/(1+t), divided by (1+t)); none depends on a alone, all are LINEAR in w:
- B1 = a^2(t^2+t+1) - t^2 ~ (w+1)a^2 - w;  disc_a 4t^2(t^2+t+1) ~ w(w+1)
- B2 = a^2(t^2+t+1) + 2at^2 + t^2 ~ (w+1)a^2 + 2wa + w;  disc_a -4t^2(t+1) ~ -w  (no real root)
- B3 = (t^2+t+1)(a^2-1) - a(t+1) ~ (w+1)(a^2-1) - a;  disc_a 4t^4+8t^3+13t^2+10t+5 ~ 1+4(w+1)^2
- B4 = (t^2+t+1)a(a+1) - (t+1) ~ (w+1)a(a+1) - 1;  disc_a (t^2+t+1)(t^2+5t+5) ~ (w+1)(w+5)
w = t^2/(1+t) rationalises only Lq's w(w+4), not these discriminants.

### (2) Isolation: Q0 + one term (with mirror) at a time (`tol.py`, `blk.py`, `isoU.py`, `isoT.py`, `gtest.py`)
- PASS all 3 steps: R_q1 log L for L in {y0..y4, y0+y1, y1+y2, y2+y3, y3+y4, y0+y1+y2, y2+y3+y4, y0y4, y1y3}. In particular **R_q1 log y4 (no phi) passes (737 terms)**,
  so the pole C1 of R_q1 brings no blocker by itself. y1+y3, y0+y1+y3 pass with new 1-dim letters.
- FAIL at a: R_q1 log(y0+y3) -> B4 (66 words); R_q1 log C1 -> B4 (66 words); R_q1 log a2 -> B2-type mixed letters; R_q1 log(y1+y2+y3) -> B2.
- Pole M' (T's phi = y3y4/M'): passes b and x but alone (R_q1 phi log y4) brings B1, B3, B4 as POLES at a; with log C1 they also become letters;
  (1-phi) log(y1+y2+y3) adds B2.
- Pole Sigma: R_q1 (y4/Sigma) log y0 fails at a with a^2+a+1 (a alone, disc -3) and 6 mixed blockers; Sigma is also the main source of size (tau-step 5000-12000 terms).
- Pole G0 (U) and all 10 GOOD G's of a1h's possel2.log fail at x.
- FAIL at b: S, S' and the 12 linear forms listed in G-12 (not multilinear in this chart).
- **Rule for a phi denominator G** (`resrule.py`, function bad(G), agrees with the engine): every b-dependent chart factor of G must already be a chart factor of I1/R_q1,
  or else all its b-resultants with the existing b-factors must be linear in x. M' meets the rule (chart factors a, b, a+b, aw+a+bx+b, bx+b+x, all old). G0 does not: its new factor ax+bw,
  put into a+b(x+1), gives x^2+x-w. Meeting the rule gets you past x, but as M' shows it does not guarantee the a-step.

### (3) Ideas left (all UNTESTED)
- w as third variable for the non-Lq part: B1..B4 are linear in w, and Lq is the only w-quadratic letter. One diagnostic on variant A (`aw.py`, before it was dropped):
  124 words contain both a w-quadratic and another a-quadratic letter, so a clean split by words does not exist there. The same count for T is not done.
- The method of plans/a1e/ROUTE.md 3c on the dilogarithms: check whether the B1..B4 words are of the form Li2(1-z)*Lam, e.g. B4 ~ z-1 with z = (w+1)a(a+1)
  (compare Lq: zeta = a(a+1)(w+1)^2/(aw+a+w)); then T - S with a counterterm S of linear letters.
- Constants over Q(omega) or Q(sqrt5) for a-alone quadratics: moot, because there are none in T (a^2+a+1 came only from Sigma). The engine as written supports only rational roots,
  and logs of powers of 2 as constants.
- Golden-ratio regularity of the Q0 1-dim function (pole tau^2-tau-1 in one prefactor): not checked; `ev1v.py` (vectorised complex-path evaluator) is written but was never run.


## 0. Status (newest first)
- **(G-13) Chart A=(1+w)/q, B=(1+x)/p (p,q,x,w>0), D>0 (`pqrun.py`): Q0 passes x,w in both orders (48 -> 904 resp. 854 terms); TRUE Q fails at step 2 in both orders.**
  After step 1 letters quadratic in the second variable appear (`pqdiag.py`), e.g. w^2p+wpq+2wp+p+q, w^2+wq+q^2+w (pole). Source, by adding one term at a time to Q0 (`pqdiag2.py`, `pqdiag3.py`):
  (i) the pole Sigma: R_q1 (y2/Sigma) log y0 fails, R_q1 log y0 passes (56 -> 924 -> 1060 terms, 3 steps); (ii) the letters C1, y0+y3, S with coefficient R_q1 fail even without Sigma.
  Chart (a,b,x,w), Q without the log S, log S' terms (`qrun3.py`, diagnostic only, not convergent): b, x, tau pass (92 -> 4442 -> 7168 -> 11743 terms), step a fails (a^2+a+1 and similar).
  Verdict: the obstruction is the counterterm letters plus the Sigma pole, not Q0.
- **(G-12) TRUE Q (a1h split, `qextra.py` -> `qextra.pkl`) does NOT pass in D>0, chart (a,b,x,w): every order fails at step 1 or 2 (`qrun2.py`).**
  Cause: a1h's letters S = y0+y1+y2+y3 and S' = y1+y2+y3+y4 are multilinear in natural (A,B,p,q) but quadratic in a (resp. b) in the domain chart
  p = b(1+x), q = a(1+w), A = 1/a, B = 1/b (DERIVED, `degq.py`). Linear forms multilinear in (a,b,x,w) (`linok.py`, DERIVED):
  OK: y0..y4, y0+y1, y0+y3, y1+y2, y1+y3, y1+y4, y2+y3, y3+y4, y0+y1+y2, y0+y1+y3, y1+y2+y3, y1+y3+y4, y2+y3+y4, y0+y1+y3+y4, Sigma=y0+..+y4.
  NOT: y0+y2, y0+y4, y2+y4, y0+y1+y4, y0+y2+y3, y0+y2+y4, y0+y3+y4, y1+y2+y4, S, S', y0+y1+y2+y4, y0+y2+y3+y4.
  Multilinearity is necessary, not sufficient: test terms R_q1 log L (`tol.py`, `tol.log`) keep step 3 linear for L in {y0..y4, y0+y1, y1+y2, y2+y3, y3+y4, y0+y1+y2, y2+y3+y4, y0y4, y1y3}
  (y1+y3 and y0+y1+y3 add new one-variable letters), and BREAK step 3 for y0+y3, y1+y4, y1+y2+y3, y0+y1+y3+y4, Sigma, a2, y0y2+y0y3+y1y3+y2y3 (with that coefficient;
  inside I1 the same letters are harmless, so this test is coefficient-dependent). Pole test: y2, y4, y1, y0+y1 as extra poles break it. Reported to main.
- **(G-11) Q0 stand-in (I1 without q1,q2 terms), region D>0: step 3 PASSES with no split.** After b, x (52 -> 1561 -> 1093 terms) the 2-dim function has 12 letters;
  the only bad one, Lq = a^2(w+1)^2 + aw(w+1) - w (= a(w+1)(aw+a+w) - w), has discriminant in a equal to w(w+1)^2(w+4).
  **w = tau^2/(1+tau)** rationalises it (w(w+4) = tau^2(tau+2)^2/(1+tau)^2): Lq factors into (a(t^2+t+1)-t)(a(t^2+t+1)+t+1)-type linear factors, all letters linear in a.
  Base a<<w maps to a<<tau (log w = 2 log tau - log(1+tau), leading coefficients 1: no constants). Sizes: -> 2177 terms (500 words) -> after a: 744 terms, 230 words, 4 prefactors
  (`st34.py`, `pipe.py`, 13 s). Data: `data_Q0_after3.pkl` (exact, hy conventions). One-variable letters: tau, tau+1, tau+2, tau^2+tau+1, tau^2-tau-1, tau^2+2tau+2;
  prefactors -tau(tau+2)/((tau+1)(tau^2+tau+1)), (4tau^3+7tau^2-3tau-2)/(tau(tau+1)(tau^2+tau+1)), -tau^3(tau+2)/((tau+1)(tau^2+tau+1)(tau^2+2tau+2)),
  tau^5(tau+2)/((tau+1)(tau^2-tau-1)(tau^2+tau+1)(tau^2+2tau+2)). The quadratic letters survive grouping (e.g. tau^2-tau-1 in 88, 49, 86, 77 words of the four prefactors;
  `an3.py`), and the last prefactor has a pole at tau = golden ratio inside the range. Regularity there NOT checked (stand-in diverges anyway; numerical word evaluator `ev1d.py` too slow, stopped).
  Step 4 is not possible in hy (letters must be linear). The stand-in is divergent, so no value check was possible.
- (G-10) The Lq dependence after b,x is NOT only Li2(1-zeta)*Lam (zeta = a(a+1)(w+1)^2/(aw+a+w), 1-zeta = -Lq/(aw+a+w)): words with Lq in the last slot remain (`lq1.py`). Superseded by G-11.
- (G-9) Q0 stand-in passes exactly two steps in the conic chart (best b,x,a,w: 52 -> 1561 -> 1093), third step fails in all 96 orders/scalings (`totq.py`, `totq1.log`);
  no 2-variable substitution chain (depth <= 4, 133,770 chains, `s2search*.py`) makes all 12 letters linear EXCEPT the non-birational w = 1/(t(t+1)) (found by `s2search2.py`), which led to G-11.
- D<0 (G-4 addendum): in natural (A,B,p,q) the D<0 chart y = (Ap-1, Aq+1, s, Bp+1, Bq-1)/s has ONLY q1, q2 nonlinear (`degm.py`); the domain shift p = (1+x)/A
  then breaks 5 more (`degm2.py`, `degm3.py`). Handed to a1i by the coordinator.
- 2026-12-23: task changed by the coordinator: C0 is dropped (a1f: moving log a_0 into C0 creates seven bad dilogarithms in I1').
  New task: a better first integration by parts than I-6 (section 2). Section 1 records what was found for C0 before the stop.

## 1. C0 (STOPPED, not integrated). What was found
Notation: D = y0y4 - y1y3 (a8 = y2 D up to sign), T = (y0+y3)(y1+y4), E = (y0+y1+y2)(y2+y3+y4), H = y0+y1+y3+y4.
- (G-1) DERIVED (`id0.py`, sympy expand): **a6 = E T - D^2**, **H a2 = a0 T - D^2**, **E = a0 + y2^2**, hence a0 a6 - a2 E H = y2^2 D^2.
  So the four letters of C0 are quadrics in the two "Pluecker" quantities D and T over the conic data a0, E, H.
- (G-2) Conic chart (`cc.py`): y2 = 1, A = y0+y1 = 1/a, B = y3+y4 = 1/b, and xi, eta with y0 = (A xi+1)/(xi+eta), y1 = (A eta-1)/(xi+eta),
  y3 = (B xi-1)/(xi+eta), y4 = (B eta+1)/(xi+eta), xi = b(1+x), eta = a(1+w), a,b,x,w > 0: this is the region D > 0 (one to one); D < 0 is its mirror y0<->y1, y3<->y4.
  In it a0 a6/(a2 a4) = (a+b+1)(abxw+...+x+w)/((a+1)(b+1)(axw+...+x+w)): ALL letters of C0 and all poles of R_{a0} are MULTILINEAR in a, b, x, w
  (DERIVED). Input 5 terms.
- (G-3) Scan of all 24 orders x 2 regions x 4 rescalings (x or w times (a+b)/b, (a+b)/a) (`scan1.py`, `scan1.log`, 150 of 192 jobs, then stopped):
  region D > 0: TWO steps integrate (orders x,b / x,w / a,w / b,x first): 5 -> 138..155 -> 514..620 terms; the third step meets a letter quadratic in the
  next variable (e.g. w^2a^2+w^2a+2wa^2+wa+a^2-1). Region D < 0: one step only (5 -> 111..184 terms), then quadratic letters. NOT integrated.
- Not tried before the stop: Cremona/rational reparametrisations of (a,w) after step 2; ideas 1, 2, 5, 6 of the C0 packet.

## 2. Task 3 (coordinator, after chk_conic.py): the TOTAL I1 in the conic chart
- (G-4) Natural form of the chart (DERIVED): A = y0+y1, B = y3+y4, p = xi = (y0+y3)/D, q = eta = (y1+y4)/D, y2 = 1, D = y0y4-y1y3 > 0;
  inverse y = (Ap+1, Aq-1, s, Bp-1, Bq+1)/s, s = p+q, D = (A+B)/s, a6 = (A+B)^2 ((A+1)(B+1)pq - 1)/s^2. For D < 0 the SAME formulas with
  +-1 swapped are forced (y0 = (Ap-1)/s ...): the chart is canonical, so the D<0 problem is not a choice of parametrisation inside this family.
  Reversal y -> (y4..y0) acts as (A,B,p,q) -> (B,A,q,p) and preserves each region.
- (G-5) In (A,B,p,q) (and in (a,b,x,w)) all 27 letters/poles of I1 are multilinear except q1 (degrees A2 B1 p2 q1) and q2 (A1 B2 p1 q2) (`deg.py`). DERIVED.
- (G-6) Total I1, region D>0, fast exact pull-back (`fast.py`, `tot.py`, log `tot1.log`): input 47-72 terms, 14 words, 10 prefactors; the FIRST step fails
  in all 24 orders x 4 scalings (96 jobs): every variable has q1 or q2 quadratic. DERIVED.
- (G-7) No substitution chain of depth <= 3 from {v*w, v/w, v+w, v+1, 1/v} on (A,B,p,q) makes q1 or q2 multilinear while keeping the rest (`search.py`, `search3.py`, 85,184 + 6,400 maps; best = 2 nonlinear). DERIVED (within that family).
- (G-8) Splitting off log q1, log q2 (coordinator item 2):
  * P = R_q1 log q1 + R_q2 log q2 has NO pole at D = 0 (R_q1, R_q2 denominators: y0, y3, y2+y3, y1+y2, y1+y2+y3, y0+y1+y2, y0y2+y0y3+y1y3+y2y3, a cubic). But P diverges on 66 of 180 rays (`rays.py`), R_q1 log q1 alone on 36.
  * The reversal trick (replace R_q2 log q2 by its mirror R_q1 log q1 on the reversal-invariant region) needs R_q1 log q1 - R_q2 log q2 to converge: it diverges on 66/180 and 208/720 rays (`rays2.py`). Not usable.
  * Product counterterm h1 = prod L_j^{n_j} (40 letters: all I1 letters and poles except q1,q2,D, plus all subset sums of y) with log(q1/h1) -> 0 on all 36 rays: NONE (`hsub.py`);
    minimal conflict: rays (0,1,1,1,1) and (1,1,1,1,0). Reason: at the vertex y4 -> oo the counterterm must reduce to q1 itself; there a6 = y4^2 q1 + O(y4) works, but not at y0 -> oo at the same time.
  * Quadratic forms good in the conic chart (Q(N)/s^k multilinear): k=0: y0y4, y1y3; k=1: y0y2, y1y2, y2y3, y2y4, y0(y3+y4), y3(y0+y1), y1y4-y0y3, y2^2; k=2: y2(y3+y4), y2(y0+y1), (y0+y1)(y3+y4), y2^2 (`mlspace.py`).
    q1 - y0y1 = y0y2+y0y3+y1y3+y2y3 is good (it is a pole letter of R_a0).
  * h1 = P/ell, P good of degree 3, ell any subset sum: no solution for k = 0..3 (`hsolve.py`). Degree 4 / ell quadratic: running (`hsolve2.py`).

## 3. Earlier task (superseded): other vector fields for the first integration by parts
Started (`tab.py`, `sym.py`), stopped by the coordinator's later message before results.

# The integration of Q for D < 0 (A1i, offline, 2026-12-24)

# A1i: Q in region D < 0 of the conic chart (offline, 2026-12-23; working file)

Status words: DERIVED (exact computation), NUMERICAL (digits given), ASSUMED. Nothing fitted.
Chart C*: y = (pA-1, qA+1, p+q, pB+1, qB-1)/(p+q), A = (1+x)/p, B = (1+w)/q; p, q, x, w > 0. Jacobian (p w + p + q x + q)/(p^2 q^2 (p+q)^3).
Engine: local unedited copy of a1e's `hy.py`. Base scripts: `base.py` (input, any extra terms), `extra.py` (a1h's terms -> `extraQ.pkl`).

## 000. CLEAN STOPPING POINT (2026-12-24) -- read this first.  RESULT: int_{D<0} Q_minus = -8.006949496865750171067605113655866064577 (see 5)
Object: Q_minus = Q0 + R_q1[log(y0+y3) + log(y1+y2)] + mirror (a1h variant N1 = `../a1h/data/Q_Dneg_N1.pkl`; my term list `Qminus.pkl` from `mkM.py`), region D<0 only.
1. TWO STEPS PASS (DERIVED, `runM.py`, `runM_Aq.log`) in chart Aq: y = (pA-1, qA+1, p+q, pB+1, qB-1)/(p+q), p = (1+x)/A, B = (1+w)/q; A, q, x, w > 0.
   Order x, w: 43 -> 1365 -> 1821 terms (450 words, 9 prefactors); w, x: 50 -> 927 -> 1821. Chart C* fails for Q_minus (a1h, `../a1h/qneg.log`), as for variants A, B.
   DATA (exact, hy conventions; README in `data/`): `data/Qminus_Dneg_Aq_after_xw_baseAq.pkl` (vars x,w,A,q), `..._baseqA.pkl`, `..._Ar_...` (r = q(A+1)), `..._Ag_...` (see 3).
2. CHECK (NUMERICAL, `chkM.py`, `chkM.log`): engine F(A,q) vs direct double-exponential quadrature over (x,w) (mpmath, no engine):
     F(0.7,1.3) = -0.1496703349223300471537 (engine)   quad h=1/8: -0.149670334898977749   (h=1/16: see chkM.log)
     F(2.1,0.4) = -0.2202712055385224961824 (engine)   quad h=1/8: -0.220271205545493658
3. LETTERS of F(A,q) (DERIVED, `anM.py`, `discM.py`): 16 letters. Linear in both: A, q, q+1, A+1, A-1, Aq+1, Aq+q+1, Aq+A+1, Aq+q+2, Aq+A+q, Aq+A+q+2.
   Nonlinear (slot = position in the weight-3 words; disc = discriminant):
     A^2q-q-1            deg (2,1)  disc_A 4q(q+1)                 slots 0,2
     A^2q+Aq+1           deg (2,1)  disc_A q(q-4)                  slot 1
     L1 = A^2q+A^2+Aq+A+1 deg (2,1) disc_A (q-3)(q+1)              slot 1
     L3 = Aq^2+Aq+q^2+q+1 deg (1,2) disc_q (A+1)(A-3)              slots 1,2 (last slot: NOT of Li2 type)
     L2 = A^2q^2+A^2q+2Aq^2+3Aq+q^2+A+2q+2  deg (2,2)  disc_q (A-2)(A+2)(A+1)^2, disc_A -(q+1)(3q-1)   slot 1
   So in q, L2 is NOT the only obstacle: L3 also, in the last slot, and in the same words as L2 (e.g. [A+1|L2|L3]). In A: four obstacles.
   No orthant bijection of depth <= 3 (X->XY, X/Y, X(1+Y), X/(1+Y), 1/X; `subsearch.py`) leaves fewer than 2 nonlinear letters in some variable.
4. A WAY ON (DERIVED, not yet integrated): r = q(A+1), then r = g^2/(1+g) (a1g's tau substitution; rationalises disc_A r(r+4) of K = (A+1)^2 + A r,
   K = (A+1+g)((1+g)A+1)/(1+g)). In chart (A,g) (`tor.py`, `tog.py`; data `data/Qminus_Dneg_Ag_after_xw_baseAg.pkl`, 3207 terms, 725 words, 9 prefactors)
   EVERY letter and prefactor pole is linear in A except ONE: L1 = (g+1)A^2 + (g^2+g+1)A + (g+1) (disc_A (g^2-g-1)(g^2+3g+3), golden ratio), 20 words, slot 1 only,
   ONE z for all its words: it enters only through Li2(1-z), z = (g+1)(A+g+1)(Ag+A+1)/((Ag+A+g^2+g+1)(Ag^2+Ag+A+g+1)), 1-z = g^2 L1/(..) (z in (0,1)).
   Letters in g alone: g, g+1, g^2+g+1, g^2+2g+2 and quartics (fine for the last, one-variable step).
   Engine diagnostic (`testAg.py`, not a meaningful function): with the 20 L1 words dropped, the A-step runs: 3207 -> 556 terms, 3 prefactors,
   last letters g, g+1, g+2, g^2+g+1, g^2-g-1, 2g^2+g+1, g^2+2g+2, g^4+g^3+2g^2+2g+1. So L1 is the ONLY obstacle in chart (A,g) (DERIVED).
5. STEP 3 DONE (DERIVED unless marked; scripts `st3u.py`, `st3d.py`, `fin.py`; 2026-12-24)
   Value (exact pieces, numerical evaluation at 45 digits by `ev1.FPint`; all end-log coefficients of both last integrals are ZERO, no regulator used):
     int_{D<0} Q_minus = G1 + G2 = -8.22747807480413267974211058084637753258 + 0.22052857793838250867450546719051146801
                       = **-8.00694949686575017106760511365586606458**
   (a) T = Li2(1-z) Lam, S = Li2(1-z') Lam, z' = z(A=0) = (1+g)/(g^2+g+1) = 1/(r+1). Lam = sum_{i,h} c_ih rho_i d_A log h (rho_i = partial-fraction log of prefactor i in A,
       c_ih read off the L1 words, 5 prefactors carry L1 in chart Au). In (A,r):  z = (A^2+Ar+2A+1)/((A+r+1)(Ar+A+1)), 1-z = r L1/(..), L1 = A^2+Ar+A+1 (linear in r),
       Lam dA dg = [ -(2A^2r+A^2+Ar^2+2Ar+3A+r+2) log(A+1)/(2Ar(A+r+1)(Ar+A+1)) + (2A+r+1) log A/(2A(r+1)(A+r+1)) + (Ar+A+2) log(A+r+1)/(2Ar(r+1)(Ar+A+1)) ] dA dr
       (`data/Lam_r.pkl`). Poles of Lam in the quadrant: none (all factors positive). T alone diverges (log) on the rays g->0; T-S: no ray with slope < 0.5
       (exponents -3..3, NUMERICAL power counting, `st3b.py`).
   (b) T-S over r first, chart (A,r) (`st3d.py`): 152 -> 130 terms, 75 words, 2 prefactors; last letters A, A-1, A+1, A^2+1, A^2+A+1 (fourth roots, sixth roots of unity).
       G2 = int dA (..) = 0.220528577938382508674505467190511468005 (`data/Qminus_Dneg_G2_A.pkl`).
   (c) rest + S over A: must be an INTEGRABLE function. By parts on the whole weight-3 function W_i of each L1-prefactor (int R_i W_i = BT_i - int rho_i dW_i;
       dW_i = sum_h U_ih dlog h; U_ih = c_ih [z|1-z] + U'_ih). Base g->0 fails (engine: roots -1,-2,+1 at one scale); base u = 1/g -> 0 works:
       chart Au (`mkAu.py`: q = 1/(u(u+1)(A+1)), 53 -> 1652 -> 4351 terms after x, w; F_Au = g^2 F_Ag checked at 2 points, 15 digits).
       Input 10967 terms (959 words, 17 prefactors) -> after A: 751 terms, 329 words, 3 prefactors; BT = 0 (cancels exactly).
       Last letters u, u+1, 2u+1, u^2+u-1 (golden ratio), u^2+u+1, u^2+u+2, 2u^2+2u+1, u^4+2u^3+2u^2+u+1; G1 = -8.2274780748041326797421 (`data/Qminus_Dneg_G1_u.pkl`).
   (d) WRONG FIRST ATTEMPT (kept as a warning, `st3.py`, `st3c.py`): splitting the WORDS of W_i (rest = F - L1 words of the form [z|1-z|h]) gives a non-integrable
       symbol; evalT (path g first, then A) and the engine's integrate disagree on such pieces (single-word tests `dbg7b.py`). The old `data/Qminus_Dneg_G1_g.pkl` is WRONG.
   CHECKS (NUMERICAL): G1(u) + int dA (T-S) = int dA F at g = 0.6 (u = 5/3): engine -0.64584781092284, quadrature of the engine's 2-dim F over A
       (split at the positive roots A=1, (g^2+g+1)/g^2; `chkG1b.py`) -0.645847810856 (h=1/8), -0.645847810884 (h=1/16): 4e-11.
       G2 by direct 2-dim DE quadrature of the explicit T-S in (A,r) (`chkG2.py`): 0.2205285779296 (h=1/8), 0.2205285779333 (h=1/16) vs 0.2205285779384: 5e-12.
       Same identity at g = 0.15, 3, 20 (`chkpts.py`, `chkpts.log`): differences -3.2e-11, -3.7e-11, -6.0e-12 (quadrature h=1/8; at g=0.6 h=1/16 shrank it to 4e-11).
       Last step: DE quadrature of the engine's G1(u) over u (`chkG1q.py`, h=1/8): -8.2274780748041326795 vs FPint -8.2274780748041326797 (19 digits).
       NOT DONE: one full 2-dim quadrature int dg int dA F (`chk2D.py`): evalT costs 10-60 s per point at extreme g, too slow (killed); the check above is pointwise in g.
   Constants: the D<0 part alone has last letters u^2+u-1 (golden ratio), u^2+u+1, A^2+A+1 (sixth roots), A^2+1, 2u^2+2u+1 (i), u^2+u+2 (sqrt(-7)) and the quartic
       u^4+2u^3+2u^2+u+1. B3 (a1e) has c^2-c-1, c^2+3c+1, 3g^2+3g+1. Whether they cancel in int I1 + 2 int B3 needs the D>0 part too: NOT examined.

## 00. EXCHANGE WITH a1h / main (newest first, 2026-12-23)
- Q_minus = Q0 + R_q1[log(y0+y3)+log(y1+y2)] + mirror (`mkQminus`: `mkM.py` -> `Qminus.pkl`). Pre-test (`screen2.py`, exact, pessimistic; log `screenM.log`):
  chart C*, order x,w: the 6 bad resultants of Q_minus are EXACTLY those of Q0 (4 pole-pole, 2 pole-letter; Q0 passes the engine, so they cancel there):
  Q_minus adds no new bad pair in C* x,w. Chart Aq (A free, p=(1+x)/A; q free, B=(1+w)/q), orders x,w and w,x: ZERO bad pairs for Q0, Q_minus and variant A.
  Charts sa (x = s w(1+p)/(1+w)), sb (x = s p(1+w)/q), sam (mirror of sa): no gain over C* (sa s,w and sb s,w show the same 6 as C* x,w; w first is worse: 7 nonlinear).
  Engine run of Q_minus in chart Aq (orders xwqA, xwAq, wxqA, wxAq): running (`runM.py`, `runM_Aq.log`). a1h runs Q_minus in C*.
- Variants A, B FAIL step 2 in all 24 orders of C* (`var.py`, `var_AB.log`): C1 factors in D<0 as (wp+xq+p+q)(xw+wp+x+w); x-resultant -(w^2p-wpq+2wp+p+q).

## 0. FOR a1h (current P/Q split, D < 0, first two steps x, w) -- DERIVED
- Q0 (no q1, q2 terms) passes x, w: 45 -> 1111 -> 2070 terms (reproduced; `base.py`).
- The present Q = Q0 + R_q1[(y4/Sig) log(C1/y4) + (S/Sig) log(L3/S)] + mirror FAILS the second step in every order of chart C* (24 orders, `scan.py`, `scan_Cstar.log`):
  after x, 10 letters and 4 prefactor poles are quadratic in w, and 9 prefactors do not decay in w (`diag3.py`). Same for each half and for each single extra term (`diag1.py`).
  Other charts (`scan_other.log`): only chart Aq (A free, p = (1+x)/A; q free, B = (1+w)/q), orders x,w,(q|A), passes two steps (70 -> 2880 -> 8532 terms), then fails.
- ORIGIN of every bad factor (exact match with x-resultants of pairs of forms, `origin.py`): the trouble is the POLES OF R_q1, i.e. C1 = y4 q1 + y0y1y3 and
  K1 = q1 - y0y1 = y0y2+y0y3+y1y3+y2y3 (and mirrors), meeting the new letters/poles:
    Sigma x {C1, C1', K1, K1'};  S x {C1, K1};  S' x {C1', K1'};  (y1+y2+y3) x {K1, K1'};  {y0+y3, y1+y4, y0+y1+y3+y4, D, C1, C1'} x C1 (and mirror x C1').
  In Q0 these poles never meet these letters (or cancel), in I1 they sit only on log q1.
- Pairwise rule (exact, `compat.py`, `compat.log`; same table for x then w and for w then x): a pair (f, g) is bad when the x-resultant a_f b_g - a_g b_f is
  nonlinear in w. Forms compatible with ALL of C1, C1', K1, K1' (safe to multiply R_q1 or to put on R_q1 as extra poles):
      y0, y1, y2, y3, y4, y0+y1, y0+y2, y1+y2, y2+y3, y2+y4, y3+y4, y0+y1+y2, y2+y3+y4.
  Compatible with C1 and C1' only (bad with some K): y0+y4, y1+y2+y3.  Compatible with K1, K1' only: y0+y3, y1+y4, y0+y1+y3+y4, D.
  Incompatible with C1, C1' and K: S, S', Sigma and all other subset sums. C1 x C1' and K1 x C1' are bad too.
  Between linear forms (no C, K involved) every pair is compatible; q1, q2 are bad by themselves.
- Single forms with a neutral probe R_T = y2^2/((y0+y1+y2)^2 (y2+y3+y4)^2 (y1+y2+y3)) (`tol2.py`, `tol2.log`): EVERY linear subset sum, C1, C1', D passes x, w as a
  letter and as a pole; K1, K1', q1, q2 fail. So S, S', Sigma are harmless on their own here; they fail only next to R_q1's poles.
  (Many linear forms create (p,q)-letters quadratic in p or q after w; listed in `tol2.log`; S, S', y0+y3, y1+y4, C1, C1' create none, Sigma as a pole creates p^2+pq+2p+q.)
- Pairwise test is exact for what it says but pessimistic (cancellations, as inside Q0, can remove a bad factor).

## 1. Q0 stand-in, steps 1-3 (in progress)
- Engine F(p,q) after x, w (2070 terms): F(0.7,1.3) = -3.138513030765567457355, F(2.1,0.4) = -2.594832395097553791732 (25 digits). Quadrature check: running (`chk1.py`).
