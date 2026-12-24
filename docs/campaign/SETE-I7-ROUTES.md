# I₇ derivative (packet A7a): routes and stop-rule report

**Update: proved in Lean 2026-12-23, `deriv_setEI7F_zero` (`SetEMastersI7FibFinal.lean`), by the route of session 3.
The notes below are kept as the record of the search.**

Offline notes of the two sessions allowed by D-67 and of a third approved by the author. The target
`deriv setEI7F 0 = setEI7F1` is open; it is proved conditionally on one fiber identity
(`i7d1_deriv_setEI7F_zero_of_fiber`, `QED/ThreeLoopE/SetEMastersI7D1Final.lean`). The scripts named
below are not in the repository.

# Session 1

# A7a: route for deriv setEI7F 0 = 2/15 pi^4 - 6 pi^2 zeta(3) + 64 zeta(5)

Status words: LEAN = proved in Lean and built, standard axioms only;
OFFLINE = found and checked by computer outside Lean; Nothing marked OFFLINE is a proof.

## 1. What transfers from the I6 derivative chain

Transfers as is:
- the endpoint table for words in {0,1,-1} at 1, weights 4 and 5 (HPLValues*, HPLValuesAlt*,
  HPLValuesTrailing), with the prefix rule `hpl_cons` and the integrability lemmas of HPLCalculus;
- `i6_integral_shareOfOdds`, `i6_integrable_shareOfOdds`, `i6_integral_scaleOfUnit`;
- the pattern outer integral -> prefixed words -> table + `ring`;
- the moving-letter engine for the letters {0, 1, -s, -1/s} (MovingHPL*, Transport, Regular), but
  only for that part of the I7 alphabet;
- the certificate method (normal form of a period expression, checked by `ring`).

Does not transfer:
- the letter a + b(1-b) (step W3). It is not in the I6 alphabet;
- the I6 certificates and scale tables, which are data for the I6 integrand;
- the first integration of I7 (step W2) has seven moving letters; I6 did the matching inner fibres
  in closed form at weight at most 3.

From I7 itself: DerivativeCoV, LogFiber (`integral_i7BubbleFirstMoment`) and
`integrableOn_i7_moment_photon` are the starting point. The area/band/odds argument used for the
value at zero did not extend to the derivative.

## 2. The chain (route W)

W0 [LEAN: `i7d1_deriv_eq_fiber`]. deriv setEI7F 0 = int_0^1 db Phi(b), Phi(b) = int_0^oo ds int_0^oo du i7BubbleFirstMoment b s u.

W0' [LEAN: `i7d1_fiber_eq_compact`]. s = 1/p, u = (b+s) v/(1-v):

    Phi(b) = int_0^oo dp int_0^1 dv i7d1Density b p v

    c = 1-b,  M = v + (1-cv)p,  N = (1+bp)(1 + c(1-cv)p),  q = (1-v)/N,
    L = log( N / ((1+bcp) M) ),
    H = 3 log(1+bp) + log(1-v) - log v - log p - 2 log b - 4 log M,
    density = [ (H L + Li2(q) - L log q - 2L^2) log(1 + 1/(bpv))
                + 2L ( J((1+bpv)/(1+bp)) - J(v) ) ] / (1-v),   J = i7BubbleJ.

Check: quadrature at two values of b agrees with an independent computation of Phi to 2e-13 and
1e-13 relative.

W1 [LEAN, for almost every b: `i7d1_fiber_eq_linear`]. Undo the w-fibre and take a = b(w+u)/(b+s-w), V = u/(b+s), sigma = 1/s:

    Phi(b) = int_0^oo da/a int_0^{a/b} dV/(1+V) int_0^{(1+V)/(a-bV)} dsigma E
    E = H' lam + Li2(q) + log q log(1-q) - 2 lam^2,   lam = -log(1-q)
    q = 1/((1+b sigma)(1+V+c(1+bV)sigma))
    1-q = (1+bc sigma)(V+(1+bV)sigma) / ((1+b sigma)(1+V+c(1+bV)sigma))
    H' = -log sigma + 3 log(1+b sigma) - 4 log(V+(1+bV)sigma) - log V + 4 log(1+V)
         - 2 log b + 2 log(ab/(a+b)^2)

Every polynomial is linear in sigma. Check: 3-fold quadrature at the same two b gives 2e-15 and
4e-15 relative.

W2 [OFFLINE, symbol only]. The sigma integral. Result: 5 rational functions times words of weight
<= 2 in z = V/(a/b - V); 191 words; letters in z with roots
0, -1, -b/(a+b), -1/(a+1), -b/((a+1)(a+b)), -(a+c)/(c(a+1)), -(a+bc)/(c(a+b)).

W3 [OFFLINE, symbol only]. The V integral. Result: (1/a)[ A(a,b)/b + B(a,b)/(1-b) ], weight 3
(and 2), letters {a, 1+a, a+b, a+1-b, a+b(1-b), b, 1-b}; A has 154 words, B has 121. The letter
a + b(1-b) is never outermost. In A no word contains both a+1 and a+bc; in B five do. The
substitution a -> bc/a swaps those two letters.

W4 [OFFLINE, word part by symbol, zeta terms by fit]. The a integral. Result: Phi(b) = i7d1Fiber b,
a combination of words of weight <= 4 in {0,1,-1} in the odds of b (`SetEMastersI7D1FiberData.lean`,
printed in INTEGRALS.md). Check: agrees with quadrature at 38 points; largest deviation 1.4e-26.

W5 [LEAN: `i7d1_integral_fiber`]. int_0^1 i7d1Fiber(b) db = 2/15 pi^4 - 6 pi^2 zeta(3) + 64 zeta(5). Check: the 50-word
endpoint combination agrees with the target to 1.5e-96. This verifies the target only through the
fibre formula W4, which was itself fitted and then tested to about 1e-26. A direct quadrature of
the 3-fold integral agrees to about 1e-13.

So the intermediate statements W0, W0', W1, W4, W5 have function-level numerical checks. W2 and W3
have been checked only as symbols: six integration orders gave the same final symbol. Their exact
functions, with zeta terms, are not written down.

## 3. The single remaining identity after the Lean files

Either of two equivalent forms suffices (`i7d1_deriv_setEI7F_zero_of_fiber`, `..._of_linear`):

    for almost every b in (0,1):
    int_0^oo dp int_0^1 dv i7d1Density b p v = i7d1Fiber b,
    int_0^oo da int_0^{a/b} dV int_0^{(1+V)/(a-bV)} dsigma i7d1LinDensity b a V sigma = i7d1Fiber b.

## 4. Size

Basis: the I6 development is 76 files, 17,653 lines; its Deriv* and Moving* files are 12,953
lines (line count, includes comments and certificates). Estimates below are guesses from that.

| step | content | Lean lines |
|---|---|---|
| W0, W0', W1, W5 | done in session 1 | 1,002 actual, six files |
| W2 | sigma primitive, boundary limits | 800-1500 |
| W3 | V integral with seven moving letters, zeta terms | 1500-3000 |
| W4 | a integral including the new letter a+bc | 1500-2500 |

W2 to W4 together: about 4,000-7,000 lines, mostly generated. Before Lean, W2 and W3 must be
upgraded from symbols to functions.

## 5. Alternative for W4: a differential equation in b

Not carried out. The idea is to differentiate the fibre in b and descend in weight, which would
avoid the explicit words of W2 and W3. I have not checked that the b-derivative stays in a small
family of integrals, so there is no size estimate.

## 6. Alternative split (route S), incomplete

The compact 3-fold integral splits into eight pieces whose values were identified by PSLQ from
about 11 digits, for example int L*Lam = 6 zeta(4) and int L*DeltaJ = -8 zeta(2) zeta(3); they sum
to the target. At fixed p some pieces have short polylogarithm fibres, but the log x piece has
square-root letters. This is not a complete chain and is not recommended.

## 7. Scripts

zlevel.py (W1 check), chkcompact.py (W0' check), run*.py, orders.py, merge.py, ty.py (symbols),
fibt.py, phi.py, phi2.py (fit and pointwise check), final.py (endpoint value), chkfinal.py (Lean
data equals the checked data), gen_outer.py, gen_integrals.py. Do not use the output of s3.py: it
was made with a substitution bug.

# Session 2

# A7a session 2: alternative routes for deriv setEI7F 0 (offline)

Result: no route of clearly under 3,000 Lean lines was found. The A3 idea (step 1) fails for I7
for structural reasons, given below with the numerical evidence. Step 2 (b-derivative) found no
closing family. Step 3 (W2-W4) remains the only complete route; it was not upgraded further.
No Lean was written in this session.

## 1. The A3 idea for I7

### 1a. Graph
From `i7U`, `i7F` (topo.py): spanning trees and 2-forests give the graph on vertices v1..v4,
external momentum at v1 and v4:

    a = D2 (dotted, mass 1): v1-v2     l = D6 (massless): v1-v2
    b = D4 (mass 1):         v2-v3     m = D7 (massless): v1-v3
    c = D5 (mass 1):         v3-v4     n = D8 (massless): v2-v4

    F = U (a + b + c) - F0,  F0 = the 2-forest polynomial separating v1 from v4.

Two-point subgraphs: only the bubble {a, l} (D2 and D6 in parallel). The triangles {a,l,b,m},
{b,c,n} and the rest have three or more attachment vertices. There is no two-loop self-energy
insertion.

### 1b. Spectral split on the bubble {a, l}: fails on weight
With a = r x, l = r(1-x), the bubble is one line of parameter r x(1-x) and mass^2 Q = 1/(1-x)
(in the bubble chart Q = (w+u)/w). F7(eps) = int dQ rho_eps(Q) K_eps(Q), where rho is the dotted
one-loop spectral density (rational at eps^0, weight 1 at eps^1) and K is the two-loop kite
v1v2(mass^2 Q), v1v3(0), v2v3(1), v2v4(0), v3v4(1) on shell. Since F7(0) has weight 4 and F7'(0)
weight 5, K at order eps is a weight-4 function of Q, a 3-dimensional parametric integral. This is
no easier than the present fibre identity (a weight-4 function of b from a 2-dimensional integral).
No reduction.

### 1c. Spectral split on the photon scale (the literal A3 recipe): fails on letters
U and F are linear in the photon parameter m. Integrating m gives a kernel in the single invariant

    q = s^2/((s + b c)(1+u) + s^2) = 1/((1+b sigma)(1+V+c(1+bV)sigma))      (W1 chart)

    F' = int_0^1 dq [ rho1(q) L(q) + rho0(q) K(q) ],
    L = -log(1-q),   K = Li2(q) + log q log(1-q) - 2 L^2,

with rho0 = pushforward of I0/s^2 and rho1 = pushforward of (H0 I0 + 2 Ilog)/s^2 (db ds du,
LogFiber notation). Check (spec.py): this one-dimensional form gives 8.168298523012, against the
target 8.168298523007 (relative 6e-13, float quadrature).

Weights: kernels 1 and 2, densities 4 and 3, so the densities carry more weight than the A3
densities (weight <= 2). The obstruction is the geometry at fixed q. Use X = 1 + b sigma,
Y = 1 + c sigma (db dsigma = dX dY/(X+Y-2)). In the W1 chart, at fixed q:

    rho0(q) = (1/q) int int_{X,Y>1, XY<1/q} dX dY / (X+Y-2-qX(Y-1)^2)
              * log((V X + 1)/(V (X-1))),   V = (1-qXY)(X+Y-2)/(qX(XY-1)),

and the letters include the cubic M = X^2 Y + X Y^2 - 3XY + 1 (from V X + 1) and the quadratic
X+Y-2-qX(Y-1)^2. Nothing is linear in both variables. M has a node at (X, Y) = (1, 1). The
lines through the node are X-1 : Y-1 = b : c, so projecting from the node is the b fibration
itself: M = sigma^2 (1 + b c (sigma - 1)). The only rationalization found leads back to the
present route.

Numerical evidence (scanrho.py, specmp.py, basis_half.py, pslq2.py):
- rho0 and rho1 are smooth on (0.05, 0.95). Fifth differences on a grid of 901 points show no
  interior singularity.
- rho0(Q=1) = 1.855663091818038183014265453898514187824268396513405285 and
  rho0(Q=3) = 1.711532751950808840104976698064091088046332857507936332 (55 digits).
- PSLQ (pslq01.py, 53 digits, coefficients up to 1e6) of rho0(Q=1) against the complete basis
  of HPL{0,1}(1/2) of weight <= 3 (1, log 2, zeta2, log^2 2, zeta3, zeta2 log 2, log^3 2) finds
  no relation, so rho0 is not an HPL{0,1} function of q with simple rational prefactors. PSLQ against HPL{0,1,-1} at 1/2 and at 1/4 also finds no relation,
  but those bases (16 and 17 elements) may be incomplete, so this is not conclusive.
- Even if rho0 and rho1 were HPLs in q, proving them needs a two-dimensional identity at fixed q
  with letters nonlinear in both variables. That is harder than the fibre identity at fixed b,
  which has a linear chart.

Other photons (l, n): the kernel is the same (weights 1 and 2) and the densities carry weights 3
and 4 again. These were not computed numerically.

Verdict: the A3 route does not transfer. I3 worked because the measure pushed forward to (Q, U)
with a piecewise-rational density (A3's Lemma A). Here the pushforward of da/a already carries a
logarithm, log(A1/A0), and the remaining fibre is not rational.

## 2. b-derivative of the fibre
In the charts available, (p, v) compact and (a, V, sigma) linear, b enters through b p,
c(1 - c v) p and b c p (respectively b sigma, c(1+bV)sigma, b c sigma). There is no scaling under
which b d/db becomes a total derivative in the other variables, so the derivative does not reduce
to boundary terms. Differentiating lowers the integrand's weight by one. Each step is still a
two-dimensional integral identity of the same kind, four times over. A closing family
(dPhi/db = sum of rational times family members, via integration-by-parts vectors) would need
creative telescoping in two variables with dilogarithmic integrands. None was found, and
searching for one is open research. Not recommended.

## 3. The remaining complete route (W, from ROUTE.md)
Sizes from session 1: after sigma, 191 words of weight <= 2 in z with 7 letters and 5
prefactors; after V, 154 + 121 words of weight 3 with letters {a, 1+a, a+b, a+1-b, a+b(1-b),
b, 1-b}; after a, the fibre (weights <= 4 in {0, 1, -1}). These are symbols only. Upgrading to
functions needs the constants of integration (zeta(2) and zeta(3) times lower-weight functions of
(a, b)), fixed by numerical evaluation at a few points per step. That is offline work: about one
session.

Lean needs a multiple-polylogarithm (G-function) library with real letters that move with
parameters, beyond what QED/Polylog has:
- definition, x-derivative, letter derivative, limits at 0 and at the boundary: 1,200-2,000 lines;
- generated primitives and certificates for W2, W3 and W4: 2,500-4,000 lines;
- Fubini, integrability, region splits (including the root a = b(1-b)): 800-1,200 lines.

Total 4,500-7,000 lines. Basis: the I6 derivative and moving-letter files are 12,953 lines for
two moving levels with four letters. W needs three levels and up to seven letters, but a generic
library replaces I6's letter-by-letter engine.

A side benefit is that W replaces the partly fitted zeta coefficients of i7d1Fiber by derived
ones.

## 4. Recommendation (for D-67)
(a) Keep I7's derivative CONDITIONAL on the one explicit fibre identity
    (`i7d1_deriv_setEI7F_zero_of_fiber`, merged), and close the packet. Cost: none.
(b) If set (e) must be unconditional: a dedicated packet with one offline session (exact W2 and
    W3 functions, checked at 20+ digits), then 3-4 Lean sessions for the G-function library and
    the W route, 4,500-7,000 lines. The library is reusable for the other open set (e) inputs.
I recommend (a) now, and (b) only if the library is wanted anyway.

# Session 3 (offline, approved by the author 2026-12-23)

# A7a session 3: exact W2, W3 and the fiber identity (offline)

**Verdict.** Route (b) is confirmed. The fiber identity assumed by
`i7d1_deriv_setEI7F_zero_of_fiber` follows from an exact derivation with no fitted constant. The
chain is three integrations sigma -> V -> a at fixed b, then one change of variable in b. Every
constant of integration comes from a regularized limit at 0 and is a rational combination of
zeta(2), zeta(3) and zeta(4). The derived fiber equals the four Lean lists `i7d1LowA`, `i7d1LowB`,
`i7d1HighA`, `i7d1HighB` exactly, word by word, including all 18 coefficients with a zeta part. So
the session-1 fit was right, and the conditional theorem assumes nothing false. The derived
fiber matches an independent 2-D quadrature at six values of b on both sides of 1/2, to about
1e-20, which is the quadrature's precision. In the regions
used, all letters stay off the integration paths. The only region split is the one already in
Lean, at b = 1/2. Measured sizes give a Lean estimate of 5,000-7,500 lines, or 4,000-5,500 if one
shared moving-letter library is built for I7 and I4 (section 5).

## 1. Chain and conventions
Start from the Lean linear chart (`i7d1LinDensity`, `i7d1_fiber_eq_linear`). Substitutions:
b = s/(1+s); V = (a/b) z/(1+z), z in (0,oo); sigma = sigma_max g/(1+g), g in (0,oo),
sigma_max = (b+(a+b)z)/(ab). Then

    Phi(b) = int_0^oo da int_0^oo dz (a/b)/(1+z)^2 int_0^oo dg sigma_max/(1+g)^2 i7d1LinDensity.

G(a1..an; x) is the iterated integral from 0, a1 outermost, with dt/(t - a_i); trailing zeros
are shuffle-regularized. G(w; oo) is the value at infinity with log X set to 0. Since
H(w;x) = (-1)^{#ones} G(w;x), the Lean words are G-words with letters 0, -1, 1.

Algorithm (r3/gsym3.py):
- **Integration over (0,oo).** Partial fractions in the variable; int_0^oo G(u;y)/(y-r) dy =
  G(r,u;oo), with higher poles by integration by parts.
- **Fibration in the next variable y.** Use the total differential of G(w(y); z(y)), grouped over
  all objects that multiply the same pole. The base point is y = 0. The constant is the
  regularized limit y -> 0, computed by splitting the word over the scales y^k of the letters
  (largest first): in each segment, smaller letters become 0, letters of equal scale are replaced
  by their coefficient, and a larger letter ends the segment. This is the same mechanism as
  i4p2c's ray limits.
- **Normalization.** Weight-1 objects become logarithms of irreducible polynomials. With this, no
  letter is nonlinear in any variable, and no cancellation check was ever triggered.
  (Session 3's first, unnormalized attempt met a quadratic letter in z; it was spurious.)

## 2. W2 and W3 (exact)
- **W2** (sigma integrated, function of z, a, s; file r3/W2c.pkl): 74 terms. It has 23 distinct
  weight-2 objects G(r1, r2; oo) times rational functions, and logarithms of 10 polynomials.
  Letters in g (6): 0, -1, -a(s+1)/((z+1)(as+a+s)), -a(s+1)^2/(as^2+asz+2as+az+a+sz+s),
  -a(s+1)/(as+az+a+z+1), -a^2 z(s+1)/((z+1)(a^2sz+a^2z+2asz+az+sz+s)). There is also one
  Li2 of s(z+1)/(asz+az+sz+s), which lies in (0,1).
- **W3** (V integrated, function of a, s; r3/W3c.pkl): 256 terms, 106 objects (34 of weight 2,
  72 of weight 3). Letters in z (7): 0, -1, -1/(a+1), -s/(as+a+s), -(as^2+2as+a+s)/(as+a+s),
  -s/((a+1)(as+a+s)), -(as+a+1)/(a+1).
- **W4 = Phi** (a integrated; r3/W4c.pkl): 112 terms, 80 objects of weight <= 4. Letters in a (5):
  0, -1, -b, -(1-b), -b(1-b).
- **Fiber in s** (r3/w5.py): letters 0, -1, 1. Coefficient of (1+s)/s plus coefficient of
  (1+s) is exactly the Lean form `i7d1Odds`. Constants are MZVs of G(.;oo) with letters
  {0,-1}, through x = t/(1+t) and the shuffle-regularized H(.;1) table up to weight 4.

Regions: every letter is minus a ratio of polynomials with positive coefficients, so it is
negative for a, s, z > 0 (checked mechanically in stats.py). The exception is the letter 1
inside the Li2 above, whose argument lies in (0,1). So no letter changes sign or order along
g, z or a in (0,oo), and the fibration at base point 0 is valid on the whole range. The letter 1
of the final s-words lies on the path when s > 1, that is b > 1/2. That is the region split at
b = 1/2 already in Lean: the high branch is derived with s -> 1/s and agrees too.

## 3. Checks (direct quadrature, independent code r3/direct.py, fib2d.py)
| object | point | relative difference |
|---|---|---|
| W2 (z,a,s) | (1.3,0.4,0.25) | 1.4e-24 |
| W2 | (0.002,3,0.9) (z near 0) | 7e-26 |
| W2 | (40,0.01,0.02) (a, s near 0) | 4.2e-21 |
| W2 | (0.5,50,30) (b near 1) | 1.6e-22 |
| W3 (a,s) | (0.4,0.25) | 1.1e-24 |
| W3 | (3,0.9) | 2.3e-24 |
| W3 | (0.005,0.02) (near 0) | 1.2e-23 |
| W3 | (80,4) (large a, b>1/2) | 3.1e-25 |
| W4 (s), through gnum.py | 1/4, 1/2 | 2.9e-25, 8.6e-26 (see the evaluator caveat below) |

W2 and W3 were checked at 26-digit precision against one- and two-dimensional quadrature of the
original integrand; the differences are at the quadrature's precision.

**Derived fiber vs independent quadrature** (r3/chkfib.py evaluates the derived words; r3/fib2d.py
is a 2-D quadrature of the compact-chart density at 22 digits; s = b/(1-b)):
| s | branch | derived fiber | quadrature | difference |
|---|---|---|---|---|
| 1/30 (b near 0) | Low | 24.92970095580239558031 | 24.92970095580239558035 | 4e-20 |
| 1/2 | Low | 8.45065028560329103219 | 8.450650285603291032247 | 6e-20 |
| 13/20 | Low | 7.56656092108394505945 | 7.566560921083945059487 | 4e-20 |
| 9/8 (b just above 1/2) | High | 6.06615726655768016138 | 6.066157266557680161389 | 1e-20 |
| 3/2 | High | 5.43276939833151934400 | 5.432769398331519344005 | 5e-21 |
| 3 | High | 4.20684850104348526322 | 4.20684850104348526321 | 1e-20 |
These differences are at the quadrature's 22-digit precision. The derived fiber also matches the
session-1 file fibt.json to about 26 digits (differences 1e-26 to 2e-27) at s = 1/30, 11/30, 1/2 and 13/20.

Evaluator caveat: evaluating the intermediate W4c.pkl numerically (weight-4 G(.;oo) with moving
letters, gnum.py) gives the right value at s = 1/4 and 1/2 (about 1e-25). At s = 1/30, 11/30 and
13/20 it is off by about 1e-17, and the error does not shrink at 45 digits. W4 and the fiber
derived from it are exact and agree with quadrature (above), so the likely cause is the numerical
evaluator for G(.;oo), not the formula. This is an inference: the fault was not traced.

## 4. Fiber coefficients
Derived = Lean for all four lists (21, 31, 16 and 27 words). Of these, 3, 7, 3 and 5 words have a
coefficient with a pi^2 or zeta(3) part; every rational and every zeta coefficient agrees exactly
(sympy difference 0; r3/w5.py, results in r3/fiberLow.pkl and fiberHigh.pkl). **No mismatch.**

## 5. Measured sizes and Lean estimate
| step | integrand in fibration basis | words by weight | moving letters | result |
|---|---|---|---|---|
| sigma (g) | 69 terms | 6 of weight 1, 22 of weight 2 | 6 (in z,a,s) | 74 terms, 23 objects |
| V (z) | 267 terms | 7, 29 | 7 (in a,s) | 256 terms, 106 objects |
| a | 112 terms | 2, 12, 53 (weight 3) | 5 (in s) | 112 terms, 80 objects |
| b (s) | 4 lists | <= 4 | 3 fixed: 0, -1, 1 | = Lean data |

Each object needs one fibration identity (209 in all). Each identity is "same y-derivative and
same regularized limit at 0". The derivative side is a finite identity of rational functions
times lower objects, so it suits the packed checker `i4KronEqual`/`I4Kron` (`SetEMastersI4PlanFastEqual`,
`...PlanKron`). The limit side is a scale-splitting computation like i4p2c's `i4RayLimit`.

What can be reused:
- `i4OuterWord` (generic kernel iterated integrals, used by `i4ReciprocalWord`): the base for
  G-words with letters that move.
- The i4p2c ray-limit stack (`SetEMastersI4P2RayLimit*`, about 2,680 lines): the same method, but
  written for the fixed root set `I4OuterRoot` with scales z^theta. It would have to be generalized
  to letters given by (coefficient, exponent) data.
- `HplCert.integral_eq` (fixed letters 0, 1, -1): not needed. The last step, int_0^1 Phi db, is
  already proved (`i7d1_integral_fiber`). It could replace D1Outer but saves nothing.
- `I4Kron`: yes, for the 209 derivative certificates.

Estimate:
- G-words on (0,oo) with negative moving letters, regularized value at oo, and the generic
  integration lemma: 900-1,300 lines;
- the total differential of G(w(y); oo) under the integral sign: 700-1,200;
- regularized limits by scale splitting (generic): 1,500-2,500, or 600-1,000 if generalized from
  i4p2c;
- generated data and certificates for 209 objects plus 3 integration steps: 1,200-1,800;
- changes of variables g, z, Fubini, integrability from `i7d1_fiber_eq_linear`: 600-900.

Total 5,000-7,500 lines alone. A shared library with I4 (i4p2a/i4p2c already have the scale
stages and the moving-letter words for one parameter) brings the I7-specific part to about
2,500-3,500 and the whole to about 4,000-5,500. One library can serve both, provided it is stated
for an arbitrary finite letter family with positive-coefficient rational letters and
(coefficient, exponent) asymptotics at the base point. I4 is the case of one parameter z; I7
needs three successive parameters, which only means applying the same theorems once per variable.

## 6. Open items
- None for the verdict. Not done: tracing the gnum.py fault at weight 4 (section 3). It does not
  affect the derivation.

## Files
r3/gnum.py (numerical G at 40+ digits, Taylor transport and log expansion at oo),
r3/gsym3.py (the algorithm), r3/w0.py (sigma, V, a), r3/w5.py (fiber in s and the comparison
with the Lean lists), r3/chk0.py, r3/chkfib.py, r3/direct.py, r3/fib2d.py (checks), r3/stats.py (sizes),
r3/W2c.pkl, W3c.pkl, W4c.pkl, fiberLow.pkl, fiberHigh.pkl.
