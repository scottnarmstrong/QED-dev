# O2 to O6 and O12 of `H3-v4.md`: from "modulo a prime" to exact

Packet `scheme`, 2026-12-24. Paper and scripts, no Lean. Scripts and outputs: `plans/scheme/work/obl/`.
**Exact** means: identity of polynomials in ℤ[means, covariances, d], all coefficients compared, d a variable, no prime and no evaluation point. Input: the Lean tables (target + completion) and my own two-loop traces.
N is the numerator lifted to the powers of the Lean density. On a soft face X the photons of X have weight −2 and the electron lines whose open photons all lie in X have weight −1. Soft means count 1, soft covariances 2. Hard variables: u = 1/(2V), x, ….

## Result

| item | now | justification |
|---|---|---|
| **O2** mass row: M/2 = Ins − cG with Ins = Δ, the unit insertion | **exact** for f3b, f3g, f3j (`b, g, j.out`), f3h (blocks A, B and AB) | polynomial identity; the only one among 100 pairs of factors tried. In my traces the propagator sign −1 is dropped, so it reads −Δ − cG there. f3h: `plans/f3hdef/forest.py`, rerun by me |
| O2, rest: vertices, two-loop blocks | [P], unchanged | leading parts are defined by degree; Prop. I. No table is involved |
| **O3** which soft faces need a letter | **exact**, table below (`soft_*.out`) | lowest weight of N on each of the 7 faces, 8 families; f3e, f3f by `MIRROR.md` |
| O3, terms after a hard UV letter | **exact** | a sharp letter keeps a part of the monomials of N in the hard variables, so the order cannot drop (P, PA of f3b, f3g checked: 1). For the mass row, Δ has order ≥ 1 on every face of the photons 0, 1, except order 0 at E (f3b) and C (f3j), where AE and AC are in the lists (`delta.out`) |
| O3, omitted forests with a soft photon inside a sharp block | [P], Lemma P0′ | not needed as a computation |
| **O4**, K1: leading part = c·lead(label), c free of the soft variables | **exact**: f3b D, AD, E, AE, BE, ABE; f3g D, AD; f3i C, AC, PC, PAC (BC, PBC by the exact symmetry 1 ↔ 2); f3j C, AC, PC, PAC, D, AD; f3h D, E, AD, C sum | coefficient comparison. In one-photon letters of critical weight 1 the only soft monomial is the mean, so K1 says only that weight 0 is absent |
| O4, value of the D letters | **exact** for f3b, f3g, f3j: the same c for all three | c = 16F + total derivative, formula (1) below |
| O4, value of the C letters | **not exact.** Theorem 1 of PS-v6 [P]; f3i, f3j also [X], [N] | see "Open" |
| **O5** T_C(T_D N) | **exact**: f3b, f3j, f3h | lead_C(E[D₃D₄]) = lead_C(E[D₃])·E[D₄] at k₀ = 0, and the analogue for f3b; f3h by the exact D letter (`plans/f3hdef/terms.py`, rerun) |
| **O6** | **exact**: in f3b the B part and its row have weight 7 along D, critical 3. In f3h {D,A} − {D,C,A} = 0 as polynomials, also with A after D | `b.out`; `terms.py` |
| **O12** f2a | **exact**: lead_D(N) = 128·lead([2,1,1]+[1,2,1]+[1,1,2]); one-soft faces have order 0; B along D weight 6, critical 2 | `two.out`; controls (without [1,1,2]; 129) fail |
| **O12** f2b | **exact**: lead_D(N) = 128·lead[2,2] + 256·lead[3,1]. The letters with the mass row: Theorem L of `LOWER.md` | `two.out`; controls (255; without [3,1]) fail |

**Formula (1).** With x = α/V and F the one-loop F₂ numerator on an electron line of power 2,

    c − 16F = u q [2 − (d/2+1)x] − ½x²(2−x) q,      q = −256(d−1)(d−2)²,

and the right side times αV^{−d/2}e^{−Vx²} is d/dα[α²V^{−d/2}e^{−Vx²}·u q]. So ∫c = 16∫F at every fixed photon parameter.

**Orders of the bare density (O3), d symbolic.** A letter is needed exactly where the order is ≤ 0.

| | 0 | 1 | 2 | 01 | 02 | 12 | 012 |
|---|---|---|---|---|---|---|---|
| f3a | 1 | 1 | 1 | 1 | 2 | 1 | 1 |
| f3b | 1 | **0** (E) | 2 | **0** (D) | 3 | 1 | 1 |
| f3c | 1 | 2 | 1 | 2 | 2 | 2 | 1 |
| f3d | 1 | 1 | 2 | 1 | 3 | 2 | 1 |
| f3g | 1 | 1 | 2 | **0** (D) | 3 | 3 | 1 |
| f3h | **−1** (C) | 2 | 2 | **0** (D) | **0** (E) | 4 | 1 |
| f3i | **0** (C) | 2 | 2 | 1 | 1 | 4 | 1 |
| f3j | **0** (C) | 2 | 2 | **0** (D) | 2 | 4 | 1 |

These are the letters of the forest lists and no others. The table covers these faces only. Rays that scale other electron lines remain with the margin scans of (FAM). In f3h the order −1 cancels in the sum over 1, A, B, AB [exact, `forest.py`].

## Open

**The value of the C letters**, c = −4F₂[f2a] (f3i) and −4F₂[f2b] (f3j) after the electron integration.
- It is not an identity of numerators. It is one up to total derivatives in the electron parameters, with a rational primitive.
- [X] `ccoef3.py`: such a primitive exists modulo 2³¹−1 at random (a₁, a₂, d): 3 points for f3j (182 unknowns), 2 for f3i (2907 unknowns). With −3 in place of −4 there is none.
- [N] `ctest.out`: ratio −4 to 12 digits (f3j, d = 4 and 4.3) and 9 digits (f3i, d = 4), at one pair (a₁, a₂).
- I have no primitive with symbolic a₁, a₂, d, and no degree bound small enough to make the points a proof. The proof is Theorem 1.
- The values of the E letter of f3b and the C letter of f3h were not recomputed here. They rest on Theorem 1 too.

## What Lean will need

| check | size (monomials, d expanded) | for |
|---|---|---|
| leading part = letter | f3b: D 96, AD 54, E 368, AE 166, BE 32, ABE 17, Δ along E 51; f3g: 96, 54; f3j: D 64, AD 36, C 555, AC 135, PC 92, PAC 29; f3i: C 3537, PC 291, AC 32, PAC 17 | domination (FAM). f3j has its domination proof in Lean already (`SetEF3jSharpDom.lean`) |
| mass row | row, Δ, G: f3b 7341, 2044, 2550; f3g 8716, 2269, 3191; f3j 3588, 682, 1306; f3h 901, 238, 232 | value of the UV letters in hcross. The table of G is not in Lean |
| formula (1) | 16 | value of the D letters. One check for three families |
| f2a, f2b along D | 6 and 2 | S₂ in hcross |
| f3h: {D,A} pair | none beyond `fhSoft_eq`, which is proved | |
| value of the C letters | not a small check: a primitive has 57 nonzero coefficients (f3j) and about 1100 (f3i) already at one numerical (a₁, a₂, d) | hcross. Better proved by the argument of Theorem 1 |
| orders (O3) | none separate | contained in (FAM) |
