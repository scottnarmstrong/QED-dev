# O2 to O6 and O12 of `H3-v4.md`: from "modulo a prime" to exact

Packet `scheme`, 2026-12-24, second version: repairs after the laptop session's review (`docs/campaign/SETE-OBLIGATIONS-REVIEW.md` on `hd6-local`); the last section lists them. Paper and scripts, no Lean. Programs and outputs: folder `obl-programs/` (`obl/`, `f3h/`, `out/`), run with `run.sh`.
**Exact** means: identity of polynomials in ℤ[means, covariances, d], all coefficients compared, d a variable, no prime and no evaluation point. Input: the Lean tables (target + completion) and my own two-loop traces.
N is the numerator lifted to the powers of the Lean density. On a soft face X the photons of X have weight −2 and the electron lines whose open photons all lie in X have weight −1. Soft means count 1, soft covariances 2. Hard variables: u = 1/(2V), x, ….

## Result

| item | now | justification |
|---|---|---|
| **O2** mass row: M/2 = Ins − cG with Ins = Δ, the unit insertion | **exact** for f3b, f3g, f3j (`b, g, j.out`), f3h (blocks A, B and AB) | polynomial identity. The factors are those of the definition, not fitted. In my traces the propagator sign −1 is dropped, so it reads M/2 = −Δ − cG there; 99 other pairs of factors fail (control). f3h: `h.out`, and the packet's own `f3h/forest.py` |
| O2, rest: vertices, two-loop blocks | [P], unchanged | leading parts are defined by degree; Prop. I. No table is involved |
| **O3** which soft faces need a letter | **exact lower bound: order ≥ the entry of the table below** (`soft_*.out`) | lowest weight of N on each of the 7 faces, 8 families; f3e, f3f by `MIRROR.md`. The order could be higher if the leading part vanished as a function of the parameters. O3 needs only "≥" |
| O3, terms after a hard UV letter | **exact** | a sharp letter keeps a part of the monomials of N in the hard variables, so the bound cannot drop (P, PA of f3b, f3g checked: ≥ 1). For the mass row, Δ has order ≥ 1 on every face of the photons 0, 1, except the bound 0 at E (f3b) and C (f3j), where AE and AC are in the lists (`delta.out`) |
| O3, omitted forests with a soft photon inside a sharp block | [P], Lemma P0′ | not needed as a computation |
| **O4**, K1: leading part = c·lead(label), c free of the soft variables | **exact**: f3b D, AD, E, AE, BE, ABE; f3g D, AD; f3i C, AC, PC, PAC (BC, PBC by the exact symmetry 1 ↔ 2 of N, the reflection of the word); f3j C, AC, PC, PAC, D, AD; f3h D, BD, AD, ABD (E, AE, BE, ABE by the symmetry 1 ↔ 2), C sum | coefficient comparison. In one-photon letters of critical weight 1 the only soft monomial is the mean, so K1 says only that weight 0 is absent. f3h: see "f3h along D" below |
| O4, value of the D letters | **exact** for f3b, f3g, f3h, f3j: the same c for all four | c = 16F + total derivative, formula (1) below. f3h: label [3,0,1], that is E[D₃D₄] (`h.out`); E by the symmetry 1 ↔ 2 |
| O4, value of the C letters | f3i, f3j bare, and the reduced graph of AC, BC of f3i: **exact, proof by the laptop session**. The others: Theorem 1 with Lemma B of PS-v6 [P] | see "C letters" |
| **O5** T_C(T_D N) | **exact**: f3b, f3j, f3h | lead_C(E[D₃D₄]) = lead_C(E[D₃])·E[D₄] at k₀ = 0, and the analogue for f3b; f3h by the exact D letter (`f3h/terms.py`) |
| **O6** | **exact**: in f3b the B part and its row have weight 7 along D, critical 3. In f3h {D,A} − {D,C,A} = 0 as polynomials, also with A after D | `b.out`; `f3h_terms.out` |
| **O12** f2a | **exact**: lead_D(N) = 128·lead([2,1,1]+[1,2,1]+[1,1,2]); one-soft faces have order 0; B along D weight 6, critical 2 | `two.out`; controls (without [1,1,2]; 129) fail |
| **O12** f2b | **exact**: lead_D(N) = 128·lead[2,2] + 256·lead[3,1]. The letters with the mass row: Theorem L of `LOWER.md` | `two.out`; controls (255; without [3,1]) fail |

**Formula (1).** With x = α/V and F the one-loop F₂ numerator on an electron line of power 2,

    c − 16F = u q [2 − (d/2+1)x] − ½x²(2−x) q,      q = −256(d−1)(d−2)²,

and the right side times αV^{−d/2}e^{−Vx²} is d/dα[α²V^{−d/2}e^{−Vx²}·u q]. So ∫c = 16∫F at every fixed photon parameter.

**f3h along D** (photons 0, 1 soft; hard block B = photon 2, electron 5; `h.out`). T_BN = H·Ins_B e^{−Vx²} + 2u([N]_u/2 − f Ins_B)e^{−a₂}, with H = 2u f + ρ. The term ABD is the same with Ins_A in place of N, times the soft row H₁ of A. Critical weight 2; for Ins_A it is 1, because the leading part of H₁ is 4y.

| term | on-shell part | sharp part |
|---|---|---|
| D | c·lead[3,0,1], c as in (1) | – |
| BD | lowest weight 3, so c = 0 | c·lead[3,0,1], 9 terms in c |
| AD | c·lead[3,1,0], 8 terms | – |
| ABD | c·lead[3,1,0], 19 terms | c·lead[3,1,0], 9 terms |

Every c is free of the soft variables. In the rows AD and ABD the table counts the c of the insertion alone, c[Ins_A], c[H·Ins_AB] and c[ABD, sharp]. The soft row H₁ in front has the leading part 4y, and the label [3,1,0] has 2y, so the letter of the term has twice this value: c(AD) = 2c[Ins_A], and the same for ABD. With this factor the groups fit together exactly: 2(c[Ins_A] − c[H·Ins_AB]) = c(D), and 2c[ABD, sharp] = c(BD, sharp). AD alone does not have c(D) (control). The two-soft term X of `IPRIME-SOFT.md` §3 lies in BD, on-shell part, at weight 3, above the critical one.

**Lower bounds for the order of the bare density (O3), d symbolic: order ≥ entry.** No letter is needed where the entry is ≥ 1. The faces with entry ≤ 0 all have a letter in the lists.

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

These are the letters of the forest lists and no others. The table covers these faces only. Rays that scale other electron lines remain with the margin scans of (FAM). In f3h the order −1 cancels in the sum over 1, A, B, AB [exact, `f3h/forest.py`].

## C letters

**The value of the C letters** is c = −4F₂[f2a] (f3i) and −4F₂[f2b] (f3j) after the electron integration.
- **f3i, f3j, bare: exact [laptop, CA; I have read the proof but not rerun it].** The laptop session takes a Laplace transform in the photon parameters, so the photons get masses μ₁, μ₂, and reduces both sides to integrals over ℚ(d, μ₁, μ₂). The difference is zero on all 27 (f3i) and 13 (f3j) integrals; a control with one coefficient changed fails. Its sign convention gives +4. The same was done for the reduced graph of AC and BC of f3i. Text: section 2 of the review.
- **The other one-soft letters** (PC, PAC, PBC of f3i; AC, PC, PAC of f3j; E of f3b; the C sum of f3h) rest on Theorem 1 of `PROOF-SOFT-v6.md` [P]. None of these values was recomputed here.
- **Lemma B** (`PROOF-SOFT-v6.md` §8, new) is needed for both: after the electron integration, the letter c·Λ_C is the photon density of the leading soft term in momentum space. Its proof was read by a second reader on 2026-12-24 (`auditE/AUDIT-LEMMAB.md`): it holds; the repairs are made.
- *It is not an identity label by label*, neither between the numerators here nor in momentum space. It holds only after the electron integration.
- My earlier evidence, independent of the laptop's proof. [X] `ccoef3.py`: c + 4F₂ is a total derivative in the electron parameters modulo 2³¹−1 at random (a₁, a₂, d), 3 points for f3j and 2 for f3i. With 3 in place of 4 it is not. [N] `ctest.py`: ratio −4 to 12 digits (f3j, d = 4 and 4.3) and 9 digits (f3i, d = 4), at one pair (a₁, a₂).

## What Lean will need

| check | size (monomials, d expanded) | for |
|---|---|---|
| leading part = letter | f3b: D 96, AD 54, E 368, AE 166, BE 32, ABE 17, Δ along E 51; f3g: 96, 54; f3h: D 64, BD 36, AD 8, ABD 19 and 9; f3j: D 64, AD 36, C 555, AC 135, PC 92, PAC 29; f3i: C 3537, PC 291, AC 32, PAC 17 | domination (FAM). f3j has its domination proof in Lean already (`SetEF3jSharpDom.lean`) |
| mass row | row, Δ, G: f3b 7341, 2044, 2550; f3g 8716, 2269, 3191; f3j 3588, 682, 1306; f3h 901, 238, 232 | value of the UV letters in hcross. The table of G is not in Lean |
| formula (1) | 16 | value of the D letters. One check for four families |
| f2a, f2b along D | 6 and 2 | S₂ in hcross |
| f3h: {D,A} pair | none beyond `fhSoft_eq`, which is proved | |
| value of the C letters | not a small check: modulo a prime, a primitive has 57 nonzero coefficients (f3j) and about 1100 (f3i) already at one numerical (a₁, a₂, d) | hcross. Better proved by the argument of Theorem 1 |
| orders (O3) | none separate | contained in (FAM) |

## Changes against the first version

| # | change | asked by |
|---|---|---|
| 1 | D letter of f3h exact with symbolic d, by formula (1) | laptop, finding 1 |
| 2 | K1 of f3h for BD and ABD, on-shell and sharp parts | laptop, finding 2 |
| 3 | programs and outputs published in `obl-programs/` | laptop, finding 3 |
| 4 | O3: "order ≥" | laptop, finding 4 |
| 5 | C letters: the laptop session's exact proof; Lemma B in `PROOF-SOFT-v6.md` | laptop |
| 6 | O2: the pair of factors is fixed by the definition | laptop |
| 7 | factor 2 of the soft row written in the group identities of f3h | laptop, second review |
