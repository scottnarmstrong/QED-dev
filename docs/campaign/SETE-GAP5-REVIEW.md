# Review of ASSEMBLY-GAP-v5, IPRIME-SOFT (Prop. C) and PROOF-SOFT-v6 as used there

Refute-first, 2026-12-24. Marks: [C] verified by computation, [H] verified by hand, [S] suspected.
Scripts and outputs are in `review/`: `ring.py`, `propc.py`, `propc.out`, `two.py`.

## Verdict

| object | verdict |
|---|---|
| Deduction (M) + (D) + (L) => hcross | **HOLDS WITH GAPS**: one missing step (complex d) and list errors; no wrong constant or sign |
| Match with Lean `hcross` | **HOLDS** |
| (D4), Lemma W1, Lemma W2 | **HOLD** [H] |
| Proposition C, splitting lemma | **HOLDS** [H]; termwise orders confirmed on the complete fans [C] |
| Model side without cut-off, (I') and (FAM) | **HOLDS** |
| Theorem R with a smaller radius | **suffices** |
| Circularity, double limits, numerical values used | none found |

hcross itself stays open, because of the inputs listed at the end.

## 1. Sections 3 to 5

**Ring identity (R)** [C, `ring.py`, own code]. With all bare functions, V = W, Q, S1, S2 formal: a3 - J3 = G exactly, F_{2,3} cancels, and the formula for y2 is right. With V != W it fails.

**(D4)** [H].
- On C_Q the weight has modulus <= 1 on R_Q, C_Q is connected and contains the domain with large s. So the continuation is the convergent integral there.
- A real linear form that vanishes at 0 vanishes at i tau. Its leading polar coefficient cannot vanish on all imaginary points of the hyperplane, since these are a maximal totally real subset. So the function is unbounded along a sequence in C_Q, a contradiction.
- After all hyperplanes through 0 are excluded, the value at 0 is the limit from C_Q. A common delta is then allowed. (D4) uses only linearity and (D1) for the terms.

**W1** [H]. The derivative in p at p = 0 exists although the block is massless. After differentiation the worst electron factor is |l|^-3, which is locally integrable for d > 3, and its translates are continuous in L^1_loc. Add this sentence; "Prop. I (b) allows the differentiation" does not say it.

**W2** [H]. ubar d^mu[A pslash + B] u = [A + 2(A' + B')] ubar gamma^mu u is the slope of A(z^2)z + B(z^2) at the shell. The Pauli structure drops out at zero transfer. Only irreducible lines are hit, and both sides carry the same h(x).

**(D) step 3, constants** [H]. setEConst(d)*P(d) = kappa(d), 8/512 = 1/64, 48*setEConst(4) = 1/64.

**(L)** [H]. The filter for (lambda, Lambda) is countably generated, so dominated convergence applies, jointly. (4, lambda, Lambda) and (d, 0, infinity) are never varied together.

## 2. Match with Lean (origin/he6 7a07529)

Read, not built: `SetECrossFinal.lean`, `SetEThreeLinks.lean`, `SetECtTotalMain.lean`, `SetEInterior.lean`.
- The displayed hypothesis is literally the Lean one. The filter is (lambda, Lambda) jointly, times l, with l <= punctured neighbourhood of 0 in C.
- `setEConst d` = (4 pi)^(3(2-d/2))/(512(d-1)(d-2)); `setEConst_four` = 1/3072. As in v5.
- `ctCoeff` = 64 pi^6/e^6 * Im(ctTotalValue), so the unit is (alpha/pi)^3 and the factor 1/64 is right.
- `setERegulator` is prod(e^{-(m_gamma/m)^2 a} - e^{-(Lambda/m)^2 a}): R of v5.
- The constants of `aF3a` to `aF3j` are 1/3072 (a, c, d), 1/6144 (b, g, i), 1/12288 (j), 1/18432 (h): setEConst(4)*prod 1/Gamma(nu), as in v5.
- Index 4 = 1 and 5 = 3 are forced for rm, rd, dr, fin. v5 respects this by keeping CT_DR out of b, d, e, f.
- The newest wrapper, `isFormFactorPair_vertexSetE_pauli_limit_of_remainders`, has `ha` and `hdiag` proved. v5 lists hdiag as still standing: outdated.

## 3. Proposition C and the splitting lemma

I could not refute it.
- **Hard factor** [H]. Every line kept in H is covered by a hard photon, so Re D >= delta_0 at kappa = 0 on the contour. The line after the left end of each hard photon gives distinct lines. A kappa-derivative costs alpha*|dD|, which is bounded after the alpha-integral.
- **Splitting** [H]. H is entire in kappa. The rules (transverse average, p.k -> (K - D)/2, truncation) are linear with constant coefficients. So the coefficients depend on hard parameters only.
- **Order count** [H]. Order <= 0 with K^i D^-n forces n >= 2 + 2i. A q-derivative of a soft line changes k/D^2 against 1/D and is counted in the same order.
- **Independent test** [C, `propc.out`, `two.py`]. On the complete fan (F) of each of the ten families, for every single term (bare, UV, soft; in f3h the six grouped pieces) and every ray without a photon at infinity, the order with the weight R at d = 4 is >= 1. Between 83 and 325 (term, ray) pairs per family, no exception. The same for all terms of j2 and y2. This replaces the bounded ray lists in IPRIME-SOFT section 1. It is mod p at one random point, so it is a check, not a proof.

Small repairs: (E2) is stated for r < nu; state it for r = nu as well, because lines "bounded by C" can have label power 0. Say that R4 and "deleted extra pairs" are not needed, as section 0 item 2 already does for the pairs.

## 4. Findings

**1. MEDIUM. (D) is proved for real d only, but Lean needs complex d.** The filter l is any filter on complex eps. Prop. I (ROUTE section 3a) is stated for real 3 < d < 5: its proof uses a positive measure of dimension d, and its Tonelli bound uses positivity. Section 4 of v5 applies it at complex d.
*Repair.* Prove (D) for real d near 4. Then both sides are holomorphic on the punctured disc 0 < |d-4| < r: DR[.] by (D1), since the poles lie on hyperplanes in (d, delta) that miss delta = 0 there; the integral of J_f by the majorant of (FAM). The punctured disc is connected, so the identity theorem gives (D) for complex d. The same line is needed in (L3). It needs (D1) as a joint statement in (d, delta).

**2. MEDIUM. Inputs used but not listed for the place of use.**
- Row 13 ((D1) at two loops, with insertions, and for the one- and two-photon letters) is also used in **D**: (D2) needs it for each factor F_{2,2}, F', V2, S1, S2, J2, and W2 needs it for the two-loop Pi and F1. The table says L only.
- Row 9 (Theorem S) is also used in **L**, in its charge-side form: soft terms of f2a + f2b = S1 j1 + S2. That is Theorem 1, second line, and the definition of S2.
- The mirror statement for **UV letters** (f3e from f3b, f3f from f3d) is used in steps 2 of sections 3 and 4. PROOF-SOFT section 5 writes it for f3e and f3b only. The same reflection argument covers f3f; write it.

**3. MEDIUM, partly closed here. (D1) for letters and at two loops.** DR1-v2 proves the bare case; for the letters it says "checked on paper". A pole through delta = 0 at every d needs a term with order <= 0 and kappa = ord prod U = 0. I listed all single terms with order <= 0 on the complete fans of the ten families and of j2, y2 [C]: the pairs (order, kappa) are (0,1), (0,2), (0,-2), (0,-4), (0,-6), (-1,-2), and **kappa is never 0**. The only shifted pole is at d = 5. So no obstruction at any d near 4 appears, for bare terms and letters alike. Not covered: Pi' and separate mass insertions, which are not terms of these densities; the written argument for the cuts a_i = 1 for letters.

**4. MEDIUM. Row 6, (N) for F1 and Sigma of f2a, f2b at d != 4, has no owner** and is needed in M (d = 4), D and L. It is a finite computation: compare the symbolic-d tables in `m3/densities.txt` with explicit traces at a few integer d plus a degree bound.

**5. LOW. Statuses.**
- Row 15: `aSharp_dominated` is in Lean on he6. Proved: a, c, d, j, and f by mirror. Open: b, g, h, i, and e by mirror.
- Row 17: M3 is reviewed, holds.
- Rows 4, 10, 11, 14: read here, hold.
- "The weakest points: 15 (six families)" becomes five families, four to prove.

**6. LOW. Mod-p evidence inside "[P]" rows.** Row 8 rests on O2 to O6 and O12, partly [X]: random points, two values of d. (FAM) for the open families is [X] too. These must become exact before hcross is proved on paper.

**7. LOW.** Section 2 defines b_f to include 1/prod Gamma(nu). Repeat this in the statement of row 15, since the Lean densities leave it out.

## 5. Theorem R with the smaller radius

It suffices.
- (D) uses (FAM) only at each fixed d near 4, and hcross only as d -> 4. Any common r > 0 works; take the minimum over the ten families. With the bound as stated r < 2/kappa, that is r < 1/7 for f3j (kappa = 14 on non-flat terms). Theorem R absorbs flat rays by a larger N.
- (L1): the radii are 1/4 for j2, y2 and 1/5 for a2. The Lean bounds have 1/50 (f3a, f3d). All are fine.
- Theorem R bounds the density jointly in electron and photon parameters. By Fubini this gives the integrability after the electron integration that (D4) uses.
- (M) does not use (FAM). The hypotheses hmodel and hDR of the final theorem do.

## 6. What is still unproved for hcross

**Paper, not refereed or not written out**
1. The extension from real to complex d (finding 1). Not written.
2. (L2) for F, F', j1, j2, y2. Follows from Props. A to C, Prop. I, W1 and the charge side of Theorem S. Not written.
3. (L3) for j2, y2 (being written) and for F, F', j1 (one line).
4. (D1) for the letters and at two loops with insertions: the written argument (finding 3).
5. Mirror reflection for the UV letters of f3f and f3e.
6. a2 gluing: a reader is at work; I read its statement and structure, not its certificate.
7. Majorants of F, F', j1 (PROOF-SOFT section 10): not reviewed by me.

**Open**
1. (FAM) for f3b, g, h, i (e by mirror): exact (V) and the cone certificate.
2. (N) for F1 and Sigma of f2a, f2b at d != 4.
3. O2 to O6 and O12 where the evidence is mod p.

**Lean only** (paper proof or exact computation exists)
1. TOT-M as a statement, with the values of `onePv`, `twoPv`. (`total_ward`, `ctTotalLink` exist.)
2. (N) at three loops for d != 4 and the identification of the Lean sharp densities with the letters.
3. Props. A, B, C; Prop. I and the forest sum; W1; W2.
4. Theorem S for the six families.
5. (D1) to (D4), the meromorphic continuation in several variables.
6. Majorants (L1) for all six lower functions, and Theorem R.
7. The ring identity and the assembly of (M), (D), (L).

Not needed for hcross but for the final theorem: hmodel, hDR (from (FAM)), hasm, h1, hN, hN0.

## 7. Not checked

Prop. I, H1 to H3 and Theorem S were read, not re-derived. TOT-M was taken from its audit; I read the Lean definitions only. The rank tests of IPRIME-SOFT were not rerun. No Lean build. W2 at two loops was not tested numerically.

## Added by the orchestrator

Finding 1 can be avoided: in `SetEThree.isFormFactorPair_vertexSetE_pauli_limit_of_remainders` the filter `l` occurs only in the hypotheses, so it may be chosen as the image of a real punctured neighbourhood of 0. Then (D) for real d is enough. Read in the Lean file, not built. Row 6 and parts of rows 13, 19, 20 are now written in LOWER.md (630662b on he6-scheme-notes), not refereed.
