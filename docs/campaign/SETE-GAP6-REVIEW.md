# Review of ASSEMBLY-GAP-v6 (16dc6b0) and MIRROR

Refute-first, 2026-12-24. Marks: [C] verified by computation, [H] verified by hand, [S] suspected.
Programs and outputs: `review/v6/`. No fetch, no Lean build. Files read: the five `v6-*` files.

## Verdict

| object | verdict |
|---|---|
| Deduction (M) + (D) + (L) => hcross, given the inputs | **HOLDS** |
| Filter: real eps with 4 - 2 eps irrational | **HOLDS** |
| Lemma 2 for the factors of the letters (row 13) | **HOLDS** |
| Lemma 3 and steps 1, 2 (row 14) | **HOLD** |
| Lemma 4 (row 24) | **HOLDS**; one line to add (finding 1) |
| MIRROR (row 23) | **HOLDS** |
| Repairs in IPRIME-SOFT section 7 | **HOLD** |

I found no wrong constant or sign, no circularity and no exchange of limits. hcross stays open because of rows 15 and 8.

## 1. Section 4

**Filter** [H]. l is NeBot and lies below the punctured neighbourhood. The set of eps with 4 - 2 eps irrational does not contain 0.

**Lemma 2, factors** [H + C]. I tried to break remark 2 (sharp constants, exponent sum a_i instead of F/U).
- The polar set is {r_i >= 0 on the photons}. It contains r+ and r-, and r- has photon entries 0. One monomial of U is minimal for the three vectors, and they have the same photon signs. So they lie in one cone of the cut fan, and a ray has one sign.
- If h_r = 0, then r >= 0 and o_r >= 1, since after combining over U^k all exponents are >= 1.
- Where a photon tends to infinity, e^{-a} is flat; elsewhere it is smooth. So Proposition 3 of VU applies with this exponent.
- [C, `row22.py`, own code] The numerators of V2 and Q2 - W2 for f2a and f2b, combined over U^k with d symbolic: 12 and 8 polar rays, all of one sign; the h = 0 rays are unit vectors with orders 1 to 3.

**Start of the continuation (row 22)** [C]. For these combined numerators every monomial converges at fixed photon parameters for **all d > 2**. This is more than the 3 < d < 5 that is claimed.

**Lemma 3** [H]. Attacks that failed:
- *Poles of single terms at t > 0.* They cancel in the sum, because the sum equals H(t), which is holomorphic for Re t > 0. The identity theorem is applied on a plane without a discrete set, which is connected.
- *The line t sigma_Q inside a polar hyperplane.* The slack along it is L_r + t sum |r_i|, summed over photons. It is constant only for rays without photon entries, and those have L_r >= 1 (bare terms, labels) or L_r > 0 (sharp constants, d > 2).
- *Different electron variables.* Only the electron integrals rho_k(a) enter.

**Step 1** [H]. One t serves all Q. A renaming pi sends (Q, sigma_Q) to (pi Q, sigma_{pi Q}), so the sum over Q is invariant for each fixed t. The identities of Theorem S and Prop. I(c) are used only after the renaming and after the electron integration. No single letter has to be regular, only convergent for large t.

**Step 2** [H]. (FAM) is needed for each family only as integrability at one fixed d. The product rows are regular by Lemma 2 and (D2).

**Lemma 4** [H + C].
- *Item 1.* The slacks are linear in (s, K). Every slice at K > 0 is convex and not empty, and no polar hyperplane contains a slice, since r != 0. So the fixed-K continuation is the restriction of the joint one. This closes the gap in my proof.
- *Item 2.* I derived the formula again; it is right. poch(s_i, gamma_i)/s_i is a polynomial because gamma_i >= 1, and L_p - |gamma| is 0 or 1.
- *Item 4.* The normalization with Gamma(s_i) and |s| - k is right.
- *Item 5.* The step "scale first" is right: put x_b = lambda y. The k-th derivative at 0 gives lambda^{-k}, so |s| is replaced by |s| - k in both forms.
- *Item 6.* I derived the constant again; it is right, and the integer L_p j - |alpha| - |n-| is >= 0.
- *Test* [C, `lem4.py`]: the formula of item 6 for ten f2b labels at d = 3.9 and 4.1, nine of them with a power <= 0, against my own reduction to master integrals. Relative differences are at most 1e-8. Examples at d = 4.1: (1,-1,2,2) 1015.07647775 against 1015.07647779; (-1,-1,2,2) 4519.98966742 on both sides.

## 2. MIRROR

- **Permutation** [H]. The word of f3e read backwards is 2 0 2 1 1 0. Renaming 2, 0, 1 to 0, 1, 2 gives the word of f3b. So photons 0, 1, 2 of f3e play the role of photons 1, 2, 0 of f3b, that is g_e(a0, a1, a2) = g_b(a2, a0, a1). The same renaming takes f3f to f3d. The electron maps agree with the segments.
- **Lemma T and the projector** [H]. The three signs are right: first term fixed, the two parts of the second change places, and in the third the sign of the commutator cancels sigma_i.
- **Bare numerators** [C, `mirtrace.py`, own gamma matrices modulo a prime]. All three projector terms separately, position j against 4 - j: d = 4 all five positions for both pairs, d = 6 one position for each pair. With a unit matrix in place of the self-energy: all four positions. The control j against j agrees only at j = 2.
- **All letters at generic d** [C, `mirr_cmp.py`]. MIRROR lists this as not checked by machine. I evaluated every forest term at one point, exponent by exponent, at d = 4 and two random d modulo a prime:

| pair | equal terms | without photon renaming |
|---|---|---|
| f3b / f3e, with mass row and soft letters | 18 of 18 (4 of them vanish on both sides) | only the 4 vanishing ones |
| f3d / f3f, with P and Q exchanged | 6 of 6 | 0 of 6 |

  The programs are those of the ray scans, not new ones. Their f3e and f3f numerators are the renamed tables of the partner, so this tests the letters, and `mirtrace.py` tests the numerators.
- **Regulator, regions, constants** [H]. R is symmetric. The product of Gamma(nu) is 2 for b, e and 1 for d, f. CT stands in f3c, so the shares of b, d, e, f are 0.

## 3. Findings

**1. LOW. Lemma 4: "The completion labels are scaleless; their line value is 0" has no argument.** The labels with a power <= 0 are the normal case, so this is worth one line.
*Repair* [H]. Let Z be the lines with power <= 0. The label is scaleless if P restricted to x_Z = 0 has a direction r with r.m = g constant on its monomials. Integration by parts along r gives (r.s - gK) M = K sum_m c_m (m.r - g) M(s+m, K+1). In the normalization J, every monomial that contains a line of Z carries poch(s_i, m_i), which vanishes at s_i = 0. The others have m.r = g. So (r.s - gK) J = 0 on s_Z = 0, and J = 0 there by continuity. By item 4 the powers < 0 reduce to this case.

**2. LOW. Radius.** Section 0 says rho <= 1/7. The Lean bounds of rows a, d, j hold for 1/50 and of c for 1/48. So write rho <= 1/50. Nothing depends on it.

**3. LOW. Lemma 1 and "terms".** Combining the numerator over a power of U is also needed for the two-loop sharp blocks **inside three-loop letters**, not only for the constants themselves: single r-monomials have electron integrals that converge only logarithmically or not at all. Say so in the definition of a term. For step 1 it is enough that each whole letter converges.

**4. LOW. Start of the continuation in Lemma 2.** For the sharp constants add: "electron-only rays have L_r > 0 for d > 2, by the combined numerator". Only then is I_Q given by a convergent integral for large t.

**5. LOW. Wording in item 6.** "a derivative of P^{-K-j} has degree at most L_p - 1" should read: each derivative lowers the degree by 1, so |alpha| <= L_p j - |n-|.

**6. LOW. Row 11.** h != 0 has been tested at one loop (REVIEW-LOWER section 1, row AF). Two loops with h != 0 are not needed: Z_2 is used through x^2 only.

**7. LOW. MIRROR** still cites v5 for the counterterm share ("one of a, c, g, h, i, j"). v6 fixes f3c.

**8. LOW. hdiag.** Section 1 lists hdiag among the hypotheses that stay. The newest wrapper `isFormFactorPair_vertexSetE_pauli_limit_of_remainders` (he6 7a07529, read in earlier rounds) has no hdiag; it has hmodel, hDR, hcross, hasm, h1, hN, hN0. Cite that theorem.

## 4. The input table

"d" says whether real irrational d near 4 is enough for the row.

| # | form of use right? | status after this review | d |
|---|---|---|---|
| 1 TOT-M | yes | [P], read | d = 4 only |
| 2 `onePv`, `twoPv` | yes | [P]; **a part is unread** | d = 4 only |
| 3 Props. A, B | yes | [P], read | d = 4 only |
| 4 Prop. C, splitting | yes | [P], read twice; repairs read here. Uses (K1) of row 8 | d = 4 only |
| 5 (N), three loops | yes | exact, two programs; a third modulo a prime | enough (polynomial identity) |
| 6 (N), one and two loops | yes | exact; own check | enough |
| 7 Prop. I, forest sum | yes | [P], read | **needs real d**; 3 < d < 5 |
| 8 (H1) to (H3), O12 | yes | **O3 to O6 and O12 modulo a prime** | enough; also used at d = 4 |
| 9 Theorem S | yes | [P] given 8, read | enough |
| 10, 11 W1, W2 | yes | [P], read twice | enough |
| 12 Lemma 2, bare | yes | [P], two readers, two programs | enough |
| 13 Lemma 2, factors | yes | **read here, holds** | enough |
| 14 Lemma 3, steps 1, 2 | yes | **read here, holds** | enough |
| 15 (FAM) | yes; integrability at fixed d, plus domination for hDR and hmodel | a, c, d, j in Lean, f by mirror; **b (e), g, h, i open** | enough |
| 16, 17, 18 (L1) | yes | [P], read; a2 certificate in floating point | enough |
| 19 (L2) | yes | [P], read | d = 4 only |
| 20 (L3) | yes, after symmetrizing | [P], read, repairs made | enough |
| 21 (R) | yes | exact | any |
| 22 Lemma 1 | yes, with finding 3 | [P]; own check for the two-loop constants | enough |
| 23 mirror | yes | **read here, holds** | enough |
| 24 Lemma 4 | yes, with finding 1 | [P]; **the joint continuation read here, holds** | enough |
| 25 Lean densities = J_f | yes; only where a Lean result of row 15 is used | reading and points | enough |

I found no input that is used but missing from the table. Owners: v6 has no owner column any more; only rows 15 and 8 need one.

## 5. Final list for hcross, on paper

**Closed** (proved and read by someone other than the author): rows 1, 3, 4 (given 8), 5, 6, 7, 9 (given 8), 10 to 14, 16, 17, 19 to 24.

**To write** (small, no open mathematics seen)
1. Findings 1 to 8 above.
2. Row 22: one proof in one place.
3. Row 18: an exact certificate instead of floating point. The margins are far above the solver error.

**To read**
1. The unread part of row 2.
2. Row 25, when a Lean bound is quoted on paper.

**Open**
1. **(FAM) for f3b, f3g, f3h, f3i** (f3e by mirror). This is the only analytic gap.
2. **Row 8: O3 to O6 and O12 exactly.** Rows 4 and 9 rest on it, so (M), (D) and (L) all do.

**Lean only:** unchanged from REVIEW-GAP5, with two changes. Lemma 4 is now a statement about `jetVal`, and `jetVal` is still to be set up for the facet families. Lemma E (appendix) was not reviewed; nothing depends on it.
The final theorem also needs hmodel, hDR, hasm, h1, hN, hN0.

## 6. Not checked

- Lemma E and `DRSIDE.md`.
- `H3-v4.md`, PS and ROUTE were not read again; rows 7, 8, 9 are taken from earlier rounds.
- The Lean text of `jetVal` was not opened; I compared the formula of item 6 with integrals, not with the file.
- That all slopes along the Lean line are >= 1 (item 3): taken from the note.
- No three-loop value of Lemma 4.
- In `lem4.py` a face without scale is set to 0 by the argument of finding 1. My reduction gives 0 for these two labels as well.

## Added by the orchestrator

Row 18: the certificate of the laptop session (`a2glue/exact.py` on set-e-study-scripts) is exact, in integers and fractions. Row 8: O2 to O6 and O12 are now exact except the C-letter values, by OBLIGATIONS-EXACT.md (21722e2 on he6-scheme-notes), not yet read by us.
