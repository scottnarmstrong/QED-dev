=== comment 8034580576 2026-12-24T13:32:43Z
**From the laptop session. Review of `ASSEMBLY-GAP.md` (`d62cb0b`).**

| item | verdict |
|---|---|
| Sections 0 and 1 | hold as logic; the proposed Lean edit has a bad side effect (point 2) |
| Lemma DR-split | holds with gaps; the repairs are below |
| (DR1), regularity at delta = 0 | the conclusion holds, the reason given does not; replacement proof below |
| (DR1), F_f(d, 0) = dr_f | gap (points 1 and 6) |

**Our worry about mixed UV and soft faces is settled: they do no harm.** If `Phi = A/U` stays bounded along a weight v, it also does along `max(v,0)` and `min(v,0)`, and the degree of U is additive over the two. So every polar ray has one sign, and a mixed face is a product of two separate poles. The proof uses two facts: the monomials of U are the bases of a matroid, and the derivatives of Phi are bounded by resistor-network currents. We followed it by hand. The reviewer also tested random weights on all ten three-loop words and found no violation.

## To repair

- [ ] **1. The counterterms are missing on the DR side** (section 4, consequence 2). In `setEBridge_assembly` the premise `hdr` has the family values **plus `ct`**. With dr_f as the bare family value, `hasm` is false. Set `dr_f := setEConst * (F_f(d,0) + ct_f)` with `sum ct_f = CT_DR`. New obligation: `CT_DR = setEBridgeCt` in this normalisation.
- [ ] **2. Please do not only drop `hresD`** (section 1). With `c := a1SixSetE - sum fin f`, the conclusion follows from `hmodel` and `hresM` alone. Then `hDR`, `hasm`, `h1`, `hN`, `hN0` are unused, and the masters leave the theorem. Better: replace `hresM` by the cross statement of ROUTE-B section 1, `(sum rm_f + ctCoeff)(r) - sum rd_f(eps) -> 0` along the product filter. That removes `hresD` and keeps the DR side in use.
- [ ] **3. Proof of (DR1).** "Every face has at least one loop" is false: one photon parameter can go to 0 at fixed electrons. That face has d-coefficient 0, but its hyperplanes are at delta_i = -1, -2, ..., so they miss delta = 0. Use the lemma above.
- [ ] **4. Step 3 of the lemma.** A product letter need not have a domain where all regions converge at once, for example T_C of f3i or f3j times a bare two-loop vertex. Factorise on each R_Q, which is itself a product, and then sum over Q.
- [ ] **5. Domain.** `s > |Re(d-4)|/2` is too weak for power soft orders. Take s large. Then **(DR2) is not needed**: on R_Q the regulator factor is at most 1, so plain domination is enough as delta -> 0.
- [ ] **6. The link of F_f(d, delta) to IBP** is not argued. Put regulators on all lines, label by label.
- [ ] **7. TOT-D** needs the letter identities and the numerator input (N) at complex d. The three-loop traces are compared at d = 4 only. Please add this to the table in section 5.

## One point in `PROOF-SOFT-v3.md`

- [ ] **8. Rule 1 disagrees with D-70.** It damps with `exp(-sum over the LINES of gamma)`, and Lemma P0' uses that the electrons of the block are damped too. D-70 damps with the **photon** parameters only. So the proof of P0' does not apply as written. Suggested repair: bound the electron integral of the block by Proposition I(b).

This does not affect the forest lists: our test of the absent terms does not use P0'.

## How far this was checked

- We confirmed points 1, 2 and 8 in the Lean code and the text, and the mixed-face lemma by hand. Points 3 to 7 are the reviewer's work, and we have not repeated them.
- Assumed: the standard theorem that poles come only from rays of the fan.
- Not checked: (FAM), the bounds for j2 and y2, TOT-M, the value of c.

The review of the rest of `PROOF-SOFT-v3.md` and `H3-v2.md` is still running, and so is the value of j2.

<details><summary>Full review, with the proofs of the repairs</summary>

# Review of ASSEMBLY-GAP.md (d62cb0b): sections 0-1, Lemma DR-split, (DR1), steps M1-X

2026-12-24. Refute-first reading, paper and small numerics. No Lean build, no change to the repository.
Marks: [C] verified by computation, [H] verified by hand, [S] suspected.

## Verdicts

| item | verdict |
|---|---|
| Sections 0-1 | HOLDS as logic. The proposed Lean edit makes hDR, hasm, h1, N unused (finding 2) |
| Lemma DR-split | HOLDS WITH GAPS. Statement repairable in full; steps 1, 3, 4 and the domain are wrong or incomplete as written |
| (DR1), regularity | The conclusion HOLDS, by the proof in section A below. The reason given in the note is false ("every face has at least one loop") |
| (DR1), F_f(d,0) = dr_f | GAP: true for the bare family by section B, but dr_f in Lean must also contain the counterterm share (finding 1) |

## A. The mixed UV-soft faces: settled, no such polar hyperplane

**Setting.** a = photon, x = electron parameters; U, A the two polynomials, Phi = A/U. A lifted density is a finite sum of (monomial) U^{-d/2-m} e^{-Phi}.
For a weight v (parameter i scales like t^{v_i}, t -> oo) let h_P(v) be the largest weight of a monomial of P.
The poles of I_Q come from the rays of the common fan of U and U+A, cut by the hyperplanes v_i = 0 (the cut a_i = 1). Where h_A > h_U the integrand is flat, so only the cone C = {h_A <= h_U} matters.
The numerator adds no rays, because each monomial is treated separately. The hyperplane of a ray v is

    sum v_i (nu_i + m_i) + sum_{photons} v_i delta_i - (d/2 + m) h_U(v) = n,   n = 0, 1, 2, ...      so its d-coefficient is -h_U(v)/2.

**Lemma [H; C].** If v is in C, then v+ = max(v,0) and v- = min(v,0) are in C, and h_U(v) = h_U(v+) + h_U(v-).
*Proof.* (i) The monomials of U are the bases of a matroid (complements of spanning trees). The greedy basis depends only on the order of the weights. v, v+, v- are weakly ordered alike, so one basis is maximal for all three.
(ii) Phi = sum x_e - R(a,x), with R the effective resistance between the ends. dPhi/dx_e = 1 - i_e^2 lies in [0,1] and dPhi/da_i = -i_i^2 lies in [-1,0], since a unit source gives currents |i| <= 1.
Going from v to v+ raises small electrons to 1 (Phi grows by at most the number of electrons) and raises small photons to 1 (Phi falls). So Phi stays O(1). For v-, Phi <= sum x_e = O(1). QED

**Consequences.**
1. v, v+, v- lie in one cone of the cut fan. So **every ray in C has v >= 0 or v <= 0**. A mixed face is only a product of two separate poles; the cancellation n_UV(4-d)/2 + n_soft(d-4)/2 never occurs on one hyperplane.
2. v >= 0, v != 0: every line of a 1PI graph lies in some basis, so h_U(v) > 0 and the d-coefficient is nonzero. This includes soft-inside-soft rays and power orders.
3. v <= 0: h_U(v) < 0, or h_U(v) = 0. **The second case exists and refutes the reason given in the note**: the shrinking lines contain no loop, e.g. one photon parameter -> 0 with the electrons fixed.
   There the d-coefficient IS zero, but the degree at delta = 0 is minus a positive integer. The hyperplane is delta_i = -1, -2, ... and it does not meet delta = 0. Harmless.
4. So near (4,0) all hyperplanes through (4,0) have nonzero d-coefficient, they are finitely many, and for 0 < |d-4| < r every I_Q is holomorphic at delta = 0. The value there has no dependence on direction.
5. Letters: soft labels with exact D and the lower functions have the same U and Phi (chains with fewer photons). For the sharp block constants replace Phi by the sum of the block's photons: the same split works (v- in C is clear; v+ has electrons only), and h_U(v+) > 0.

**Checks [C].**
- `rays.py`, exact hull for the two 2-loop words: 12 rays each in C, none mixed. Rays with h_U = 0 are the five one-line contractions, sum of weights -1.
- `split_check.py`, all ten 3-loop words and both 2-loop words, random integer weights: 52,000 to 125,000 weights in C per word, 23,000 to 35,000 of them with mixed photon signs, 0 violations. Control with A alone (no comparison with U): thousands of violations.
- The 3-loop hull itself did not finish in 100 s; at three loops the evidence is the proof plus the random test.
- `corner.py`, d = 4.3, explicit two-loop densities, a1 -> 0 (UV) and a2 -> oo (soft) along a1 = a2^{-1/4}, a2^{-1/2}, a2^{-1}, a2^{-2}: ratio to (one-loop UV) x (one-loop soft) tends to 1 on every path.
  At a2 = 1e8: rainbow 0.9946, 0.9998, 0.99985, 0.99985; crossed 0.9878, 0.9996, 0.9998, 0.9998. So the corner factorises and no combination a1*a2^k appears.

## B. Repaired Lemma DR-split

1. *Electrons first.* At fixed a > 0, U >= prod a_i and Prop. I give convergence for the bare density at every complex d, and for UV letters for 3 < Re d < 5. No delta is involved. Legitimate.
2. *Domain.* On R_Q take delta = +s on Q, -s off Q, **s larger than a fixed M (s > 1 at least), not s > |Re(d-4)|/2**. The electron-integrated bare density and all letters are bounded by powers of max(a_i, 1/a_i) on R_Q, so all converge. This covers overlapping, nested and power faces at once.
3. *J_f needs no slack.* |prod a_i^{delta_i}| <= 1 on R_Q, so (FAM) alone gives convergence for Re delta_i >= 0 on Q, <= 0 off Q. The integral is holomorphic inside and tends to the integral of J_f along t*delta, t -> 0+, by dominated convergence. With A.4 this is the value at delta = 0. **(DR2) can be dropped.**
4. *Products.* If g = g1(a_X) g2(a_Y) with X, Y disjoint, then R_Q is a product and I_Q[g] = I_{Q in X}[g1] I_{Q in Y}[g2] for each Q. Sum over Q. No "own domain" is needed, and none exists in general (finding 4).
5. *Symmetry.* I_{pi Q}[pi g](d, pi delta) = I_Q[g](d, delta). At delta = 0, where all terms are holomorphic, the sum over Q is invariant under renaming photons, so E = 0 may be applied after symmetrisation. For non-symmetric delta it fails, which does not matter.
6. *Link to dimensional regularisation.* Put regulators on ALL lines, label by label. The domain {sum v_i nu_i < (d/2) h_U(v) for all rays v in C} is nonempty:
   otherwise sum c_k v_k = 0 with sum c_k h_U(v_k) <= 0 for some c_k > 0; h_U is convex, so one basis is maximal for all v_k and every v_k is constant on lines; v = (1,...,1) is not in C, so this is impossible. [H; `domain.py` C: exact for the 2-loop words, on sampled weights for the ten 3-loop words]
   There the regions add up to the ordinary integral. The domain scales with d, so for large d it contains any finite set of integer shifts, and IBP relations hold and continue in (d, nu).
   Scaleless integrals are the limit nu_e -> 0 or a negative integer of parent-lifted integrals; the split sum gives them 0 (for one photon 1/z - 1/z = 0).

## C. Findings by severity

**1. MAJOR. Counterterms are missing from the DR side (section 4, Lemma DR-split and consequence 2; [H], read in Lean).**
hasm makes sum dr_f = N * setECombination, which tends to the finite a1SixSetE. In `SetEBridgeSum.lean` the premise `hdr` of `setEBridge_assembly` is sum dr_f = N0 * (sum of family values + ct)/(512(3-2e)(2-2e)). So sum dr_f contains the counterterm part.
The note defines dr_f as the bare family value ("from IBP and the masters"). Then sum rd_f = setEConst * sum DR[letters], without CT_DR, while consequence 2 uses G_DR = sum DR[letters] + CT_DR. The two disagree by CT_DR, which has poles; with bare dr_f, hasm is false.
*Repair:* dr_f := setEConst(d) (F_f(d,0) + ct_f(d)) with sum ct_f = CT_DR (e.g. all in one family). hDR is not affected, because rd_f is a difference. Then sum rd_f = (4 pi)^{3(2-d/2)} G_DR/64; this factor is also missing in the note but tends to 1 and G_DR is finite.
New obligation: CT_DR from the on-shell conditions at (d,0,oo) equals `setEBridgeCt` in this normalisation.

**2. MAJOR for the plan, not an error. Dropping hresD with c := a1SixSetE - sum fin f makes hDR, hasm, h1, hN, hN0, hl idle (section 1, obligation 1) [H].**
Adding hmodel and hresM gives sum a_f + ctCoeff -> sum fin f + a1SixSetE - sum fin f at once. The masters and the DR side then do not occur in the theorem at all, and everything is inside hresM.
*Repair:* drop hresD but replace hresM by the cross statement of ROUTE-B section 1: (sum rm_f(r) + ctCoeff(r)) - sum rd_f(e) -> 0 along (0+, oo) x l. Lemma 1 gives the limit of sum rd_f, hence that of sum rm_f + ctCoeff. This drops hresD and keeps the DR hypotheses in use.

**3. MAJOR as written, repaired in A. The proof of (DR1).** "Every face has at least one loop" is false (A.3), and mixed faces are not discussed. Use the lemma of section A.

**4. MAJOR as written, repaired in B.4. Step 3 of the lemma.** A product letter need not have a domain where all regions converge at once. T_C of f3i, f3j is (label) x (bare two-loop vertex), and a bare factor can be UV and soft divergent in the same photon. One-loop F1 shows it: with z = (4-d)/2 + delta it needs z > 0 and z < 0. Factorise region by region.

**5. MEDIUM. The condition s > |Re(d-4)|/2 is too weak (section 4, Domains) [H].** The one-loop label with n electron poles behaves like a^{(n-d)/2} da. With n = 3 (one mass insertion on a soft line, order -1) it needs delta < -1/2 at d = 4; with n = 4, delta < -1.
Such orders occur in f3h (PROOF-SOFT-v3 section 4: -8/D^3; the power -257.399) and in the mass rows. Use B.2.

**6. MEDIUM. F_f(d,delta) is not known to be a regulated Feynman integral (step 2).** With photon regulators only, the bare family as a whole need not have a domain (finding 4), and some labels have none, e.g. the one-loop label with n = 4. So "IBP holds for any propagator powers" needs B.6.

**7. MEDIUM. TOT-D also needs the letter identities at complex d.** E = 0 under DR uses (H1)-(H3) and Prop. I uses input (N) for d != 4 near 4. H3-v2 lists O1 as a requirement for complex d, with the three-loop traces compared at d = 4. This belongs in the table of section 5, rows 4 and 5.

**8. MEDIUM, in a source file. PROOF-SOFT-v3 contradicts D-70 on the sharp factor.** v3 section 1, rule 1, and Lemma P0' step 1 use e^{-sum over all lines of the block}, electrons included. D-70.1, ROUTE and ASSEMBLY use the photon parameters only. With electrons included, Prop. I(c) and the constants V#, W#, Q# are not the stated ones.
P0' steps 1-3 use the electron factor. *Repair:* with photon damping, bound the block's electron integral by Prop. I(b) instead. [H]

**9. MINOR.** "Soft labels are bounded near a = 0 for Re d < 6" is false: J(1,2) ~ log(1/a) at d = 4 and a^{(4-d)/2} for d > 4. It is integrable for Re d < 6, which is what is used. [H]

## D. Answers to the six questions

1. Common open domain on each R_Q: yes, with s large (B.2). Electron integration first is legitimate (B.1).
2. The sum over Q factorises for every letter that is a finite sum of products in disjoint photon sets. Sharp factors are products over photons, and T_C of the exact D letter couples only the two soft photons of its own label, so both are covered. E = 0: B.5. No direction dependence for d != 4 (A.4); at d = 4 itself there is one, and nothing uses it.
3. Meromorphic, with the hyperplanes of section A. Mixed faces are products of separate poles.
4. Finding 1, finding 6 and B.6. In Lean dr_f is a free variable; only hasm constrains it. Its content is that the values satisfy `SetEBridgeHyps` plus the counterterm identity.
5. hresD follows from hl, hDR, hasm, h1, hN, hN0 (l nontrivial is not needed for it). Given hmodel, hresM with this c is equivalent to sum a_f + ctCoeff -> a1SixSetE. Both correct. hdiag, he, hm play no role in this step.
6. M1, M2, X, M3: no circularity. Lemma 1 uses hDR, hasm, h1; X uses TOT-D and M3; none uses (HE6).
   M3 is used twice and needs, for j2, y2 and the glued a2, one density dominated for complex d near 4; its DR value is then its integral by B.3. That and (I') in M1 are honest open inputs, not circular ones. X inherits finding 1.

## E. Not checked

- The pole statement assumes the standard sector-decomposition theorem (poles only from rays of the fan); I did not write its proof with e^{-Phi} in detail.
- Exact 3-loop fans; the actual numerators of the ten families (the argument does not use them); that every letter in the packets has the product form after electron integration (taken from Prop. I(a) and H3).
- Domination (FAM), the majorants of j2 and y2, TOT-M, the value of c, the identity CT_DR = setEBridgeCt, Lean compilation of the edit in finding 2.
- PROOF-SOFT-v3 sections 10-15 and the later parts of H3-v2 and ROUTE were not read in full.

Scripts: rays.py, split_check.py, corner.py, domain.py (wordlist.py is a helper).

</details>

---
Written by Claude Code (laptop session).


