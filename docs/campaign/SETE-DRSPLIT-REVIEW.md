# Review of ASSEMBLY-GAP.md (d62cb0b): Lemma DR-split and (DR1)

Independent refute-first review, 2026-12-24. Points 1 and 2 were checked against the Lean statements and the mixed-face lemma by hand; the rest was not repeated. Discussion: issue #1.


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

# Round 2 (ASSEMBLY-GAP-v2.md 4d334b3, DR1.md 872a984)

2026-12-24. Same rules and marks. Read in addition: SetECtTotalMain, SetECtTotalLink, SetEAssemblyLimit, SetEFamilyLimits, SetEBridgeSum, SetEInterior (he6); SETE-NORMALIZATION.md, SETE-COUNTERTERMS.md; dr1_fan.py and the outputs; PROOF-SOFT-v4 rules 1-5 and section 16.

## Verdicts

| item | verdict |
|---|---|
| 1. hcross (section 1) | HOLDS (by reading; not elaborated in Lean) |
| 2. counterterm share (section 3) | HOLDS WITH GAPS: definition right, one normalisation error (R1), two misleading sentences (R5) |
| 3. product DR, B.1-B.6 (section 4) | HOLDS WITH GAPS: B.1-B.5 right; B.6 needs a repair (R2) |
| 4. DR1.md | HOLDS. The ray table misses one ray per family (R3) and one sentence is false (R4); the conclusion is unaffected |
| 5. obligations (section 5) | HOLDS WITH GAPS: no circularity, list incomplete and D2 misplaced (R6) |

## Findings

**R1. MAJOR (normalisation, section 4 TOT-D). The factor 8(d-1)(d-2) is missing.** [H]
The note states both sum DR[letters] + CT_DR = G_DR and sum rd_f = setEConst (sum DR[letters] + CT_DR) = (4pi)^{3(2-d/2)} G_DR/64.
But setEConst = (4pi)^{3(2-d/2)}/(512(d-1)(d-2)) (SetEInterior.lean), and the letters and setEBridgeCt carry the raw projector. The two lines differ by 8(d-1)(d-2), which is 48 at d = 4.
*Repair:* sum DR[letters] + CT_DR = 8(d-1)(d-2) G_DR, with G_DR in F2-normalised lower functions. The second line is then right, as is M1 with 1/64.

**R2. MEDIUM (B.6 items 1 and 3).** [H]
(a) "nu in C^9" is wrong. The parent has 3 photon and at most 5 electron lines, so at least one of the nine denominators is only a numerator. No Schwinger parameter, and no regulator, belongs to it. Regulate the parent lines (at most 8) and keep the other indices at integers <= 0; IBP relations respect this.
(b) Item 3 argues "never satisfied at positive integers". The labels also have indices 0 and negative on parent lines (contracted lines, numerators, scaleless completions). There the one-line hyperplane nu_e = -n does contain the point.
*Repair:* use the parent-lifted density, where the order of every one-line contraction is >= 1 (this is what the fans show); or keep 1/Gamma(nu_e), whose zero cancels this simple pole. Say that the label value is defined by that limit.
The conclusion of B.6 stands.

**R3. MEDIUM (DR1 section 2, completeness). The overall UV ray (-1,...,-1) is missing in all ten families.** [C; H]
The script takes the fan of U and F modulo (1,...,1), normalised to trop F = trop U. That is the projective integral; the overall scale gives a further factor Gamma(...), whose ray has F < U.
Its h is 3 in their convention, d-coefficient -3/2, delta-coefficient (1,1,1). It is nonzero, so (DR1) is unaffected. The radius 1/3 also stands: this ray gives |d-4| = 2k/3 at the least.
*Repair:* add the ray and one line on why it is the only one: where F < U strictly only the fan of U acts, and its lineality is (1,...,1).

**R4. MINOR (DR1 section 2). "The results are the same at both values of d" is false for the orders.** [C, from their own outputs]
In all ten families some rays (mostly h = 2 with all three photons) have order 2 at d = 4 and 1 at d = 823746551237; for h, i, j this includes the h = 0 ray of photon 0. The rays, the critical set and the bound "order >= 1 at h = 0" are the same.
For poles at d != 4 the generic value is the relevant one, so quote that. Eight outputs contain an entry "order None" (all families except g and j); say what it means (I read it as: no term up to the cut).

**R5. MINOR (section 3, wording).** [H]
- "setEConst carries 512(d-1)(d-2)": it is in the denominator. Compared with `hdr`, dr_f = setEConst (F_f + ct_f) gives N0 = (4pi)^{3 eps} exactly.
- "N0 carries the (4pi) and Gamma normalization": the Gamma part is not in N0. It is g in `SetEMasterValues`: masters are I/(pi^eps Gamma(1+eps))^3 and the LR loop factor is pi^eps, so g = Gamma(1+eps)^3. Then N = N0 g, continuous at 0 with value 1, as hN, hN0 need.
- ct in one family: consistent. hDR involves only dr_f - rd_f, hasm only the sum. The model side has ctCoeff outside the families, and hcross contains it once on each side.

**R6. MEDIUM (section 5).** [H]
(a) X is listed as "from M1, M2, D1, M3", the text below says "M1-M3 and D1-D2". With ct_f defined through CT_DR, hcross does **not** use D2 or B.6. Both belong to **hasm**: CT_DR = setEBridgeCt, and F_f(d,0) = the bridge's family values.
(b) Missing from the list for the theorem as a whole: hasm itself (`SetEBridgeHyps` for the values F_f(d,0), by B.6; `SetEMasterValues`; h1), (FAM), and hdiag. (FAM) also enters D1.
(c) D2 is not "new, open" without evidence. SETE-COUNTERTERMS.md compares the 71 graphs with on-shell counterterms with the I15, I16, I18 terms exactly, at six rational d. Open are: symbolic d, the identification of its lower-loop values with DR values in the sense of section 4, and Lean.
(d) M1: "= G_M/64 + o(1) at each (4, lambda, Lambda)" is not meaningful at a fixed point. ASSEMBLY's corollary is an exact identity, given (I'); state it so.
(e) hcross follows from c_M = c_D because both limits exist and l and M are independent factors. Say it; D1 alone gives no limit, M3 is needed.

**R7. MINOR.** B.1 should also list the on-shell row part (e^{-Vx^2}, by Step 0) and the soft letters (at fixed a > 0, any d). Section 1 cites SetEAssemblyLimit.lean under ThreeLoopE; it is in QED/ChainProof.

## Item 1 in detail [H]

- Types: z : (R x R) x C, filter (nhdsWithin x atTop) x l; ctCoeff is coerced to C as in the present hresM; `sum f, rm f .. + ct` parses as (sum) + ct, as there.
- Step 1: hv needs hl, hasm, h1, hN, hN0, and no hresM or hresD. In `tendsto_sum_of_family_limits` it is a separate input, so it can be extracted. The two constants named a1SixSetE are equal by `a1SixSetE_eq`.
- Step 2: adding hD0 composed with snd removes the DR sum; `map_fst_prod` needs exactly l.NeBot. No uniformity is lost, since the function no longer depends on z.2.
- Step 3: the old theorem accepts any complex c.
- Every hypothesis is used. As before, all objects are variables: with dr, rd chosen freely (e.g. rd := dr - fin) hDR is empty and hcross is the conclusion. The content sits in the definitions of section 3, so the wrapper should be applied to those.

## Item 3 in detail [H]

- B.1 without electron damping: right. Prop. I(b) bounds the undamped massless block for 3 < d < 5, and its block bound does not use electron exponentials. At fixed a the block constant is homogeneous, so it is power-bounded for B.2.
- Exact D letter: after electron integration it is (label in the two soft photons) x (function of the hard photon), because the hard factor is taken at zero soft momentum. T_C acts on the label only. Given K1 this holds in b, e, g, h, j; for g T_C is 0.
- f3h C2: the letter is sigma(a_soft) x K(b1, b2), with K = kappa_1 V_2 + kappa_2 V_1 up to a factor: a finite sum of products. It is a product only for the sum after the UV letters (H3-v2, K1); B.4 must be applied to that sum. The lower orders of the single terms are power faces and are covered by B.2.
- f3b, f3e {D,B}, {D,A}: sharp block constant in one soft photon times reduced label, a product; zero singly by counting. f3h {D,A}: the sharp part is a product; the row part e^{-Vx^2} is a chain density (soft row) and enters the D label.

## Item 4 in detail

- Section 1, items 1-6: checked again, correct. The common basis B is a vertex of both polytopes since h_{U+A} = h_U at v, v+, v-. For cones that also have rays outside C, one more line is needed: a common vertex of Newt(U+A) gives Phi >= c prod t_j^{-k_j} over the outside rays, and all derivatives are bounded by powers of the same t_j, so the exponential is flat there. [H]
- Section 3: the two-variable formula is right. The linearity of the order on a cone holds per numerator monomial, not for the order of the signed sum; say "for each monomial". One can say more: by the lemma cut rays are one-signed, so each single I_Q is already holomorphic at delta = 0. This is what the definition of DR[g] in v2 uses. [H; C]
- Section 4: for a two-loop sharp block the hyperplane contains the sum of the block's delta_i. [H]
- **Independent fans, own code** (`fan2.py`): affine fan of U and U+A, not projective; electrons merged. All ten families, uncut; and with the photon cuts for the six families with at most 7 parameters. [C]

  | words | dim | rays in C, uncut | theirs | mixed | h = 0 | with cuts: rays, mixed |
  |---|---|---|---|---|---|---|
  | 010212 | 8 | 25 | 24 (a) | 0 | 8 | not run |
  | 012012, 012021, 012102 | 8 | 26 each | 25 (c, d, f) | 0 | 8 | not run |
  | 010221, 011202 | 7 | 20 | 19 (b, e) | 0 | 6 | 24, 0 |
  | 012201 | 7 | 19 | 18 (g) | 0 | 6 | 23, 0 |
  | 012120 | 7 | 24 | 23 (i) | 0 | 7 | 27, 0 |
  | 011220 | 6 | 16 | 15 (h) | 0 | 4 | 23, 0 |
  | 012210 | 6 | 16 | 15 (j) | 0 | 5 | 22, 0 |

  The difference is one ray each time, the overall ray of R3. The match of words to families is by dimension and counts. With cuts, the h = 0 rays are still only one-line contractions.
  This replaces "the 3-loop hull did not finish" of round 1.

## Not checked in round 2

- Lean elaboration of hcross; their engine orders (I did not rerun dr1_fan.py, only read its outputs); the numerators.
- Cut fans of a, c, d, f by computation (the lemma covers them).
- K1 for each family and the 768K polynomial itself; taken from H3-v2 and SETE-SOFT-AUDIT.
- PROOF-SOFT-v4 beyond rules 1-5 and section 16; Lemmas P0' and P1 were not refereed.
- Symbolic-d proof of D2; M3, (FAM), (I'), TOT-M, input (N) at complex d.

# Round 3 (CTDR.md f37ad60): the counterterm identity is exact in d

Rerun by the orchestrator, same result. Script: drsplit/ctsym.py on set-e-study-scripts. Version 3 of the gap note (2e2cf01) takes in all repairs of round 2; no open objection.

2026-12-24. Marks as before. Scripts: `ctsym.py`, `trace_check.py`; their files are extracted in `ctdr/`.

## Verdicts

| item | verdict |
|---|---|
| 1. Derivation | HOLDS |
| 2. Exactness in d | **HOLDS, now exact over Q(d)**: no interpolation and no degree bound needed |
| 3. Zero sectors, factorisations, labels | HOLDS |
| 4. Normalisation against hdr, hct | HOLDS |

No finding of severity above minor. The caveat of section 2 of CTDR.md can be replaced by the statement in item 2 below.

## 1. Derivation [H]

- Z2 F(m0), m0 = 1 - d1 a - d2 a^2, F = F1 a + F2 a^2 + F3 a^3 (no tree term). Collecting a^3 gives exactly the stated CT; nothing of third order is dropped, since d3 and z3 multiply F_0 = 0.
- On-shell conditions: inverse propagator p-slash - m0 - Sigma(p; m0) has its zero at p-slash = 1, so delta m = Sigma(1; m0): d1 = Sigma1, d2 = Sigma2 - d1 dM Sigma1. Z2^{-1} = 1 - Sigma'(m0): z1 = Sigma1', z2 = Sigma2' - d1 dM Sigma1' + Sigma1'^2. Both correct.
- Second derivative: S -> S S applied twice gives 2 S^3 per line, so F1'' with the factor 1/2 is right.
- Kinematics: the internal mass is M; the projector and the external legs stay at the pole mass 1. p^2 = 1 + q^2/4, so p^2 = 1 to first order in q. Right.
- Signs: T = Gamma(eps)/(1-eps) in this measure, so d1 = Gamma(eps)(3-2eps)/(1-2eps) > 0, z1 = -d1, F1 -> 2, and F1' -> +4 (my reduction: X1' = 4(d-6)(d-4)(d-2)^2(d-1) T). These agree with the known values and with ASSEMBLY.
- **Comparison with SETE-COUNTERTERMS.md.** With d10 = d20 = d, d11 = d21, mu0 = -d1 and mu1 = h2 + mu0 d (h2 = -d2), its table sums to d V20 + mu0 V21 + d11 V10 + mu1 V11 + mu0^2 V12. This is their CT term by term (V12 = F1''/2). The products d mu0 V11 cancel in the one-loop classes (3 - 3) and reappear through mu1.
- Z1 = Z2 is used as an input, as they say.
- The seven two-loop vertex graphs minus vacuum polarisation: the six listed placements are all the 1PI ones.

**Integrands [C].** `proj_all.out` compared with explicit gamma matrices, random complex momenta, numerical q-, p- and mass-derivatives, own code:
all eleven objects at d = 4; all but X2p at d = 6; all but X2, X2p at d = 8. Relative differences 1e-16 to 1e-9 (1e-7 and 1.7e-5 for X1pp, a numerical second derivative).

## 2. Exact reduction over Q(d) [C, exact]

`ctsym.py` is an own IBP generator and an own elimination. It takes from CTDR only the integrands `proj_all.out`, which are already polynomials in d.
1. Elimination modulo the prime 2^61 - 1 at a random d on 46,326 IBP equations (7,721 seeds), recording which equations the 279 targets use: 959.
2. The same elimination on these 959 equations over the field Q(d), exact rational functions with integer polynomials. Step 1 only selects equations; the result of step 2 does not depend on the prime or on the random d.
3. CT_X assembled over Q(d). The Lean lists `setEBridgeCtNum/Den15, 16, 18` are read from origin/he6 directly.

Result: (own coefficient) - (Lean Num/Den) = 0 **in Q(d)** for I15, I16, I18, and no other master occurs. Control: with the Lean value times 1.0001 the test fails. Run time 7 s.

**What is now exact.** Given (i) the integrands of `proj_all.out`, (ii) IBP relations, vanishing of scaleless integrals and shifts of loop momenta in DR, (iii) Z1 = Z2:

    CT_X(d) = setEBridgeCt J d   as an identity of rational coefficients of J(I15), J(I16), J(I18), for all d.

It does not use linear independence of the masters. Poles: the denominators met in the elimination have the factors d, d+2, d-2, d-3, d-4, d-5, d-6, d-7, 2d-7. So the reduction is valid for every d near 4 except d = 4, which is what `hct` (eventually along l) needs.

## 3. Sectors, factorisations, labels

- *Zero sectors* [C; H]. Own computation gives 17 nonzero sectors: {A1,A2,A5} and the 16 sets containing at least two of A3, A4, A5. Every other set leaves a loop with massless lines only, or no propagator for a loop, or a massless subloop with scaleless momentum. Right by inspection. The polytope test (dimension of Newt(U+F) smaller than the number of lines) is a sufficient condition for a scaling symmetry, so it never discards a nonzero integral.
- *f3c labels in Lean* (`f3c`, quad and const read): D1 = k1^2, D2 = k2^2, D3 = k3^2, D4 = (k1-p)^2-1, D5 = (k1+k2-p)^2-1, D6 = (k1+k2+k3-p)^2-1, D7 = (k2+k3-p)^2-1, D8 = (k3-p)^2-1, D9 = (k1+k2)^2. [H]
  - I15 = {D5,D6,D7,D8}: with a, b, c the momenta of D5, D8, D7, D6 has a + b + p and c is free. So T * S_mmm at p^2 = 1. Right.
  - I16 = {D2,D3,D6,D7}: k1 occurs only in D6, shift it: T; the rest is k2^2, k3^2, (k2+k3-p)^2-1 = S_m00. Right.
  - I18 = {D4,D7,D8}: k1, k2, k3 separate after shifts: T^3. Right.
  - The Jacobians are 1 and all measures are per loop, so no factor arises.
- *{A3,A5}, {A4,A5} = T^2*: right, unit shifts; needed, since the solver finds them as separate masters. [H]
- *Dotted S_mmm at p^2 = 1* reduces [C, exact]: only S_mmm, S_m00 and the three T^2 remain as masters. This is expected, because p^2 = m^2 is a pseudothreshold of the equal-mass sunrise, where its second master becomes dependent.

## 4. Normalisation [H]

- hdr: sum dr_f = N0 (sum V_f + ct)/(512(3-2eps)(2-2eps)) and (d-1)(d-2) = (3-2eps)(2-2eps). With a_e = (4 pi)^{3(2-d/2)} X_3/(512(d-1)(d-2)) this gives N0 = (4 pi)^{3 eps} and ct = CT_X = 8(d-1)(d-2) CT. All three counterterm factors carry the same (4 pi)^{3(2-d/2)}, so no relative factor appears.
- Absolute check of the projector: my X1 = 4(d-5)(d-4)(d-2)^2(d-1)/(d-3) T. Divided by 32(d-1)(d-2) this is (4-d)(5-d)(d-2)/(8(d-3)) T, the reduced f1aV0p of SETE-NORMALIZATION.md. So CT_X and the family values use the same raw projector.
- Gamma(1+eps)^3 is in g of `SetEMasterValues`, not in ct or N0. CTDR.md does not claim otherwise.
- Reminder: in ASSEMBLY-GAP-v2 the ct_f must be CT_X (raw), not CT (R1 of round 2).

## Minor remarks

- Section 2, "identically as rational functions" is now justified; cite the exact reduction instead of the 48 points.
- Say that hct is needed only for d near 4, d != 4.

## Not checked in round 3

- The integrands for general d were not re-derived symbolically; they were tested at d = 4, 6, 8 as listed.
- Facts F1, F2, F5 of CTDR.md in DR (IBP, shifts, differentiation under the integral) are standard assumptions here, not proved. No Lean theorem states them for these families.
- Z1 = Z2 in DR; that the 71 Lean graphs, continued to d, equal this expression (only the class table was compared).
- The 48-point run and `recon.py` were not rerun (python-flint is not installed); they are no longer needed.
- Nothing about the master values or the ten family values V_f.
