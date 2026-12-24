# REPORT-EXACT: exact (V) at three loops

Folder: ``. The repo and the published scripts are untouched. Everything
here is a new file or a copy. Rays: the complete fans (F) of REPORT-RAYS (`m3/rays/rays/{x}.txt`). Conventions are those of the scan
(REVIEW-M3 item 1; sharp damping; U^{-(d-4)/2} kept apart and normalised, so κ = ord ∏U; classes = equal lead ∏U and equal E0 as
functions; flat terms, i.e. terms whose exponent has negative order, are skipped).

Kinds of statement used below:
* **exact**: a polynomial identity in Q[α, d] (d symbolic), checked by exact rational arithmetic (python-flint `fmpq_mpoly`). This is a
  deterministic proof of the stated finite computation.
* **evidence**: an evaluation mod p (the earlier scans). It is not a proof.

## f3h: exact, complete (all 84 rays of (F))

**Statement.** On each of the 84 rays of the f3h fan and for each class, every class coefficient of order < m vanishes identically
in Q(α)[d], with m ≥ 1. The minimum margin is 1. The margins m_j are those of symbolic d. Proof kind: **exact** (symbolic in all six α
and in d; no sampling).

**Method** (`hx/`):
* `hxobj.py` builds every object of the outer-loop representation hs.py (the f3h scan representation) exactly in Q(d): modes K/F/S
  per block, prefactors, the insertion parts. It asserts exactly the block identity M + cG = 2I and AB = BA (INS=true). Output:
  `hx/hobj_true.pkl` (also `_half`, `_zero` for the controls).
* `hray.py`: on a ray α_l → t^{w_l} α_l. It forms Laurent series in t with coefficients in Q[α0..α5, d, iV1, iV2, iN0, iN1, iN2, iN12],
  where i_X = 1/(lead of X). X runs over the polynomials that get inverted (V1 = a1+a4, V2 = a2+a5, and the four N's of the outer
  loop). A coefficient is tested for zero after clearing: it is multiplied by ∏ L^E with i → 1/L, which is exact. Two classes are
  compared as functions the same way: lead ∏U as a product of lead polynomials, and E0.
* **Validity of the truncation.** For every piece the lowest t-order is bounded below combinatorially, from the exact orders of
  polynomials with positive coefficients. Lead terms of such sums cannot cancel, so these orders are exact. With `low` = the minimum
  of these bounds over the pieces on the ray, the series length is K = TOPA − low + 1, TOPA = 2. Every class coefficient of absolute
  order ≤ 2 is then computed exactly. Monomials whose combinatorial order exceeds 2 are dropped, which is safe because they cannot
  reach order ≤ 2.
* **Rays with no cancellation needed.** On 64 of the 84 rays every non-flat piece has order ≥ 1 by the combinatorial bound alone. On
  31 of these all pieces are flat. The remaining 20 rays are critical: some piece has order ≤ 0 there, and the cancellation is proved
  by the identities.
* Run: `hx/runh.sh` (4 chunks, about 75 s each); logs `hx/log/h_all_true_*.txt`; comparison `hx/cmp_h.py`.

**Results.**
* All 84 rays: no class has margin ≤ 0; min margin 1. Histogram of the minimum margin per ray with a class: 1: 23, 2: 16, >2: 2. The
  other 43 rays have no non-flat term of order ≤ 2.
* Margins up to order 2 agree on all 84 rays with the earlier mod-p scan at random d (`rays/log/m_h_987654321_0.json`).
* **Radius (C), symbolic d:** condition m_j > κ_j (d−4)/2 for all non-flat (class, ray) pairs:
  **−1/3 < d−4 < 2/3**, symmetric radius **1/3**. Lower end: ray (−2,−2,−2,−1,−1,−1), m = 1, κ = −6. Upper end: ray (1,1,1,1,1,1),
  m = 1, κ = 3. (κ here is the order of the normalised power; the largest |κ| among the pairs is 8, at (−2,−2,−4,−1,−1,−2) with m = 2.)
* **Controls** (`hx/ctrlh.py`, `hx/log/ctrl_h.txt`, critical rays first, stop at the first failing ray):

  | control | result |
  |---|---|
  | letter left out: noA, noB, noC, noD, noE, noCD | each FAILS (margin ≤ 0 on some ray, e.g. noC: −1 at (−2,0,0,−1,0,0); noB: 0 at (0,0,1,0,0,1)) |
  | changed coefficient of a term: altA (UV insertion), altC (soft C2), altD, altE | each FAILS (margins −1 or 0 at (−2,0,0,−1,0,0)) |
  | only the UV term, bare graph | FAIL |
  | **wrong insertion coefficient INS=half, INS=zero** | **PASS on all 84 rays** |

  **What the test cannot see.** (V) for f3h does not depend on the coefficient of the insertion graph G in 2I + (c'−c)G: both wrong
  values pass on every ray. This is REVIEW-M3 item 8; the identification of the insertion coefficient needs a separate argument.
  The test also cannot see:
  * a common factor of a class: the U^{-(d-4)/2} lead factor, which is normalised away, and the common monomial c^ν;
  * any change of the integrand that has order ≥ m on every ray;
  * the finite part, i.e. the value.

**Data for a Lean certificate:** `hx/lean_h.json.gz` (88 MB, written by `hx/dumph.py`). It has one entry for each (critical ray,
class, order n < m) whose coefficient is not already the zero polynomial before clearing: 24 entries. Each entry gives:
* the ray, the class index, κ, n, m;
* the lead polynomials L_k (V1, V2, N0, N1, N2, N12 as strings in a0..a5) and the common clearing exponents E;
* the modes (pairs of block modes) and, per mode, the polynomial Y_mode ∈ Q[a0..a5, d] (string). Y_mode is the coefficient of t^n of
  that mode, multiplied by ∏ L_k^{E_k} after i_k → 1/L_k.

The identity is Σ_modes Y_mode = 0 (asserted exactly when the file was written). Sizes: 8.1·10^6 terms in all. The largest single
entry is ray (0,0,1,0,0,1) (and its mirror (0,1,0,0,1,0)), class 0, order 0: 3 modes, 3.9·10^6 terms, largest Y 1.33·10^6 terms,
total degree 58. Most other entries have 10^2–10^5 terms. Four entries with one mode have Y = 0 (that coefficient vanishes after
clearing).

## D: 85 rays / 872 cones (he6) against 84 / 1068 (ours) for f3h

he6's polynomial list for f3h is not published (I searched the he6 branches; the only statement is in the issue thread: floating-point
hull, "the lists of polynomials may differ"; they will compare when branch `fans` is pushed). What I checked (`fanvar.py`,
`fanvar2.py`, `hullcheck.py`):
* Our list (17 polynomials: num, den and num+den of every piece, and U), exact refinement: 84 rays, 1068 maximal cones.
* With an independent floating-point hull (scipy Qhull on the Minkowski sum of our polynomials), the normal fan has 84 distinct facet
  normals (rays) and **1086** Minkowski-sum vertices. Hull programs that count vertices of the Minkowski sum do not count the
  maximal cones of the refinement: the two counts differ by 18 here. On two two-loop test fans the facet-normal count agreed with the
  exact refinement (30 and 58 rays).
* Removing 1, 2 or 3 of our 17 polynomials never gives 85 rays. 872 cones occur only after removing {0,3,15} or {0,9,15}, and then
  with 70 rays.
* Adding polynomials gives far more rays: + the class totals → 204; + the soft-lift numerators N, lN → 348; + the old scan list → 222.
  The old scan list alone (U, F of all blocks, class totals, pairwise class combinations) → 2 rays (degenerate). Without num+den of
  the sharp pieces → 61 rays / 610 cones.

Conclusion: no plausible variant of our list reproduces 85/872. The likely causes are (i) a different polynomial list (he6 says so
itself) and (ii) a different count of "maximal cones" (vertices of a floating-point Minkowski sum against cones of an exact common
refinement). The second is not enough by itself: our own list gives 1086, not 872. This is settled only when he6's list is
published. Low priority, left here.

## f3g: exact (V) on all 196 rays, in he6's data format (`at/`)

**This replaces the f3g conclusion further down.** The label form is not feasible. The collected form is: whole build and check take seconds.

**Result (exact, d symbolic).** f3g as 10 terms in 44 atoms N/P. On each of the 196 rays of (F):
* every numerator monomial of every non-flat term has order >= 0 (at d = 4, parameters included);
* order 0 occurs on 14 rays, in 24 classes, and in each class the order-0 monomials sum to 0 in Q[d] after equal leading atoms are identified.
So m >= 1 on every ray. There is no order -1 term and no first correction of an atom is needed: order 0 is enough for the Lean theorem.

**Construction.**
1. The 1009 labels are expanded to one polynomial in k_i.k_j, k_i.p, d (3188 monomials). The Gaussian mean is taken by Stein recursion (`mom.py`, `gauss.py`).
2. Power counting is manifest: degree 10 in the loops of P and of Q (critical), one factor 1/U_A for A, soft degree 3 for D.
3. Loop basis (k0, k1, q5). With photon momenta as basis one ray, (1,1,0,1,0,0,1), has 116 monomials of order -1; with this basis 13. Those 13 are rewritten with the two atoms r00+r01 and r01+r11. This is the only extra relation needed. All 80 rays where the label form needed cancellation between labels are settled this way, monomial by monomial.
4. T_S for S = P, Q, A, PA, QA is the order-0 part of the full term's own presentation along u_S, with leading atoms, so partners match one to one. Signs of r01, m1, m2, e01, f1 are normalised, and y = a2/U_A is used in place of x.
5. The insertion contributes only to forest A: its part vanishes in PA, QA (degree 7 instead of 8) and AD (soft degree 4 instead of 3).

**Lift identity (B) for f3g: exact.** T_D N = c(y,1/U_A,d) (k0.p)(k1.p)((k0+k1).p), i.e. c times the leading part of D3 D4 D6 (factor -1/8); the same for AD. The lifted term is c E[D3 D4 D6], with no denominator lN.

**Monomials:** 1: 6626, P: 4, Q: 8, A: 1311, A:os 2094, A:fw 698, PA: 2, QA: 2, D: 444, AD: 148; total 11337. Of the 6626 only 1482 are ever of order 0. 26 polynomials P. Non-flat (term, ray) pairs 637; monomial orders to evaluate 705470. Largest class: ray (0,0,1,0,0,1,0), 4314 order-0 monomials.

**Radius:** max |kappa| = 10 and m = 1 give r < 1/5, proved. The value 1/3 (scan margins) stays evidence: it needs cancellation at order 1.

**Same function as the scan: evidence mod p, not a proof.** The exported JSON equals the scan's complete `pieces()` (prefactors, exponents, signs) for all 8 forests at 3 random points for each of 3 values of d (`cmp_pieces.py`); the os and fw parts are compared per exponent. The statement (V) for the exported data does not depend on this.

**Checks.** `check.py` is a separate transcription of wfOK, rayF, repOK, classOK, rayV of SetEThmRChk.lean, run on the JSON: all pass. Not run in Lean.

**Controls (`ctrl_g.py`).** Leaving out any one of the 10 terms fails; doubling D, AD or A:os fails; each failure was confirmed as a nonzero function at a random point. **Not seen:** os+fw doubled together or left out together (the insertion coefficient, as in the scans), and most single coefficients of the full term: +1 was seen for 6 of 40 random monomials, because only monomials of order 0 on some ray are tested.

**Export:** `at/f3g.json` (1.0 MB). Fields as in SetEThmRDefs: P, atoms [N, index of P], nu, terms {name,u,ex,num}, rays {v,oP,ms,oN,rep,cls}. Coefficients are integers, global factor `scale` = 4; the sign of the forest is inside num. cls is the finest partition of the non-flat terms (equal leading U and exponent). No cones, trees or groups.

Rebuild: `cd at; PYTHONPATH=../site python3 terms_g.py && python3 export_g.py && python3 check.py f3g.json && python3 cmp_pieces.py f3g.json`.

**Next families.** Collected momentum monomials: f3i 4399, f3j 1291 (f3g 3188). Atom forms for them are not built yet.

## f3i, f3b, f3j in atom form; f3h blocked; origin fields (`at/`)

All exports below pass the same unchanged `check.py`: every monomial has order >= 0 and (V) holds exactly at order 0.

| family | rays | rays / classes with order 0 | terms | atoms | P | monomials | scale | max abs(kappa) | proved radius abs(d-4) < | Lean definition |
|---|---|---|---|---|---|---|---|---|---|---|
| f3g (`f3g_v2.json`) | 196 | 14 / 24 | 10 | 44 | 26 | 11337 | 4 | 10 | 1/5 | 4 fgSharp |
| f3i (`f3i.json`) | 240 | 10 / 22 | 12 | 40 | 26 | 13845 | 2 | 10 | 1/3 | 2 iSharp |
| f3b (`f3b.json`) | 199 | 17 / 40 | 20 | 36 | 29 | 11395 | 4 | 10 | 1/5 | 4 bSharp |
| f3j (`f3j.json`) | 95 | 16 / 39 | 18 | 40 | 20 | 4905 | 1 | 14 | 1/7 | not compared |

Radius: the bound is min over classes of 2m/abs(kappa). m = 1 for a class that cancels, else the smallest order of its monomials. It is exact for the data.

**Construction.** The same steps as f3g, with a general builder (`gen.py`, `build_i.py`, `build_b.py`, `build_j.py`).
* Every forest term is derived from the full term: the order-0 part along u_S, with leading atoms.
* A soft letter is the order-0 part along u_S, divided exactly by the leading part of its lift E[prod D] over the soft block, times the lift.
* The insertion: 2 I (fw + rho) and -2 I fw; the letters act on it.
* Loop bases: f3i photon momenta, f3b (k0, k1, q6), f3j (k0, k1, q5).
* f3j: one ray, (1,1,0,1,0,0), with 9 monomials of order -1, rewritten with r00+r01, r01+r11, as in f3g.
* f3b: the remainder lift of D after E is not needed in this form. E acts on the D term as it stands.
* f3j fix: through P the letters act on 2 I fw, and (fw+rho)/fw multiplies afterwards. Without this, PA:os was wrong and check.py failed on one ray.

**Checks.**
* Scan pieces: equal in all families, mod p, 3 points × 3 values of d (`cmp_pieces.py`).
* Lean: every term, os/fw parts separately, equals scale times its Lean piece, mod p at d = 4 and 3 random d (one α point each). Scripts: `leandef.py` (fgTerm, iTerm), `leandef_b.py` (bTerm). They transcribe the Lean definitions with the Lean label tables, read from origin/he6 by git show; gOpPow is replaced by Gaussian moments. The Lean tables have the same number of labels as the scan: 1009, 1137, 909. Evidence, not a proof.
* Constant: 1/prod Gamma(nu_i) = 1/2 is omitted in the export and in the Lean terms alike.

**Controls (`ctrl.py`).** In f3i and f3b, leaving out or doubling any single term fails, as does leaving out groups of soft terms. Not seen in f3b and f3j: the insertion doubled or left out as a whole, as in the scans. The single-coefficient blindness measured for f3g applies here too.

**Origin fields** (in all four exports):
* atom_origin: [c, claim] with claim = c × atom. Claims: r_ab or m_a of a listed graph (`graphs`: lines, loops, line set), a frac N/D, a sum, or the leading part along u of another atom.
* term_origin and term_lean (the Lean object, part and factor); P_origin; lean_relation; conventions.
* `orig_chk.py` recomputes every claim from the JSON alone. Claims checked: f3g 88, f3i 128, f3b 164, f3j 172; wrong 0.
* f3g_v2.json has the same numbers as f3g.json; f3g.json is unchanged.

**f3h: blocked for the order-0 theorem (exact finding).** On the ray u_C = (-2,0,0,-1,0,0) the unsubtracted term of fhSharp (fhBare, from the Lean labels) has a nonzero order -1 part as a function. So no presentation of that term alone has all monomial orders >= 0. A basis search over all loop bases leaves at least this ray in every basis. Correction: the order -1 part cancels inside {1, A, B, AB} alone, inside the four C terms alone, and inside {D, CD} and {E, CE}; only order 0 needs the C terms together with {1, A, B, AB}. (An earlier version said that order -1 cancels only against the C terms.) The terms 1 and C have different U and exponent (b = α3 + δ versus α3), so they cannot be one term of the format. f3h needs either the order -1 extension (first corrections of the atoms, on this one ray) or a rewrite of 1 - T_C as one term. Not attempted.

**Postponed (coordinator).** Reducing the monomial orders. Measured: grouping monomials by the rays where they have order 0, with dominance checks for the remaining rays, gives:
* f3g: 705470 → 7049 equalities + 8982 inequalities;
* f3i: 1185781 → 2976 + 14477;
* f3b: 958579 → 8260 + 14536.
Groups are in `f3*_groups.json`. Not in the Lean format.

## (F), groups and cover, cone by cone (`cones/`)

Exact integer checks with the polynomials and atoms of the exported files, on the published rays and cones (hypotheses 3, 4, 6 of REVIEW-M3).

| family | rays | cones | simplicial | facets | (a)-(d) violations | simplices | facets of simplices | cover problems | distinct group lists | file |
|---|---|---|---|---|---|---|---|---|---|---|
| f3g | 196 | 5370 | 2194 | 21218 | 0 | 20602 | 72107 | 0 | 35 | cones_g.json, 0.82 MB |
| f3i | 240 | 7426 | 3208 | 29392 | 0 | 26538 | 92883 | 0 | 100 | cones_i.json, 1.11 MB |
| f3b | 199 | 6811 | 2928 | 26496 | 0 | 21836 | 76426 | 0 | 94 | cones_b.json, 0.92 MB |
| f3j | 95 | 1212 | 639 | 4020 | 0 | 2787 | 8361 | 0 | 44 | cones_j.json, 0.11 MB |

* (a) one common minimal monomial of each P; (b) one sign for each exponent piece; (c) groups = connected components of "same class on a ray of the cone", each with one flat status and one ord U on every ray; (d) all monomial orders >= 0. Orders and masks are recomputed and equal the exported tables.
* (e) Cover: each facet, given by its rays, lies in exactly two cones with opposite normals, and generic points lie in exactly one. The number of cones over a generic point does not change across a facet, and the complement of the codimension-2 faces is connected, so it is 1 everywhere; the cones are closed, so they cover R^n.
* Subdivision without new rays: pulling triangulation, apex = smallest ray number, in every face. The global order makes it agree on common faces. The simplices pass the same cover test on their own, so the cover does not rest on the facets computed for the non-simplicial cones. All determinants are nonzero, at most 64 (f3g, f3b), 128 (f3i), 32 (f3j) in absolute value.
* `coneok.py`: literal transcription of masks, grpOK, coneOK of SetEThmRChk on the exported files, no shared code: 0 failures. Not run in Lean. No trees.
* Controls (`ctrl.py`, 40 random choices per family): cone removed or doubled, ray changed by 1, one ray of a cone exchanged: the cover test fails every time. Every changed polynomial (replaced, monomial added or dropped) changes the ray tables. (a)-(d) alone miss some, for example f3i with a monomial added: 20 of 26 seen; there the fan is still fine for the changed polynomial.
* The data need fewer cells than the fan has: 3310 (f3g), 6540 (f3i), 5895 (f3b), 1062 (f3j) different combinations of minimal monomials and signs. Not checked whether these cells are convex or easier for a tree.

## Two-loop pieces: j2 of f2a, y2 of f2a, glued a2 (folder `two/`)

All [C] exact, d a variable, unless marked [N]. Nothing was run in Lean. No Lean definition of these densities was found on origin/he6 (c443abe7); the reference is `m3/densities.txt` (f3b0b1e3) and, for a2, SETE-A2-GLUING section 2 with `a2_tables.txt`.

| file | scale | variables | P / atoms / terms / monomials | rays / cones / simplices | order < 0 | radius | largest δ for \|d−4\| ≤ 1/4 (`margOK 1 4 ..`) |
|---|---|---|---|---|---|---|---|
| `j2a.json` | 2 | 5 | 16 / 13 / 13 / 358 | 58 / 406 / 624 | none | 1/3 | 1/44 |
| `y2a.json` | 1 | 5 | 14 / 9 / 6 / 30 | 42 / 272 / 392 | none | 1/2 | 1/14 |
| `a2.json` | 4 | 5 | 20 / 17 / 10 / 348 | 72 / 420 / 810 | none | 1/3 | 1/52 |
| `a2a.json` (g^a alone) | 4 | 5 | 13 / 9 / 3 / 220 | 37 / 212 / 330 | none | 1/2 | 1/14 |
| `a2b.json` (g^b − J×F alone, no φ) | 4 | 4 | 10 / 7 / 7 / 128 | 22 / 57 / 79 | none | 1/3 | 1/36 |

- `check.py` (unchanged): all checks pass. (F), groups, literal `coneOK`: 0 failures. Cover: 0 problems. Cones in `cones_*.json`, format as for f3i.
- **Constants.** data = scale × density. No factor depending on d. In a2 the factor 1/N(d), N = 8(d−1)(d−2), divides every table exactly and is inside the coefficients. The factor 1/2 of f2b (1/Γ(3)) is inside too.
- The scale of `y2a` and `j2a` contains no 1/4 and no 1/8: j2 = (∫f2a + ∫f2b)/8, y2 = (∫f2a + ∫f2b)/4.
- **Glued a2 fits the format as it is.** φ = 1/(1+a5)² is the atom 1/(1+a5), squared; 1 + a5 has positive coefficients. The different powers of the prefactors are the atoms a3/a5 and 1/a5. δ = a1 a4/(a1+a4) goes into U = (a0+a3)(a1+a4) + a1 a4.
- Section 5 repairs R1–R3 of AUDIT-A2 concern the DR side only. They do not change A_d, so nothing here depends on them.
- Sign of r01: densities.txt has r01 = −a4/U. The atom must be a4/U (sign in the coefficients). With −a4/U the class test compares −1/s with 1/s and (V) fails on 2 rays.

**Bare terms against Lean.** f2aV0tTarget, f2aS0Target, f2aV0pTarget, f2bV0pTarget: every label coefficient agrees with the own trace table for all d (S: own table = 2 × Lean). The missing labels are scaleless; for f2a, f2b (V0p) they equal ctF2aV0Rem, ctF2bV0Rem at d = 4. Mean by N(−∂/∂α) on U^{−d/2}e^{−F/U}: term 1 of j2 = + mean; term 1 of y2 = −2 × mean of the completed f2aS0Target; Xa = 1 ×, Xb = 1/2 × mean / N(d). The scaleless labels at d ≠ 4 rest on the own trace alone.

**Not checked:** the letters themselves (that A, B, C, D, E, Ins and the product J×F are the right subtractions). (V) does not see a common factor of a class: JF and JS doubled together would pass on the UV ray.

**Controls.** Altered term by 0, 2, −1: found for every term. A single altered monomial is found by (V) if and only if it has order 0 on some ray (a changed atom power sometimes also otherwise); the identity programs found every alteration, including a factor (d−3), which cannot be seen at d = 4 alone.

**Numbers [N].** `a2.json`/4 against the author's `dens.py` at 6 values of d (one complex), 24 points, term by term: relative difference below 1e−57.

Programs in `two/src/`: exp2.py, a2.py (builders), ident.py, ident_a2.py, bare.py (identities), cone.py, coneok.py, ctrl_cone.py, info.py, vctrl.py, num_a2.py, ref.cpp. Start with `PYTHONPATH=../site` from `two/`.

---
(older section, label form only)

## f3g: what is exact, what is evidence, measured cost

**Exact (proved):** 110 of the 196 rays of (F), by the single-term order bound alone (`gx/gbound.py`, `gx/log/gb_g_*.txt`). No
cancellation is used on these rays:
* 91 rays: every part of every forest is flat. The exponent order is exact: min w over the photons for sharp blocks,
  ord F_b − ord U_b otherwise, computed from the exact polynomial supports.
* 19 rays: every non-flat piece has a proved lower bound ≥ 1 on its t-order, so every class has m ≥ 1.

The bound is computed by the exact lazy engine (`gx/lex.py`, `gx/en.py`, `gx/gpieces.py`) from proved lower bounds of the supports:
* E[N] in the derivative form R_{a+e_i} = Y_i R_a − ∂_i R_a, Y = ∂[(d/2) log U + F/U], lex in (s,t) for the forest direction;
* the ISP nodes exactly as P/U^m;
* the soft-lift, insertion-prefactor and tadpole orders exact.

Check against the scan at random d: on every ray the engine calls all-flat, the scan has no class; on every ray with bound ≥ 1, the
scan margin is ≥ 1.

**Evidence only:** the other 86 rays. On 6 of them the class cancellation is needed: the critical rays u_D, u_P, u_P−u_A, u_A, u_Q,
u_Q−u_A, all at order 0 with m = 1. On the other 80 the single-term order itself rests on a cancellation among the 1009 labels of
E[N], which the label-basis bound cannot see. Example: ray (0,0,0,0,0,0,−1), forest P: proved bound −1, scan order ≥ 1. On all 86
rays the margins come from the mod-p scans (REPORT-SHARP, REPORT-RAYS).

**Radius for f3g (superseded: r < 1/5 is now exact, see above):** evidence only (from the scan margins at random d; REVIEW: |d−4| < 1/3 in all ten families). It is not exact,
because the margins of the 86 rays are not exact.

**Why the direct symbolic route fails (measured, `gx/cost.py`, `gx/log/cost_*.txt`).** E[N] is a sum over the label table. On the
ray u_P = (0,1,1,0,1,1,1) the lowest t-coefficient of one derivative node, along the deepest chain (|a| = 7), has this many terms in
Q[c0..c8, d, 1/L] (L = lead of U):

| depth | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|
| f3g (1009 labels, 1179 nodes) | 28 | 548 | 4 359 | 24 296 | 83 136 | 230 643 | 551 475 |
| f3b (909 labels, 1062 nodes) | 50 | 548 | 4 359 | 24 296 | 83 136 | 230 643 | 551 475 |
| f3i (1137 labels, 1369 nodes) | 43 | 667 | 5 611 | 25 663 | 88 622 | 277 880 | 727 230 |
| f3j (348 labels, 427 nodes) | 22 | 276 | 1 962 | 7 059 | 21 229 | 52 269 | – |

The next order is about 2.5 times larger: 1.35·10^6 terms for f3g at depth 7. The first coefficient of E[N] for a single f3g piece
on u_P did not finish in 170 s, in one process at a few GB. A piece needs all ~1200 nodes, two or three orders each. f3g has 8 forests
plus the insertion parts, and 86 rays need it. That puts the direct route at days of CPU time and well beyond the 16 GB. f3a, c, d, f
(8 lines) are larger still.

**What would make it feasible (for planning).**
1. **An hs-type representation, as for f3h.** f3h became small because hs.py integrates the one-loop insertion blocks analytically
   and leaves an outer loop whose polynomials all have positive coefficients. Single-term orders are then combinatorial and exact,
   and the critical identities have at most 10^6 terms. The same construction for f3g (block A on the two-loop outer graph), f3i
   (A, B), f3b/f3e and f3j would leave a two-loop outer integrand of 5 lines. It must reproduce the scan's definitions; checking that
   mod p against the scan is cheap.
2. **Alternatively, a momentum-space power-counting lemma** that makes the single-term orders combinatorial. These are the 80 f3g
   rays where the label-basis bound fails: degree of N in the loop momenta of the subgraph, with the on-shell structure of the
   eikonal lines. The class identities on the 6 critical rays would then remain as genuine computations.
3. **Fallback (evidence, not proof):** Schwartz–Zippel with an independent engine. That engine would be the D-space Stein recursion
   of eng4, run on the exact lazy lex series of `gx/lex.py` instead of the MM-digit truncation; with random 61-bit primes and
   os.urandom points; with a degree and height bound obtained by running the same lazy graph on a degree-tracking semiring. The
   failure probability would be about (degree)/p per test, far below 10^-10 in all, and it would be stated as such.

## Other families: exact single-term bounds (cheap part), all else evidence

`gx/gbound.py` on the rays of (F):
* f3i: 240 rays; 109 all flat and 20 with every piece of proved order ≥ 1 are exact (129); 111 rays need cancellation (6 critical,
  the rest label cancellation).
* f3j: 95 rays; 39 all flat and 14 with every piece of proved order ≥ 1 are exact (53); 42 need cancellation.
* f3a: stopped after 31 of 220 rays (about 20 s per ray). None of these is settled: f3a has no IR element, so nothing is flat, and
  the label-basis bound is ≤ 0 on all 31.
* f3b, f3e: not run. The export of the remainder lift (D after E) is not done in `gx/fam.py`.
* f3c, f3d, f3f: not run.

## B: lift identity: not done exactly in the label form (for f3g now exact, see the f3g section in atom form above)

The raw numerator of a soft lift is the forest lead term in the soft direction u_D, as a polynomial in all α. It is the same
three-loop object as above, so B has the same cost problem. It is easy only when lN is a monomial (one-soft blocks: f3j (0,3), (1,4);
f3i (0,3); f3e (0,3); f3b (1,5)). Even then it needs the exact support of that numerator, i.e. the same computation. Status:
evidence mod p from REPORT-RAYS (lifts.py, cancel.py: the cancellation held at random points mod p, at d = 4 and d = 987654321, for
all nonzero raw terms, graph and insertion parts). f3h: its soft parts are inside hs.py. The C2/CD/CE controls in the f3h table show
that a wrong soft coefficient is seen, but a divisibility statement in the REVIEW item-2 form was not extracted for f3h either.

## C: radii

* f3h exact: −1/3 < d−4 < 2/3.
* All others: evidence only, from the mod-p margins (REVIEW: |d−4| < 1/3 in all ten families). They become exact once the margins of
  the remaining rays are exact.
