# E6 Phase 0: region and margin study for route K, set (e)

Date: 2026-12-23. Packet sete-e6p0 (D-67.3). Offline exact computation; no Lean was compiled and
nothing here is a formal proof. The status of each claim is marked **[C]** computed, **[A]** argued
on paper, **[O]** open.

## 1. Verdict

- **Route K passes the margin gate for all ten families. [C]** After the subtractions listed in
  section 4, every tested ray of every family has margin at least 1 at d = 4. "Margin at least 1"
  means that the density is O(s) along the ray instead of the critical O(1).
- **It does not pass in the plain form of D-67.1.** Two additions are needed.
  1. The one-loop UV subtractions must be taken as a *nested forest* wherever UV-divergent subgraphs
     are nested or disjoint: every family except f3c. This is the first fallback of D-67.3. Route-α
     angular subtraction and two dominations per family are not needed.
  2. In **f3h** the UV subtraction of the two self-energy insertions leaves a *power* soft divergence
     (margin −1). It needs an on-shell mass subtraction, and a soft subtraction to two orders.
- **The merge is essential.** Label by label every family has overall UV margin −1 (power
  divergent). The sum over the five insertions raises it to +1, and every power divergence of a
  proper subgraph becomes logarithmic (margin 0).
- **Not settled here [O]:** that the divergent residual (the face values plus the counterterm
  diagrams) cancels as one ring identity valid in both schemes. This is the main remaining risk of
  route K. The margins do not bear on it.

## 2. What was computed

**Density.** For a family with denominators `D_i` (Euclidean sign, unit mass, p² = −1) let `ν` be the
componentwise maximum of the labels of `target + scaleless remainder`, and
`N = Σ_t c_t ∏ D_i^(ν_i − t_i)` the merged numerator. Up to constants and Gamma factors the family is

    ∫_{α>0} ∏ α_i^(ν_i − 1) · U^(−d/2) · e^(−F/U) · E_α[N] dα,

where `E_α` is the d-dimensional Gaussian mean with weight `exp(−Σ α_i D_i)`. This is the parent
lift of D-66: `D_i^k` is `(−∂_i)^k`. The on-shell `F` has only positive coefficients in all ten
families [C], so `F` and `U` have exact tropical orders.

**Margin.** At `α_i = c_i s^(w_i)`, with `w` shifted so that `F/U` has order 0, the margin is
`Σ w_i ν_i + ord(U^(−2) E[N])`. The integral converges when all margins are positive. The only other
direction is the overall scale `w = (1,…,1)`.

**Exactness.** Orders are computed in truncated power series over F_p, p = 2^61 − 1, with random
`c_i`. A nonzero leading coefficient mod p is nonzero over ℚ. A cancellation is certified only up to
a Schwartz–Zippel error (about 10^−16 per test); the final runs repeat every ray where a cancellation is needed with a
second seed.

**Which rays suffice [A].** Orders are linear on the cones of the common normal fan of all the `U`,
`F` polynomials in play (including those of the subtractions and the comparison of their exponents),
so positive margins on its rays give integrability. Rays were enumerated by an exact rank criterion
up to a bound on their entries (table in section 4; limits in section 6).

**Regulators [A].** A photon mass multiplies the density by `exp(−m_γ² Σ α_γ)`, and Pauli–Villars by
`∏(1 − exp(−(Λ² − m_γ²) α_γ))`. Both lie in [0,1] and depend only on the photon parameters. If each
subtraction is taken at the same α, they are common factors. One majorant is then uniform in
(m_γ, Λ⁻¹). This is the reason to keep D-67's "same inner parameters".

## 3. Before subtraction

Lines are numbered 0–8 as in `SetETraceKinematics.lean`: 0, 1, 2 are the photons. `ν` is on lines
0,1,2 | 3,4,…; `n` is the largest order of `N` in the `D_i`. All entries are **[C]**, at d = 4.

| family | ν | \|ν\|, n | terms U, F | overall UV, labels → merged | critical UV subgraphs (margin 0) | critical soft regions |
|---|---|---|---|---|---|---|
| f3a | 111 \| 22222 | 13, 8 | 30, 81 | −1 → 1 | {2,6,7}, {0,3,4}, {1,2,4,5,6,7}, {0,1,3,4,5,6} | none |
| f3b | 111 \| 2232 | 12, 7 | 19, 44 | −1 → 1 | {2,6}, {0,3,4}, {1,2,4,5,6} | {0,1}, {1} |
| f3c | 111 \| 22222 | 13, 8 | 36, 101 | −1 → 1 | {1,2,4,5,6,7}, {0,1,3,4,5,6} | none |
| f3d | 111 \| 22222 | 13, 8 | 35, 100 | −1 → 1 | {2,5,6}, {1,2,4,5,6,7}, {0,2,3,4,5,6} | none |
| f3e | 111 \| 3222 | 12, 7 | 19, 44 | −1 → 1 | mirror of f3b | {0,2}, {0} |
| f3f | 111 \| 22222 | 13, 8 | 35, 100 | −1 → 1 | mirror of f3d | none |
| f3g | 111 \| 2322 | 12, 7 | 20, 47 | −1 → 1 | {2,5}, {1,2,4,5,6}, {0,2,3,4,5} | {0,1} |
| f3h | 111 \| 422 | 11, 6 | 12, 23 | −1 → 1 | {1,4}, {2,5} | {0,1}, {0,2}, and **{0} with margin −1** |
| f3i | 111 \| 3222 | 12, 7 | 24, 60 | −1 → 1 | {2,5,6}, {1,4,5}, {1,2,4,5,6} | {0} |
| f3j | 111 \| 332 | 11, 6 | 13, 25 | −1 → 1 | {2,5}, {1,2,4,5} | {0}, {0,1} |

The disjoint pairs in f3a, f3b, f3e and f3h also give a critical (non-ray) product face. In a soft
region the listed photons scale as `α ~ s^(−2)`, the electron lines carrying only their momenta as
`s^(−1)`, and the enclosed subgraph as `s^0`. Every critical soft region encloses a complete 1PI
self-energy subgraph; this is why f3a, f3c, f3d and f3f have none.

## 4. After subtraction

**The terms.** Each critical region γ has a scaling direction `u_γ` (+1 on the lines of a UV
subgraph; −2, −1 on the photons and electrons of a soft block). `T_γ` replaces `U^(−d/2) E[N]` by its
leading coefficient along `u_γ`, and `e^(−F/U)` by the product of the on-shell exponentials of the two
blocks into which γ splits the lines. For a soft γ it also carries the damping `(lead U_S / U_S)^4`,
as in the ladder pilot. The subtracted density is `Σ_S (−1)^|S| T_S`, over the sets S listed.

| family | forest S (letters below) | terms | min margin | rays, entry bound | status |
|---|---|---|---|---|---|
| f3c | 1, P, Q | 3 | **1** | 39, 6 | [C] |
| f3d | {1, P, Q, A, PA, QA} | 6 | **1** | 94, 5 + sampling | [C] |
| f3f | mirror of f3d | 6 | **1** | 94, 5 + sampling | [C] |
| f3a | {1, P, Q, A, B, AB, PA, QB} | 8 | **1** | 82, 5 + sampling | [C] |
| f3g | {1, P, Q, A, PA, QA} ∪ {1, A}·D | 8 | **1** | 68, 8 | [C] |
| f3j | {1, P, A, PA}·{1, C} ∪ {1, A}·{D, CD} | 12 | **1** | 36, 10 | [C] |
| f3i | {1, P, A, B, PA, PB}·{1, C} | 12 | **1** | 116, 8 | [C] |
| f3b | {1, P, B, A, PA, BA} ∪ {1, A, B, AB}·{D, E, DE} | 18 | **1** | 58, 8 | [C] |
| f3e | mirror of f3b | 18 | **1** | 58, 8 | [C] |
| f3h | {1, A, B, AB}·{1, D, E}·{1, C₂}, with A, B on shell | 24 | **1** | 36, 8 | [C], see below |

Letters (line sets; soft regions as photons ; electrons):

- f3a: A={2,6,7}, B={0,3,4}, P={1,2,4,5,6,7}, Q={0,1,3,4,5,6}.
- f3b: A={2,6}, B={0,3,4}, P={1,2,4,5,6}, D=(0,1 ; 3,4,5), E=(1 ; 5).
- f3c: P={1,2,4,5,6,7}, Q={0,1,3,4,5,6}.
- f3d: A={2,5,6}, P={1,2,4,5,6,7}, Q={0,2,3,4,5,6}.
- f3g: A={2,5}, P={1,2,4,5,6}, Q={0,2,3,4,5}, D=(0,1 ; 3,4,6).
- f3h: A={1,4}, B={2,5}, C=(0 ; 3), D=(0,1 ; 3,4), E=(0,2 ; 3,5).
- f3i: A={2,5,6}, B={1,4,5}, P={1,2,4,5,6}, C=(0 ; 3).
- f3j: A={2,5}, P={1,2,4,5}, C=(0 ; 3), D=(0,1 ; 3,4).

**Normalized margin.** Margin divided by the spread of the ray (largest minus smallest entry) is
exactly 1/2 at the soft ray (−2,…,−1,…) of f3c and f3j, the same value D-66 reports for set (d). For
the other families the runs certify only a lower bound of 3/7, because margins of 3 or more were not
resolved.

**What each step removes [C].**

- UV terms alone bring every UV region to margin at least 1 in all ten families. They finish f3a,
  f3c, f3d and f3f.
- The soft terms are needed exactly in the regions of the last column of section 3. In f3j, adding C
  without D leaves {0,1} critical, and also creates critical rays inside C, so soft terms must be
  nested too. In f3b, adding D without E leaves {1} critical.

**f3h: where the plain recipe fails [C].** After the four UV terms the ray (−2,0,0,−1,0,0) (photon 0
soft around both self-energies) still has margin −1.

- *Cause.* The parent lift integrates the self-energy part by parts in `α_e`. The leading UV term with
  damping `e^(−Φ)` then no longer integrates to the on-shell mass shift, and a finite mass residual
  remains in each insertion.
- *Repair 1, on-shell mass term.* For a one-loop self-energy block with photon parameter `α_γ`, electron
  parameter `α_e`, `V = α_γ + α_e`, `x = α_e/V`, the leading UV coefficient is exactly
  `V^(−3) [ m·(1+3x) + w·(3x−2) ]`, with `m`, `w` independent of the block. (Checked at 4 points for
  the blocks of f3b, f3g, f3h, f3j.) Adding `m·(1+x)·x·(2−x)·V^(−2)` gives the on-shell mass term.
  The margin at that ray becomes 0.
- *Repair 2, two-order soft term.* `C₂` removes the `s^(−1)` and `s^0` parts along C. In the sum over
  {1, A, B, AB} the `s^(−1)` parts cancel, so only the `s^0` coefficient is subtracted.
- With both, and D and E inside the forest, the minimum margin is 1.

## 5. Dimension d near 4

- **The certificate data are not the full numerator away from d = 4.** The tables
  `f3?ScalelessRemainder` are specialized at d = 4. Combined with `f3?Target` at d ≠ 4, they bring
  back power divergences with coefficient O(d − 4) in every family except f3j [C]. Such a term has
  no majorant, so *d-dependent scaleless completions are required*.
- **f3j needs none.** `f3jTarget` already contains its scaleless labels over ℤ[d]. The subtracted
  sum has minimum margin 1 at d = 4, 5 and at a random generic d. **[C]**
- **The other families.** For f3a, f3b, f3c, f3d, f3g, f3h, f3i a completion by zero-sector labels that
  restores the d = 4 margins (up to margin 1) on the bare fan rays exists at two random d. The linear
  system has the same rank there and at d = 4 **[C]**, so the completion can be chosen as
  `S(4) + O(d − 4)` **[A]**. f3e and f3f follow by mirror symmetry **[A]**.
- **Exact trace at integer d = 6.** The scaleless part was fitted to the exact trace for f3a, f3b,
  f3c, f3d, f3g, f3h and f3j. For f3b, f3d, f3g and f3h the critical rays were compared and are the
  same as at d = 4. The subtracted sum has minimum margin 1 for f3b, f3d, f3g and f3j **[C]**.
- **Fits that failed.** For f3i no fit was found at d = 6 (147 and 284 trial labels) or at d = 5
  (284 labels); for f3b none at d = 5 (773 labels). The likely cause is that the trial label sets were
  too small, but this was not established **[O]**. The existence statement above does not use these
  fits, and it does not show that its completion equals the true trace numerator.
- **Not computed:** the subtracted margins at d ≠ 4 for f3a, f3c, f3e, f3f, f3h, f3i. For them
  uniformity near d = 4 is inferred, not checked **[O]**.
- The factor `U^(−(d−4)/2)` and the damping move each margin by O(d − 4), so margin 1 leaves room for
  a uniform majorant **[A]**. The explicit majorant has not been constructed.

## 6. Independent checks

| check | result |
|---|---|
| Set (d), bare | All 254 faces and all fan rays have margin ≥ 1; minimum normalized margin 1/2, as in D-66. The overall margin is 0 label by label and 1 merged, consistent with `sdMerged_weightedTop_zero`. **My fan of `U·F` has 23 rays, not 39**; adding the photon-mass polynomial gives 24. I could not reproduce the count 39 and do not know which fan D-66 used. |
| Two-loop rainbow (f2b) | Critical: UV {1,4} and the outer-soft region. After {1, A}·{1, D}: minimum margin 1. These are the two subtractions of `LadderBridgeSubtractions.lean`. |
| Two-loop crossed (f2a) | Critical: its two vertex subgraphs, no soft region. After 3 terms: minimum margin 1. |
| Set (e) labels against the trace | For all ten families `target(4) + remainder` equals an independently coded 4×4 Dirac trace, as a function of the momenta, at random points mod p. The trace uses my own metric convention; the relative sign of the projector terms was not separately compared with `seCovPauliValue`. This pointwise identity is not yet in Lean for set (e). |
| Gaussian moments | Engine against Taylor coefficients of `U^(−2) e^(−F/U)` at orders 3, 4, 5 (f3c, f3j, f3h): equal. |
| Real arithmetic, f3j | Second implementation (260 digits), s from 10^−4 to 10^−5. Slopes on the four critical rays: bare 0.00, subtracted 1.00. Overall scale: 1.00. |
| Random directions | About 40 non-ray vectors per family (not f3h), entries 0–4: margins ≥ 1. |
| Ray enumeration | Agrees with Qhull on the bare fans of set (d), f3c, f3j, and on the 4-term fan of f3j (36 rays). |

**Limits of the ray enumeration.** The largest ray entry found is 7. For f3b, f3e, f3g, f3i, f3j, f3c and
f3h the entry bound exceeds the largest entry found. For f3a, f3d and f3f the bound 5 does not, so
rays were added by sampling maximal cones (no bound on entries); three independent samples gave no
new rays after the first. The same sampling reproduced the full lists for f3b, f3c, f3g, f3h, f3j,
and 115 of the 116 rays of f3i. Completeness of the lists for f3a, f3d and f3f is therefore strongly
supported, not proved.

An early run of the random-direction check reported margin −12. It was a truncation artefact of the
auxiliary grading and disappeared with a wider window; all numbers in section 4 use the wider window.

## 7. Pilot family

**Recommendation: f3j (the triple rainbow).** Ranking, by data size, number of terms and structure:

| rank | family | for | against |
|---|---|---|---|
| 1 | f3j | 6 lines, 306 labels at d = 4, order 6; target complete over ℤ[d]; margins checked at generic d; nested rainbow, so it extends the ladder pilot | 12 terms, soft terms, auxiliary line parameter |
| 2 | f3c | only 3 terms, no nesting, no soft region | 8 lines, 2658 labels, order 8; scaleless completion needed; crossed two-loop blocks |
| 3 | f3d (f3f by mirror) | 6 terms, no soft region | 8 lines, 2260 labels; completion needed |
| 4 | f3g | 7 lines, 928 labels, 8 terms | completion needed; soft term |
| 5 | f3i | 7 lines, 695 labels | 12 terms, 116 rays |
| 6 | f3a | no soft region | 8 lines, 2694 labels, 8 terms |
| 7 | f3b (f3e by mirror) | 7 lines, 820 labels | 18 terms |
| 8 | f3h | smallest data (248 labels) | mass term and two-order soft term; do last |

Two sizes drive the Lean cost. Fully expanded in the α, the numerator `U^n E[N]` has at most 33,649
monomials at order 6 on 6 lines, but up to 2.6 million at order 8 on 8 lines (a priori bounds, not
counts). The 8-line families need nested block coordinates or the moment recursion, not expansion.

f3j does not measure that cost. If f3j succeeds, f3c should be the second measurement before any
wide launch.

**Consequence of the soft terms [A].** UV face values converge for Re d < 4 and soft ones for
Re d > 4, so f3b, f3e, f3g, f3h, f3i and f3j need the auxiliary line parameter of the ladder pilot.
f3a, f3c, f3d and f3f do not: all their terms converge together for d slightly below 4.

### Interface

Notation for f3j: `α : Fin 6 → ℝ`, `ν = (1,1,1,3,3,2)`; `jU`, `jF` the 13- and 25-term polynomials;
`jMean d α` the Gaussian mean `E_α[N]`, a rational function with denominator a power of `jU`;
`jForest` the 12 sets of section 4; `jTerm S d α` the term `T_S`, including `∏ α_i^(ν_i−1)`, its
exponential and its damping; `jReg m Λ α = exp(−m² Σ α_γ) ∏ (1 − exp(−(Λ² − m²) α_γ))` over the three
photons. These are proposed names; none exists yet.

```
def jSub (d : ℂ) (α : Fin 6 → ℝ) : ℂ := ∑ S ∈ jForest, (-1) ^ S.card * jTerm S d α

theorem jSub_dominated : ∃ δ > 0, ∃ g : (Fin 6 → ℝ) → ℝ,
    IntegrableOn g {α | ∀ i, 0 < α i} ∧
    ∀ d : ℂ, ‖d - 4‖ < δ → ∀ α, (∀ i, 0 < α i) → ‖jSub d α‖ ≤ g α
```

Since `0 ≤ jReg ≤ 1` for 0 ≤ m ≤ Λ, the same `g` dominates `jReg m Λ α * jSub 4 α`. Dominated
convergence then gives both limits, `(m, Λ⁻¹) → 0` at d = 4 and `d → 4` without regulator, with the
common value `∫ jSub 4`. The two consumers are:

```
-- DR side (auxiliary line parameter as in LadderBridge.lean)
Σ_t f3jTarget_t(d) · I(t, d) = c(d) · ( ∫ jSub d + Σ_{S ≠ ∅} (-1)^(|S|+1) · jFace S d )
-- model side
(merged f3j model value at m, Λ) = c(4) · ( ∫ jReg m Λ · jSub 4 + Σ_{S ≠ ∅} (-1)^(|S|+1) · jFaceReg S m Λ )
```

### Packets

1. **e6j-data.** `jU`, `jF`, `jMean` in nested block coordinates; the lift of `f3jTarget` to ν; positivity
   of `jF`. *Also prove the pointwise trace identity for f3j* (section 6 shows that it holds).
2. **e6j-forest.** The 12 terms in closed form, with generated leading coefficients checked by the
   kernel, and the equality of leading coefficients at each critical ray.
3. **e6j-dom.** `jSub_dominated`. The product fan of the forest has 36 rays. Prefer the ladder method
   (block coordinates, separated power bounds) to a sector decomposition.
4. **e6j-faces.** Face values in both schemes. The UV and soft blocks factorize; the blocks are
   one-loop or two-loop rainbow.
5. **e6j-residual.** State the residual that f3j passes to the family sum. **Do this on paper first**
   (section 8).

Stop rule: if packet 3 does not close with a separated power bound for the UV terms {1, P, A, PA}
alone, stop and reassess before adding the soft terms.

## 8. Open points and risks

1. **Residual cancellation [O].** The counterterms used here are leading-coefficient (K-type) terms,
   not the on-shell counterterms of the frozen diagrams. They differ by finite parts, which multiply
   lower-order quantities that may themselves be divergent. The claim that all of this cancels over
   the ten families and the counterterm diagrams, as an identity valid in both schemes, was not
   tested. I recommend a short offline packet for it before e6j-dom.
2. **Soft terms contain two-loop objects [A].** The C terms of f3i and f3j multiply a soft factor by
   an on-shell two-loop self-energy block. They are products, but not elementary closed forms like
   the ladder's Beta integrals.
3. **From ray margins to a Lean majorant [A].** Margins give integrability by a toric argument. A Lean
   proof needs explicit bounds; their cost is what the pilot must measure.
4. **Scaleless completions.** Nine families need d-dependent completions (section 5). Their
   existence was checked, and the trace fit at d = 6 succeeded for six of the nine (not
   f3i; f3e and f3f by mirror only). Coefficients over ℤ[d] still have to be generated.
5. **f3h** needs its own design (mass term, two-order soft term). It should not be used to estimate
   the per-family cost.

## 9. Reproduction

Scripts (Python with numpy, scipy, sympy, mpmath, and a small C++ engine) are in the session folder
`/private/tmp/claude-501/s/967245993285/scratchpad/e6p0/`, which is temporary. To keep them,
copy them to `scripts/numerics/set_e_margins/` (protected, so not done here). A copy of the
sources is in the untracked folder `.scratch/set_e_margins/` of the laptop checkout. Orchestrator spot
check (2026-12-23): `final.py j 6` and `final.py c 3` rerun, minimum margin 1 in both; the 13 and 25
terms of the f3j polynomials were recomputed independently. `build.sh` compiles the
engine; `data.py` parses the Lean data read-only.

| script | content |
|---|---|
| `t3.py` | section 3 |
| `final.py <family> <bound>`, `final_fo.py` | section 4 and its forests |
| `h5.py <seed>` (uses `h4.py`) | f3h |
| `cone.py <families>` | ray lists by sampling maximal cones |
| `os1.py` | shape of the one-loop UV coefficient |
| `trd.py`, `d6.py`, `d6f.py`, `compl.py`, `jd.py` | section 5 |
| `t2.py D`, `dn.py`, `d39.py`, `two.py`, `chk1.py`, `chk2.py`, `real.py` | section 6 |
