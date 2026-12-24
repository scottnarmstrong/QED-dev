## 4. After subtraction

**The terms.** Each critical region γ has a scaling direction `u_γ` (+1 on the lines of a UV
subgraph; −2, −1 on the photons and electrons of a soft block). `T_γ` replaces `U^(−d/2) E[N]` by its
leading coefficient along `u_γ`, and `e^(−F/U)` by the product of the on-shell exponentials of the two
blocks into which γ splits the lines. For a soft γ it also carries the damping `(lead U_S / U_S)^4`,
as in the ladder pilot. The subtracted density is `Σ_S (−1)^|S| T_S`, over the sets S listed.

| family | forest S (letters below) | terms | min margin | rays, entry bound | status |
|---|---|---|---|---|---|
| f3c | 1, P, Q | 3 | **1** | @c | [C] |
| f3d | {1, P, Q, A, PA, QA} | 6 | **1** | @d | [C] |
| f3f | mirror of f3d | 6 | **1** | @f | [C] |
| f3a | {1, P, Q, A, B, AB, PA, QB} | 8 | **1** | @a | [C] |
| f3g | {1, P, Q, A, PA, QA} ∪ {1, A}·D | 8 | **1** | @g | [C] |
| f3j | {1, P, A, PA}·{1, C} ∪ {1, A}·{D, CD} | 12 | **1** | @j | [C] |
| f3i | {1, P, A, B, PA, PB}·{1, C} | 12 | **1** | @i | [C] |
| f3b | {1, P, B, A, PA, BA} ∪ {1, A, B, AB}·{D, E, DE} | 18 | **1** | @b | [C] |
| f3e | mirror of f3b | 18 | **1** | @e | [C] |
| f3h | {1, A, B, AB}·{1, D, E}·{1, C₂}, with A, B on shell | 24 | **1** | @h | [C], see below |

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
  back power divergences with coefficient O(d − 4) in every family except f3j [C; checked for f3a,
  f3b, f3e, f3g, f3h, f3i]. Such a term has no majorant, so *d-dependent scaleless completions are
  required*.
- **f3j needs none.** `f3jTarget` already contains its scaleless labels over ℤ[d]. The subtracted
  sum has minimum margin 1 at d = 4, 5 and at a random generic d. **[C]**
- **The other families.** For f3a, f3b, f3c, f3d, f3g, f3h, f3i a completion by zero-sector labels that
  restores the d = 4 margins (up to margin 1) on the bare fan rays exists at two random d. The linear
  system has the same rank there and at d = 4 **[C]**, so the completion can be chosen as
  `S(4) + O(d − 4)` **[A]**. f3e and f3f follow by mirror symmetry **[A]**.
- **Exact trace at integer d = 6.** The full numerator was reconstructed for f3b, f3d, f3g, f3h, f3j.
  The set of critical rays is the same as at d = 4. The subtracted sum has minimum margin 1 for @n6
  **[C]**.
- The factor `U^(−(d−4)/2)` and the damping move each margin by O(d − 4), so margin 1 leaves room for
  a uniform majorant **[A]**. The explicit majorant has not been constructed.

## 6. Independent checks

| check | result |
|---|---|
| Set (d), bare | All 254 faces and all fan rays have margin ≥ 1; minimum normalized margin 1/2, as in D-66. The overall margin is 0 label by label and 1 merged, consistent with `sdMerged_weightedTop_zero`. **My fan of `U·F` has 23 rays, not 39**; adding the photon-mass polynomial gives 24. I could not reproduce the count 39 and do not know which fan D-66 used. |
| Two-loop rainbow (f2b) | Critical: UV {1,4} and the outer-soft region. After {1, A}·{1, D}: minimum margin 1. These are the two subtractions of `LadderBridgeSubtractions.lean`. |
| Two-loop crossed (f2a) | Critical: its two vertex subgraphs, no soft region. After 3 terms: minimum margin 1. |
| Set (e) labels against the trace | For all ten families `target(4) + remainder` equals an independently coded 4×4 Dirac trace, as a function of the momenta, at random points mod p. This pointwise identity is not yet in Lean for set (e). |
| Gaussian moments | Engine against Taylor coefficients of `U^(−2) e^(−F/U)` at orders 3, 4, 5 (f3c, f3j, f3h): equal. |
| Real arithmetic, f3j | Second implementation (260 digits), s from 10^−4 to 10^−5. Slopes on the four critical rays: bare 0.00, subtracted 1.00. Overall scale: 1.00. |
| Random directions | About 40 non-ray vectors per family (not f3h), entries 0–4: margins ≥ 1 for @rnd. |
| Ray enumeration | Agrees with Qhull on the bare fans of set (d), f3c, f3j, and on the 4-term fan of f3j (36 rays). |

**Limits of the ray enumeration.** @lim

An early run of the random-direction check reported margin −12. It was a truncation artefact of the
auxiliary grading and disappeared with a wider window; all numbers in section 4 use the wider window.

