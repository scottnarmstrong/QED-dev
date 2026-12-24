# (DR1): no pole through δ = 0 at d ≠ 4, for the bare families (version 2)

schemeB, 2026-12-24. Offline; no Lean, no commit. Version 2 takes in the laptop session's review of version 1 (via the coordinator): DR1 holds; their own non-projective fans agree (my counts plus one); the overall UV ray was missing, and the orders are not the same at both d. Version 1 stays as it is. Change table in §5.

## Verdict

**(DR1) holds for all ten bare families.** The proof has two parts:
- the laptop session's mixed-face lemma (`REVIEW-GAP-laptop.md` §A), which I checked line by line;
- an exact enumeration of the fan of each three-loop family, which their hull run did not finish, plus the overall UV ray, which the projective fan drops (§2).

There is no counterexample:
- every polar ray has one sign;
- the rays with d-coefficient 0 are the one-line contractions, whose hyperplanes are δ_i = −1, −2, …;
- the cuts a_i = 1 add poles to single regions, and these cancel in the sum.

What is not covered: the link F_f(d, 0) = dr_f needs the counterterm share and the IBP link with the density lifted to the parent (`ASSEMBLY-GAP-v3.md` §§3, 4).

## 1. The lemma, checked

Setting and notation are theirs: v is a weight with t → ∞, and Φ = A/U = Σx_e − R(a, x), where R is the effective resistance between the external ends.

1. **h_U(v) = h_U(v⁺) + h_U(v⁻).**
   - The monomials of U are the cotrees, the bases of a matroid. The greedy algorithm, in any order compatible with the weights, finds a maximal basis.
   - v⁺ and v⁻ are monotone functions of v, so the order of v is compatible with both, and one basis B is maximal for v, v⁺ and v⁻.
   - Then h_U(v) = Σ_B v = Σ_B v⁺ + Σ_B v⁻. ✓
2. **v ∈ C ⇒ v⁺ ∈ C.**
   - Φ ≥ 0, because R ≤ the resistance of the electron path, which is Σx_e.
   - Rayleigh: ∂R/∂r_l = i_l² with |i_l| ≤ 1. So ∂Φ/∂x_e ∈ [0, 1] and ∂Φ/∂a ∈ [−1, 0].
   - Raise the small parameters to 1 one at a time. An electron step adds at most c_e; a photon step does not increase Φ. So Φ along v⁺ is at most Φ along v plus Σc_e, which is O(1).
   - Since all coefficients are positive (`dr1/fan_*.out`: the minimum coefficient of U and F is 1 in all ten families), "Φ bounded" is the same as h_A ≤ h_U. ✓
3. **v⁻ ∈ C**, because Φ ≤ Σx_e = O(1) along v⁻. ✓
4. **v is not a ray** (their consequence 1). I check this with one closed cone that contains v, v⁺ and v⁻, so no linearity of h_A on the segment is needed:
   - the common maximal basis B is a vertex of Newt(U) and, because all three weights lie in C, also of Newt(U + A);
   - take the intersection of the normal cones of B in both polytopes with the closed orthant of v. It is a cone of the cut fan, and it contains v, v⁺ and v⁻;
   - an extreme ray is not a positive combination of two non-proportional vectors, so a mixed v is not a ray. ✓
5. **Rays outside C** have a flat exponential, so they give no pole. **On a cone with rays in C**, in toric coordinates:
   - Φ = Σ_m c_m ∏t_j^{h_U(r_j) − ⟨m, r_j⟩}·Ũ⁻¹, with exponents ≥ 0;
   - Ũ(0) > 0, by the common maximal basis;
   - so e^{−Φ} is smooth, and the poles lie only on the rays of the cone.

   This is the standard sector theorem with e^{−Φ}, written out for this case.
6. **The two sign cases** (their consequences 2 and 3):
   - v ≥ 0, v ≠ 0: every line lies in a cotree, so h_U > 0, and the d-coefficient −h_U/2 is nonzero;
   - v ≤ 0 with h_U = 0: supp v is a forest, and the degree at δ = 0 is negative. The hyperplane misses δ = 0. ✓

**Adopted.**

## 2. Exact fans, all ten families [CA, own script, engine of `sharp/` 422fb2d]

`dr1/dr1_fan.py` (and `dr1_fan_h.py` for h) takes the parent sector of the merged bare density. For each family it computes U and F exactly, the rays of the normal fan of Newt(U) + Newt(F) (projective, exact integer normals), and normalizes each ray so that trop F = trop U = h. For each ray it prints:
- the d-coefficient −h/2;
- the δ-coefficients (the photon entries);
- the integer part, which is the engine order of the bare density with its numerator, at d = 4 and at d = 823746551237.

Output: `dr1/fan_{a..j}_{4,823746551237}.out`.

Projective rays (the overall UV ray is added below; the laptop's non-projective counts are these plus one):

| family | rays | rays with h = 0 | mixed-sign rays | critical rays with h = 0 |
|---|---|---|---|---|
| a, c, d, f | 24, 25, 25, 25 | 8 | 0 | 0 |
| b, e | 19 | 6 | 0 | 0 |
| g | 18 | 6 | 0 | 0 |
| h | 15 | 4 | 0 | 0 |
| i | 23 | 7 | 0 | 0 |
| j | 15 | 5 | 0 | 0 |

- **h = 0 rays.** In every family they are exactly the one-line contractions (positive unit vectors in my convention). Their order is ≥ 1, so the pole is at δ_i ≤ −1 for a photon, and absent for an electron.
- **Rays through (4, 0)**, at order ≤ 0, include the soft rays (h = −2, −4) and the UV rays (h = 1, 2). Their d-coefficients are ±½, ±1, 2, all nonzero.
- **Radius.** The next pole at δ = 0 lies at |d − 4| = 2(o + k)/|h| ≥ 2/6, so F_f(d, 0) is holomorphic for 0 < |d − 4| < 1/3.
- **The two values of d.** The rays and their h are the same at both values of d. The **orders are not**: on 2 to 4 rays per family the order is 2 at d = 4 and 1 at d = 823746551237, because a (d − 4) factor of the numerator kills the order-1 coefficient at d = 4. The rays concerned are the UV rays with h = 2 and one electron entry 0 (all families), one UV ray with h = 1 in f3g and in f3j, and in f3h, f3i, f3j the unit ray of photon 0 (h = 0). All of them have order ≥ 1 at both values, so the conclusions above do not change. The generic-d order is the one that counts for the poles. The results agree with their random-weight test.
- **The overall UV ray** (all parameters to 0; v = (1, …, 1) in my sign convention) is missing from the table in all ten families. It is not a ray of the projective fan, because the normalization trop F = trop U fails on it (trop F − trop U = 1 there for every v + c(1, …, 1) shift). Its data:
  - h_U = L = 3, so the **d-coefficient is −3/2**;
  - the δ-coefficients are (1, 1, 1): one sign;
  - its hyperplanes are o + δ₁ + δ₂ + δ₃ − (3/2)(d − 4) = −k, with o its integer order. At δ = 0 this means d − 4 = 2(o + k)/3 with o + k ∈ ℤ: either d = 4 or |d − 4| ≥ 2/3. So it adds **no pole for 0 < |d − 4| < 1/3**, and the radius stays 1/3.
  - Why it is the **only** missing ray. Write α = t·x with x on the simplex. The polar cone is C = {v : Φ bounded}. Shifting v by c(1, …, 1) with c > 0 changes trop F − trop U by c, so C is the cone over its boundary {trop F = trop U}, plus the direction (1, …, 1). The rays of the boundary are the normalized rays of the projective fan, which is my table. The only further ray is (1, …, 1) itself: t → 0, the Γ(Σν − 3d/2)-type prefactor of the projective representation. The opposite direction t → ∞ is not polar: e^{−tΦ} decays wherever Φ > 0, and the directions with Φ → 0 are boundary rays, already in the table.

## 3. Cuts a_i = 1, the sum over regions

A cut through a cone of the fan adds rays w⁰ = q·w⁺ + p·w⁻ with w⁰_i = 0. On a single region these give real poles. In two variables, the integral of t₊^{A−1}t₋^{B−1} over the wedge equals p/(A(pB + qA)), and over the complement it equals 1/(AB) − p/(A(pB + qA)). The sum is 1/(AB), so the pole cancels.

In general:
- inside one cone σ, the pieces of all regions subdivide σ;
- on {Re L_r > 0 for the rays of σ}, every piece converges, because the order is linear on σ, so L at a new ray is a positive combination;
- there, the pieces add up to the integral over σ;
- by uniqueness of meromorphic continuation, Σ_Q I_Q equals the cone-sum continuation everywhere.

So **the cut rays give no pole in the sum.** By §1 they also have one sign. ∎

## 4. Statement proved

Including the overall UV ray: for each family f and each complex d with 0 < |d − 4| < 1/3, the meromorphic function F_f(d, δ) = Σ_Q I_Q[bare f](d, δ) is holomorphic at δ = 0. Its value there does not depend on the direction from which δ → 0.

Two things remain:
- the identification with the master value, through the density lifted to the parent with regulators on the parent lines (`ASSEMBLY-GAP-v3.md` §4 B.6);
- the same check for the letters. These are products of factors with the same U and Φ, and sharp block constants whose hyperplanes are δ_i + (4 − d)L_γ/2 = −n, with d-coefficient ≠ 0. Their consequence 5 covers this, and I checked it on paper.

## 5. Changes against version 1

| # | change | where | asked by |
|---|---|---|---|
| 1 | overall UV ray added (all ten families): d-coefficient −3/2, δ-coefficients (1, 1, 1), no pole for 0 < \|d − 4\| < 1/3; why it is the only ray the projective fan drops | §2, §4 | laptop repair 3 |
| 2 | "results the same at both d" corrected: rays and h agree, but orders drop from 2 (d = 4) to 1 (generic d) on 2 to 4 rays per family; all ≥ 1, conclusions unchanged | §2 | laptop repair 5 |
| 3 | references to `ASSEMBLY-GAP-v3.md` (IBP link through the lifted density) | verdict, §4 | laptop repair 2 |
