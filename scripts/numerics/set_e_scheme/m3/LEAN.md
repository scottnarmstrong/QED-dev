# Lean design for Theorem R

Packet m3, 2026-12-24. Paper only, no Lean written. The proof is M3.md section 2a.
Marks: **[CA]** computed, **[L]** exists in Lean or Mathlib (I read the statement), **[J]** judgement.

## 0. Three decisions

1. **No smoothness, no division lemma.** A higher-order Schwarz lemma in one complex variable, used once per critical ray. Mathlib has it.
2. **No theory of fans.** A decision tree of integer linear forms shows that every x = log α lies in one of the listed simplicial cones. Completeness of the ray list is never needed.
3. **No change of variables and no integral over a cone.** The result is a pointwise bound by the existing majorant `pMaj`.

## 1. General statement

```lean
/-- monomials with positive coefficients -/
abbrev PPoly (n : ℕ) := List ((Fin n → ℕ) × ℕ)

structure RTerm (n : ℕ) where
  sign : ℤ
  us   : List ℕ                        -- U-factors, indices into the list `P`
  ex   : List (ℕ × ℕ)                  -- exponent pieces A/B, indices into `P`
  num  : List (List ℤ × List (ℕ × ℕ))  -- coefficient in ℤ[d], powers of the atoms

structure RData (n : ℕ) where
  P     : List (PPoly n)               -- U's, and the A, B of the exponents
  atoms : List (ZPoly n × ℕ)           -- N_a / P_a with any integer coefficients
  nu    : Fin n → ℕ                    -- all ν_i ≥ 1
  terms : List (RTerm n)

-- S.dens d α = ∏ α_i^(ν_i-1) * Σ_X sign_X * (∏ U_X)^(-d/2) * exp (-Σ A/B) * num_X(atoms, d)

theorem RData.dominated (S : RData n) (c : Cert n) (h : c.check S = true) :
    ∃ C, ∀ d : ℂ, ‖d - 4‖ ≤ 1/4 → ∀ α, (∀ i, 0 < α i) →
      ‖S.dens d α‖ ≤ C * SetEPC.pMaj c.δ α
```

`Cert n`: rays (integer vectors); simplicial cones (n ray indices); the tree; per ray the partition of the non-flat terms into classes; per cone the partition of the terms into groups; δ.
`check` includes 0 < δ and δ·V ≤ 1 − κ/8.
With `interior_limits` and `integrableOn_pMaj` this gives both limits. Measurability and continuity in d are general lemmas about `dens`.

## 2. The proof without smoothness

For one simplicial cone and one group G (M3.md 2a, Steps 1, 3, 4):

1. Fix real t. Let I be the non-flat indices with t_i < ρ. Replace t_i by complex z_i, one variable at a time.
2. *Bound.* |f| ≤ C on the polydisc: finite sums and products, Re L_P ≥ c/2, and x^N e^{−cx} ≤ C_N for the flat factors.
3. *Differentiability* in one z_i: `fun_prop`-type goals. L_P is a polynomial; the power needs L_P in the slit plane, which follows from Re L_P > 0.
4. *Vanishing* at z_i = 0 from (V).
5. *Schwarz* [L]: `dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO` (Mathlib, `Analysis/Complex/Schwarz.lean`). If f maps ball c R₁ into closedBall (f c) R₂ and f w − f c = o(‖w − c‖^n), then dist (f z) (f c) ≤ R₂ (dist z c/R₁)^(n+1).
6. Iterate over I by induction on a list of indices.

*Point to watch.* For the second variable the vanishing is needed for every value of the first one in the disc, 0 included. For nonzero values it is (V). At 0 it follows by continuity.

**Order needed [CA].** If the leading order of the terms is 0, Schwarz is used with n = 0 and (V) is just "the leading coefficients sum to 0"; no U-power or exponential is expanded.

| density | (ray, term) pairs of order 0 | of order −1 |
|---|---|---|
| y₂ f2b | 21 | 0 |
| y₂ f2a | 18 | 0 |
| j₂ f2a | 51 | 0 |
| j₂ f2b | 31 | 12 |

Only j₂ f2b needs a first derivative.

## 3. Kernel checks

**(F)**, once per density, then per cone:
- a table ⟨m, v⟩ for all rays and monomials;
- per simplicial cone: for each P one monomial index that is minimal in all n rows; for each exponent piece, one sign in all n rows;
- num + den need not be a separate polynomial: the sign test is the same condition.

**Groups and classes**, per cone: the listed groups agree in (κ, J), and for i ∉ J each class at v_i lies in one group. This is a comparison of lists, so **Step 2 of the paper proof needs no Lean proof**.

**(V)**, per ray and class, not per cone:
- the leading products of the U's agree (polynomial identity);
- the leading exponents agree (cross-multiplied polynomial identity);
- the coefficients of order ≤ 0 sum to 0 after clearing denominators, as polynomials in α and d.

**Cost.** Counts are [CA]; the products in the last three count columns are upper bounds computed from them.

| | y₂ f2b | j₂ f2b | y₂ f2a | j₂ f2a |
|---|---|---|---|---|
| variables; monomials of all polynomials of (F) | 4; 41 | 4; 39 | 5; 67 | 5; 85 |
| order table, integer products | 5,000 | 4,400 | 14,000 | 25,000 |
| simplicial cones | 120 | 108 | 388 | 620 |
| (F), comparisons per cone | 164 | 156 | 335 | 425 |
| tree: leaves; depth | 122; 9 | 109; 8 | 396; 10 | 624; 12 |
| (V): terms in cleared numerators, largest; sum | 88; 340 | 310; 985 | 85; 362 | 408; 3,008 |

The (V) sizes are per term, before the class sum and before a common denominator, so the checked polynomials can be larger.
**Kernel time is not measured.** The numbers are small next to the f3d numerator checks (17–54 s each, 3 GB; `plans/f3d/COST.md`), so I expect no problem at two loops [J]. The first test should measure it.

## 4. Covering without fans

`inductive Tree | leaf (cone : ℕ) (cert) | node (h : Fin n → ℤ) (pos neg : Tree)`.
- At a node, split on 0 ≤ ⟨h, x⟩ (`le_total`).
- At a leaf the path gives inequalities ⟨h_k, x⟩ ≥ 0. The cone coordinates are s_j = ⟨D_j, x⟩/Δ, with D_j integer and Δ > 0. The leaf certificate writes each D_j as a combination of the path forms with coefficients ≥ 0, so s_j ≥ 0.
- Two integer checks: that combination, and Σ_j D_j ⊗ v_j = Δ·1, which gives Δx = Σ_jΔs_j v_j.
- Soundness is an induction on the tree.

The trees above come from a greedy search with a floating-point LP. On 20,000 random points per density none was missed [N]. The exact leaf certificates are not computed yet.

## 5. Existing lemmas

| lemma | use |
|---|---|
| `SetEPC.pMaj`, `integrableOn_pMaj`, `pMaj_nonneg` [L] | the majorant, already for every n |
| `SetEFam.interior_limits` [L] | both limits from the bound |
| `dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO` [L] | Step 4 |
| `SepDom.add`, `SepDom.coeff` (SetESep) [L] | adding densities; otherwise SetESep is not needed |
| rest of SetEPC* (3,796 lines) | not used: three loops only, and gains of one decoupled block instead of (V) |
| numerator checker behind `eBound` | its polynomial arithmetic may serve for (V); not checked |

## 6. Line estimate [J]

| general part | lines |
|---|---|
| data types, evaluation, measurability, continuity in d | 250–350 |
| chart: P(α(z)) = monomial × L_P(z); bounds for L_P on discs | 350–500 |
| one term: bound, flat pieces, differentiability | 350–500 |
| iterated Schwarz | 150–250 |
| (V) implies vanishing, order 0 | 250–400 |
| tree, cone coordinates, comparison with `pMaj` | 200–300 |
| polynomial checker and soundness of `check` | 350–600 |
| **sum** | **1,900–2,900** |
| extra for order −1 (j₂ f2b only) | 250–400 |

| per density | by hand | generated |
|---|---|---|
| y₂ f2b | 100–150 | 300–500 |
| y₂ f2a | 80–120 | 700–1,200 |
| j₂ f2b | 100–150 | 400–700 |
| j₂ f2a | 80–120 | 1,200–2,000 |

**Total 5,100–8,200, of which about 2,500–3,800 by hand.** The mirror symmetry 0↔1, 3↔5 of f2a is not used; it could halve its generated part.
Not included: that these densities are j₂ and y₂ (traces, letters, regulated functions), and any three-loop family.

## 7. Smallest useful test

1. **One-loop F₁ (j₁)**: lines a₀, a₃, ν = (1,2), terms 1, A (e^{−a₀}), C.
   - 6 rays, 6 cones, a tree with 6 leaves [CA].
   - Critical rays: (1,1) UV with terms 1, A; (−2,−1) soft with terms 1, C. All orders are 0.
   - It has a UV letter, a soft letter, a flat face and complex d, so it tests every general lemma except order −1. The mixed region is not present.
   - Check of the density: |∫|/8 = 4.5000 = 9/2 [N]. The overall sign of my one-loop trace is opposite to the convention.
   - Size: the general part plus about 150 lines.
2. **y₂ f2b**: 30 rays, 120 simplicial cones, order 0 only, no soft letters, 31 cones in the mixed region. It tests kernel cost and the certificate generator.
3. Then j₂ f2a (order 0, largest certificate), and j₂ f2b with the derivative.

**Stop rule.** If y₂ f2b takes more than a few minutes in the kernel, change the checker before going on: three-loop fans will be much larger.

## 8. Risks

- Dependent indices for powers of complex z with integer exponents. Keep all exponents in ℕ by dividing by the minimal monomial first.
- Uniform constants: C is a finite maximum over cones and groups. State every lemma as ∃ C and never compute it.
- At three loops the general part is unchanged. The number of cones, and orders below −1, are open.
