/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.LongStored
public import QED.FourLoop.GroupV.Path.Change
public import QED.FourLoop.GroupV.Path.FactorTables
public import QED.FourLoop.GroupV.Path.MatrixLimits

/-!
# The limit of the product of a stored row with a column

The entries of a row are the coefficients of a stored value. The entries of the new column are
polynomials in `z` and `d - 4`, divided by a power of `d - 4`. With a common denominator of the row,
the product is an identity of polynomials: its lowest power of `d - 4` is known, and the rest has
one power more. Only this identity is needed for the limit `d → 4`.

`ProductIdentity.genZ_tendsto` is the limit for one row and one column, and
`HasMatrixLimits.of_products` has the limits for all rows and columns.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

noncomputable section

open Filter Topology Polynomial
open QED.Algebra.RowCert (Pol2 Side ev py)
open QED.Algebra.RatCert.Replay

/-- **The product of a stored value with a column.** `v κ` is the entry of the column for the label
`κ`, without the denominator `(d - 4) ^ s`. The row has the common denominator with the integer `K`
and the powers `E`, and its function `a` has the cofactor `cof a`; the row is divided by the powers
`w`. The factor `i₀` is `d - 4`. The limit is `r / U`, and `g` is what cancels in it. -/
structure ProductIdentity (F : ℕ → Factor) (i₀ : ℕ) (V : StoredValue) (w : ℕ) (v : ℕ → Pol2)
    (s K E : ℕ) (cof : ℕ → ℂ → ℂ → ℂ) (g r U : ℤ[X]) : Prop where
  /-- The integer of the common denominator is not zero. -/
  integer_ne_zero : K ≠ 0
  /-- The powers `w` do not contain `d - 4`. -/
  divisor_eq : factorPower w i₀ = 0
  /-- The cofactors belong to the common denominator. -/
  cofactor : ∀ a < V.n, ∀ x y,
    cof a x y * denominator F x y (functionInteger V.x a) (columnAndPowers V.x a / 2 ^ 64) =
      denominator F x y K E
  /-- The common denominator has at least the powers of each function. -/
  powers_le : ∀ a < V.n, ∀ i < 64,
    factorPower (columnAndPowers V.x a / 2 ^ 64) i ≤ factorPower E i
  /-- The lowest power of `d - 4` in the product. -/
  product : ∃ q : Pol2, ∀ x y, ∑ a ∈ Finset.range V.n,
    ev x y (V.num a) * cof a x y * ev x y (v (columnAndPowers V.x a % 2 ^ 64)) =
      y ^ (factorPower E i₀ + s) * (g.aeval x * r.aeval x) +
        y ^ (factorPower E i₀ + s + 1) * ev x y q
  /-- The denominator of the limit. -/
  denominator_eq : g * U = denominatorPoly F i₀ K E * denominatorPoly F i₀ 1 w

/-- **The limit of the product.** The row is given over the table of factors `F'`, which agrees with
`F` except at the places where the mask has the digit 31, and the common denominator has no powers
there. -/
theorem ProductIdentity.genZ_tendsto {l : Filter ℝ} (hl : l ≤ 𝓝 4) (h4 : ∀ᶠ d in l, d ≠ 4)
    {F F' : ℕ → Factor} {i₀ : ℕ}
    (hF : Gen l fun d z => ∀ i < 64, ev (z : ℂ) ((d : ℂ) - 4) (F i).pol ≠ 0) (h0 : i₀ < 64)
    (he : (F i₀).pol = py) (hF0 : ∀ i < 64, i ≠ i₀ → (F i).pol.coeff 0 ≠ 0) {mask : ℕ}
    (hT : ∀ i < 64, factorPower mask i = 31 ∨ F' i = F i) {V : StoredValue} {N : ℕ}
    {κ : Fin N → ℕ} (hκ : Function.Injective κ)
    (hc : ∀ a < V.n, ∃ j, κ j = columnAndPowers V.x a % 2 ^ 64) {w : ℕ} {v : ℕ → Pol2}
    {s K E : ℕ} (hE : E &&& mask = 0) {cof : ℕ → ℂ → ℂ → ℂ} {g r U : ℤ[X]}
    (h : ProductIdentity F i₀ V w v s K E cof g r U) :
    GenZ fun z => Tendsto (fun d : ℝ => ∑ j, V.coefficient F' (κ j) (z : ℂ) ((d : ℂ) - 4) /
        denominator F (z : ℂ) ((d : ℂ) - 4) 1 w *
          (ev (z : ℂ) ((d : ℂ) - 4) (v (κ j)) / ((d : ℂ) - 4) ^ s)) l
      (𝓝 (r.aeval (z : ℂ) / U.aeval (z : ℂ))) := by
  have hgU : g * U ≠ 0 := by
    rw [h.denominator_eq]
    exact mul_ne_zero (denominatorPoly_ne_zero hF0 h.integer_ne_zero E)
      (denominatorPoly_ne_zero hF0 one_ne_zero w)
  have hV (a) (ha : a < V.n) (i) (hi : i < 64) (h1 : factorPower mask i = 31) :
      factorPower (columnAndPowers V.x a / 2 ^ 64) i = 0 :=
    Nat.eq_zero_of_le_zero ((h.powers_le a ha i hi).trans (factorPower_eq_zero_of_land hE h1).le)
  obtain ⟨q, hq⟩ := h.product
  refine (hF.genZ.and (genZ_ne hgU)).mono fun z _ _ ⟨hz, hgz⟩ => ?_
  have hy : Tendsto (fun d : ℝ => (d : ℂ) - 4) l (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp) : Tendsto _ (𝓝 (4 : ℝ)) _).mono_left hl
  have h1 : Tendsto (fun y : ℂ => g.aeval (z : ℂ) * r.aeval (z : ℂ) + y * ev (z : ℂ) y q) (𝓝 0)
      (𝓝 (g.aeval (z : ℂ) * r.aeval (z : ℂ))) := by
    have h2 := (tendsto_id (α := ℂ) (x := 𝓝 0)).mul ((ev_continuous (z : ℂ) q).tendsto 0)
    simpa using h2.const_add (g.aeval (z : ℂ) * r.aeval (z : ℂ))
  rw [map_mul] at hgz
  have h3 := (tendsto_denominatorAtZero F i₀ (z : ℂ) K E).mul
    (tendsto_denominatorAtZero F i₀ (z : ℂ) 1 w)
  rw [← aeval_denominatorPoly, ← aeval_denominatorPoly, ← map_mul, ← h.denominator_eq,
    map_mul] at h3
  have h2 := h1.div h3 hgz
  rw [mul_div_mul_left _ _ (left_ne_zero_of_mul hgz)] at h2
  refine (h2.comp hy).congr' ?_
  filter_upwards [hz, h4] with d h3 h5
  have hy0 : (d : ℂ) - 4 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h5)
  simp only [Function.comp_apply, Pi.div_apply]
  set y : ℂ := (d : ℂ) - 4
  set x : ℂ := (z : ℂ)
  have hne (k E' : ℕ) (hk : k ≠ 0) : denominator F x y k E' ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 hk)
      (Finset.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (h3 i (Finset.mem_range.1 hi)))
  have h6 : ∑ j, V.coefficient F' (κ j) x y * ev x y (v (κ j)) = (y ^ (factorPower E i₀ + s) *
      (g.aeval x * r.aeval x) + y ^ (factorPower E i₀ + s + 1) * ev x y q) /
        denominator F x y K E := by
    rw [← StoredValue.val_eq_sum_coefficient hκ hc fun k => ev x y (v k), val_eq_of_table hT hV,
      StoredValue.val, ← hq, Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h7 := h.cofactor a (Finset.mem_range.1 ha) x y
    have h8 := hne K E h.integer_ne_zero
    rw [← h7] at h8 ⊢
    have h9 := left_ne_zero_of_mul h8
    have h10 := right_ne_zero_of_mul h8
    field_simp
  have h7 : ∑ j, V.coefficient F' (κ j) x y / denominator F x y 1 w * (ev x y (v (κ j)) / y ^ s) =
      (∑ j, V.coefficient F' (κ j) x y * ev x y (v (κ j))) / (denominator F x y 1 w * y ^ s) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => div_mul_div_comm _ _ _ _
  have h8 := hne K E h.integer_ne_zero
  have h9 := hne 1 w one_ne_zero
  rw [h7, h6]
  rw [denominator_split h0 he] at h8 h9 ⊢
  rw [denominator_split h0 he x y 1 w, h.divisor_eq, pow_zero, one_mul]
  rw [h.divisor_eq, pow_zero, one_mul] at h9
  have h10 := right_ne_zero_of_mul h8
  rw [div_div, div_eq_div_iff (mul_ne_zero h10 h9)
    (mul_ne_zero h8 (mul_ne_zero h9 (pow_ne_zero _ hy0)))]
  ring

/-- **The limits of the products as a matrix, from identities of polynomials.** The rows have the
stored values `value i` in the integrals `κ j`, over the factors `F`, divided by the powers `w i` of
the factors `F₂`. The column `k` has the entries `v k (κ j) / (d - 4) ^ s k`. The last four
assumptions are identities between the limits. -/
theorem HasMatrixLimits.of_products {l : Filter ℝ} (hl : l ≤ 𝓝 4) (h4 : ∀ᶠ d in l, d ≠ 4)
    {F F₂ : ℕ → Factor} (hF₂ : Gen l fun d z => ∀ i < 64, ev (z : ℂ) ((d : ℂ) - 4) (F₂ i).pol ≠ 0)
    {i₀ : ℕ} (h0 : i₀ < 64) (he : (F₂ i₀).pol = py) (hF0 : checkFactorsAtFour F₂ i₀ 64 = true)
    {mask : ℕ} (hT : ∀ i < 64, factorPower mask i = 31 ∨ F i = F₂ i) {n N : ℕ} {hn : n ≤ N}
    {value : ℕ → StoredValue} {w : ℕ → ℕ} {κ : Fin N → ℕ} (hκ : Function.Injective κ)
    (columns : ∀ i < N + n, ∀ a < (value i).n, ∃ j, κ j = columnAndPowers (value i).x a % 2 ^ 64)
    {v : Fin N → ℕ → Pol2} {s : Fin N → ℕ} {K E : ℕ → ℕ} {cof : ℕ → ℕ → ℂ → ℂ → ℂ} {g : ℕ → ℤ[X]}
    {P : ℕ → Fin N → ℤ[X]} {U : ℕ → ℤ[X]} (hE : ∀ i < N + n, E i &&& mask = 0)
    (products : ∀ i < N + n, ∀ k, ProductIdentity F₂ i₀ (value i) (w i) (v k) (s k) (K i) (E i)
      (cof i) (g i) (P i k) (U i))
    {Row : Fin N → Side} {den : Fin n → ℕ} {e : Fin n → ℤ[X]} {m : Fin n → Fin n → ℤ[X]}
    {c : Fin n → ℤ[X]} {M : Fin n → Fin N → ℤ[X]}
    (det_ne : (Matrix.of fun i k : Fin N => P i k).det ≠ 0) (factor_ne : ∀ i, c i ≠ 0)
    (system : ∀ i : Fin n, ∀ k, c i * P (N + i) k = ∑ j : Fin N, M i j * P j k)
    (coefficient : ∀ i j : Fin n, M i (Fin.castLE hn j) *
      ((e i).comp (1 - X) * (den j : ℤ[X]) * U j) =
        -2 * X * (den i : ℤ[X]) * (m i j).comp (1 - X) * (c i * U (N + i)))
    (relation : ∀ i, ∀ j : Fin N, n ≤ j → Row j = [] ∨ M i j = 0) :
    HasMatrixLimits l hn Row den e m
      (fun i j d z => (value i).coefficient F (κ j) (z : ℂ) ((d : ℂ) - 4) /
        denominator F₂ (z : ℂ) ((d : ℂ) - 4) 1 (w i))
      (fun j k d z => ev (z : ℂ) ((d : ℂ) - 4) (v k (κ j)) / ((d : ℂ) - 4) ^ s k) P U c M where
  prod i hi k := (products i hi k).genZ_tendsto hl h4 hF₂ h0 he (coeff_zero_ne_zero_of_check hF0) hT
    hκ (columns i hi) (hE i hi)
  denominator_ne i hi := by
    have h1 (k : Fin N) : U i ≠ 0 := fun h2 => by
      have h3 := (products i hi k).denominator_eq
      have h5 := coeff_zero_ne_zero_of_check hF0
      rw [h2, mul_zero, eq_comm] at h3
      exact mul_ne_zero (denominatorPoly_ne_zero h5 (products i hi k).integer_ne_zero _)
        (denominatorPoly_ne_zero h5 one_ne_zero _) h3
    exact h1 ⟨0, by omega⟩
  det_ne := det_ne
  factor_ne := factor_ne
  system := system
  coefficient := coefficient
  relation := relation

end

end QED.FourLoop.GroupV.Path

end
