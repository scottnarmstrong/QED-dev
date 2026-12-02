/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.ChengWu
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Cheng–Wu coordinates with a subset of lines

The affine section fixes the sum for an arbitrary collection of lines
that contains the last coordinate. The proof uses the projective map
and rank-one determinant from `QED/Integration/ChengWu.lean`.
-/

public section

open MeasureTheory Set Matrix

namespace QED.Integration.ChengWu

open QED.Integration.Feynman (simplexPoint)
open QED.Integration.TwoLoop (simplexPoint_castSucc simplexPoint_last)

variable {m : ℕ}

/-- Positive coordinates with the sum of the fixed-scale coordinates below one. -/
@[expose]
def subsetChengWuSet (T : Finset (Fin m)) : Set (Fin m → ℝ) :=
  {w | (∀ i, 0 < w i) ∧ (∑ i ∈ Tᶜ, w i) < 1}

/-- The linear form summing the coordinates outside the fixed-scale lines. -/
private noncomputable def subsetChengWuForm (T : Finset (Fin m)) : (Fin m → ℝ) →L[ℝ] ℝ :=
  ∑ i ∈ T, (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ)

private theorem subsetChengWuForm_apply (T : Finset (Fin m)) (w : Fin m → ℝ) :
    subsetChengWuForm T w = ∑ i ∈ T, w i := by
  simp [subsetChengWuForm]

/-- The scale of the projective map. -/
private noncomputable def subsetChengWuScale (T : Finset (Fin m)) (w : Fin m → ℝ) : ℝ :=
  1 + subsetChengWuForm T w

/-- The Cheng–Wu map `φ(w) = w / S(w)`. -/
private noncomputable def subsetChengWuMap (T : Finset (Fin m)) (w : Fin m → ℝ) : Fin m → ℝ :=
  (subsetChengWuScale T w)⁻¹ • w

private theorem isOpen_subsetChengWuSet (T : Finset (Fin m)) : IsOpen (subsetChengWuSet T) := by
  have h1 : IsOpen {w : Fin m → ℝ | ∀ i, 0 < w i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  exact h1.inter (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem measurableSet_subsetChengWuSet (T : Finset (Fin m)) : MeasurableSet (subsetChengWuSet T) :=
  (isOpen_subsetChengWuSet T).measurableSet

private theorem subsetChengWuScale_pos {T : Finset (Fin m)} {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) :
    0 < subsetChengWuScale T w := by
  rw [subsetChengWuScale, subsetChengWuForm_apply]
  exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => (hw i).le)

private theorem sum_eq_subsetChengWuScale (T : Finset (Fin m)) (w : Fin m → ℝ) :
    ∑ i, w i = subsetChengWuScale T w - 1 + ∑ i ∈ Tᶜ, w i := by
  rw [subsetChengWuScale, subsetChengWuForm_apply, ← Finset.sum_add_sum_compl T]
  ring

/-- The barycentric point at the image of the projective map. -/
private theorem simplexPoint_subsetChengWuMap {T : Finset (Fin m)} {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) :
    simplexPoint (subsetChengWuMap T w) =
      (subsetChengWuScale T w)⁻¹ • Fin.snoc w (1 - ∑ i ∈ Tᶜ, w i) := by
  have hS := (subsetChengWuScale_pos (T := T) hw).ne'
  funext k
  induction k using Fin.lastCases with
  | last =>
    rw [simplexPoint_last, Pi.smul_apply, Fin.snoc_last, smul_eq_mul]
    simp only [subsetChengWuMap, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    sum_eq_subsetChengWuScale T w]
    field_simp
    ring
  | cast i =>
    rw [simplexPoint_castSucc, Pi.smul_apply, Fin.snoc_castSucc]
    rfl

private theorem subsetChengWuMap_mem {T : Finset (Fin m)} {w : Fin m → ℝ}
    (hw : w ∈ subsetChengWuSet T) :
    subsetChengWuMap T w ∈ openSimplex m := by
  have hS := subsetChengWuScale_pos (T := T) hw.1
  rw [mem_openSimplex]
  refine ⟨fun i => ?_, ?_⟩
  · simp only [subsetChengWuMap, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hS) (hw.1 i)
  · simp only [subsetChengWuMap, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    sum_eq_subsetChengWuScale T w]
    rw [inv_mul_lt_iff₀ hS]
    linarith [hw.2]

/-- The projective map is onto the open simplex. -/
private theorem image_subsetChengWuMap (T : Finset (Fin m)) :
    subsetChengWuMap T '' subsetChengWuSet T = openSimplex m := by
  refine Set.Subset.antisymm (fun x ⟨w, hw, hx⟩ => hx ▸ subsetChengWuMap_mem hw) fun x hx => ?_
  rw [mem_openSimplex] at hx
  set s := (∑ i ∈ Tᶜ, x i) + (1 - ∑ i, x i) with hs_def
  have hs : 0 < s := by
    have H : 0 ≤ ∑ i ∈ Tᶜ, x i := Finset.sum_nonneg fun i _ => (hx.1 i).le
    linarith [hx.2]
  refine ⟨s⁻¹ • x, ⟨fun i => ?_, ?_⟩, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hs) (hx.1 i)
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, inv_mul_lt_iff₀ hs]
    linarith [hx.2]
  · have hS : subsetChengWuScale T (s⁻¹ • x) = s⁻¹ := by
      rw [subsetChengWuScale, subsetChengWuForm_apply]
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      field_simp
      rw [hs_def, ← Finset.sum_add_sum_compl T]
      ring
    rw [subsetChengWuMap, hS, inv_inv, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

/-- The projective map is injective on the affine section. -/
private theorem injOn_subsetChengWuMap (T : Finset (Fin m)) :
    InjOn (subsetChengWuMap T) (subsetChengWuSet T) := by
  intro w hw w' hw' h
  have hS := (subsetChengWuScale_pos (T := T) hw.1).ne'
  have hS' := (subsetChengWuScale_pos (T := T) hw'.1).ne'
  have hc (i : Fin m) :
      (subsetChengWuScale T w)⁻¹ * w i = (subsetChengWuScale T w')⁻¹ * w' i := by
    simpa [subsetChengWuMap] using congrFun h i
  have hsum : (subsetChengWuScale T w)⁻¹ * ∑ i, w i = (subsetChengWuScale T w')⁻¹ * ∑ i, w' i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hc i
  rw [sum_eq_subsetChengWuScale T w, sum_eq_subsetChengWuScale T w'] at hsum
  have hj : (subsetChengWuScale T w)⁻¹ * (∑ i ∈ Tᶜ, w i) =
      (subsetChengWuScale T w')⁻¹ * (∑ i ∈ Tᶜ, w' i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hc i
  have hSS : subsetChengWuScale T w = subsetChengWuScale T w' := by
    have e1 : (subsetChengWuScale T w)⁻¹ * (subsetChengWuScale T w - 1 + (∑ i ∈ Tᶜ, w i)) =
        1 - (subsetChengWuScale T w)⁻¹ + (subsetChengWuScale T w)⁻¹ * (∑ i ∈ Tᶜ, w i) := by
      field_simp
    have e2 : (subsetChengWuScale T w')⁻¹ * (subsetChengWuScale T w' - 1 + (∑ i ∈ Tᶜ, w' i)) =
        1 - (subsetChengWuScale T w')⁻¹ + (subsetChengWuScale T w')⁻¹ * (∑ i ∈ Tᶜ, w' i) := by
      field_simp
    rw [e1, e2, hj] at hsum
    have : (subsetChengWuScale T w)⁻¹ = (subsetChengWuScale T w')⁻¹ := by linarith
    exact inv_injective this
  funext i
  have := hc i
  rw [hSS] at this
  exact (mul_right_injective₀ (inv_ne_zero hS')) this

/-! ### The derivative and its determinant -/

/-- The derivative `S⁻¹ I - S⁻² w ⊗ ℓ` of the Cheng–Wu map. -/
private noncomputable def subsetChengWuDeriv (T : Finset (Fin m)) (w : Fin m → ℝ) :
    (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  (subsetChengWuScale T w)⁻¹ • ContinuousLinearMap.id ℝ (Fin m → ℝ) +
    (-((subsetChengWuScale T w ^ 2)⁻¹) • subsetChengWuForm T).smulRight w

private theorem hasFDerivAt_subsetChengWuMap {T : Finset (Fin m)} {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) :
    HasFDerivAt (subsetChengWuMap T) (subsetChengWuDeriv T w) w := by
  have hS : HasFDerivAt (subsetChengWuScale T) (subsetChengWuForm T) w :=
    ((subsetChengWuForm T).hasFDerivAt).const_add 1
  have hinv := (hasFDerivAt_inv (subsetChengWuScale_pos (T := T) hw).ne').comp w hS
  refine (hinv.smul (hasFDerivAt_id w)).congr_fderiv ?_
  ext v i
  simp [subsetChengWuDeriv, mul_comm]

private theorem toMatrix'_subsetChengWuDeriv (T : Finset (Fin m)) (w : Fin m → ℝ) :
    LinearMap.toMatrix' (subsetChengWuDeriv T w : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) =
      (subsetChengWuScale T w)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) +
        replicateCol (Fin 1) w * replicateRow (Fin 1)
          (fun k => -((subsetChengWuScale T w ^ 2)⁻¹) * subsetChengWuForm T (Pi.single k 1)) := by
  ext i k
  rw [LinearMap.toMatrix'_apply]
  simp only [subsetChengWuDeriv, ContinuousLinearMap.coe_coe]
  simp [Matrix.mul_apply, Pi.single_apply, Matrix.one_apply]
  ring

/-- **The Jacobian of the Cheng–Wu map**: `det φ'(w) = S(w)^{-(m+1)}`. -/
private theorem det_subsetChengWuDeriv {T : Finset (Fin m)} {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) :
    (subsetChengWuDeriv T w).det = (subsetChengWuScale T w ^ (m + 1))⁻¹ := by
  have hS := (subsetChengWuScale_pos (T := T) hw).ne'
  set S := subsetChengWuScale T w
  set v : Fin m → ℝ := fun k => -((S ^ 2)⁻¹) * subsetChengWuForm T (Pi.single k 1)
  have hdot : v ⬝ᵥ (S • w) = -(S⁻¹ * subsetChengWuForm T w) := by
    have : subsetChengWuForm T w = ∑ k, w k * subsetChengWuForm T (Pi.single k 1) := by
      conv_lhs => rw [show w = ∑ k, w k • Pi.single k (1 : ℝ) from by
        ext i; simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum, map_smul]
    rw [this, Finset.mul_sum, ← Finset.sum_neg_distrib]
    simp only [dotProduct, v, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  have hM :
      (S⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) + replicateCol (Fin 1) w * replicateRow (Fin 1) v) =
      S⁻¹ • (1 + replicateCol (Fin 1) (S • w) * replicateRow (Fin 1) v) := by
    ext i k
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, replicateCol_apply,
      replicateRow_apply, Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', toMatrix'_subsetChengWuDeriv, hM,
    Matrix.det_smul]
  have hdet : (1 + replicateCol (Fin 1) (S • w) * replicateRow (Fin 1) v).det =
      1 + v ⬝ᵥ (S • w) := by
    rw [det_one_add_mul_comm, Matrix.det_fin_one]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, replicateRow_apply,
      replicateCol_apply, dotProduct]
  rw [hdet, hdot, Fintype.card_fin]
  have hℓ : subsetChengWuForm T w = S - 1 := by simp only [S, subsetChengWuScale]; ring
  rw [hℓ]
  field_simp
  rw [one_div, inv_pow, pow_succ]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem abs_det_smul_subsetChengWu {T : Finset (Fin m)} {F : (Fin (m + 1) → ℝ) → E}
    (hF : ∀ z : Fin (m + 1) → ℝ, (∀ i, 0 < z i) → ∀ t : ℝ, 0 < t →
      F (t • z) = (t ^ (m + 1))⁻¹ • F z)
    {w : Fin m → ℝ} (hw : w ∈ subsetChengWuSet T) :
    |(subsetChengWuDeriv T w).det| • F (simplexPoint (subsetChengWuMap T w))
    = F (Fin.snoc w (1 - (∑ i ∈ Tᶜ, w i))) := by
  have hS := subsetChengWuScale_pos (T := T) hw.1
  have hz : ∀ i, 0 < (Fin.snoc w (1 - (∑ i ∈ Tᶜ, w i)) : Fin (m + 1) → ℝ) i := fun i => by
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; linarith [hw.2]
    | cast i => simp only [Fin.snoc_castSucc]; exact hw.1 i
  rw [det_subsetChengWuDeriv hw.1, simplexPoint_subsetChengWuMap hw.1, hF _ hz _ (inv_pos.mpr hS),
    smul_smul, abs_of_pos (by positivity), inv_pow, inv_inv, inv_mul_cancel₀ (by positivity),
    one_smul]

/-- Integrating a homogeneous function on the simplex agrees with integrating over the
section on which the selected barycentric coordinates sum to one. -/
theorem integral_openSimplex_subsetChengWu (T : Finset (Fin m)) (F : (Fin (m + 1) → ℝ) → E)
    (hF : ∀ z : Fin (m + 1) → ℝ, (∀ i, 0 < z i) → ∀ t : ℝ, 0 < t →
      F (t • z) = (t ^ (m + 1))⁻¹ • F z) :
    ∫ x in openSimplex m, F (simplexPoint x) =
      ∫ w in subsetChengWuSet T, F (Fin.snoc w (1 - ∑ i ∈ Tᶜ, w i)) := by
  rw [← image_subsetChengWuMap T,
    integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_subsetChengWuSet T)
      (fun _ hw => (hasFDerivAt_subsetChengWuMap hw.1).hasFDerivWithinAt)
      (injOn_subsetChengWuMap T)]
  exact setIntegral_congr_fun (measurableSet_subsetChengWuSet T) fun w hw =>
    abs_det_smul_subsetChengWu hF hw

end QED.Integration.ChengWu
