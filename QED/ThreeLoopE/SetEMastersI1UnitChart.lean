/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SecondPhoton
public import QED.Integration.ChengWu
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Single-coordinate projective chart for I₁

Normalize the positive orthant to the open simplex with the omitted
barycentric coordinate fixed to one. The Jacobian cancels the scale
of a homogeneous projective density.
-/

public section

open MeasureTheory Set Matrix
open QED.Integration.Feynman (simplexSet simplexPoint)
open QED.Integration.TwoLoop (simplexPoint_castSucc simplexPoint_last)
open QED.Integration.ChengWu (openSimplex mem_openSimplex simplexSet_ae_eq_openSimplex)
open scoped BigOperators

namespace QED.ThreeLoopE

/-- Positive coordinates after fixing one projective parameter to one. -/
@[expose] def i1PositiveOrthant (m : ℕ) : Set (Fin m → ℝ) := {w | ∀ i, 0 < w i}

/-- The domain of the fixed-coordinate chart is measurable. -/
theorem measurableSet_i1PositiveOrthant (m : ℕ) :
    MeasurableSet (i1PositiveOrthant m) := by
  unfold i1PositiveOrthant
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

private noncomputable def i1UnitForm (m : ℕ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin m, (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ)

private theorem i1UnitForm_apply {m : ℕ} (w : Fin m → ℝ) : i1UnitForm m w = ∑ i, w i := by
  simp [i1UnitForm]

private noncomputable def i1UnitScale {m : ℕ} (w : Fin m → ℝ) : ℝ := 1 + i1UnitForm m w

private noncomputable def i1UnitMap {m : ℕ} (w : Fin m → ℝ) : Fin m → ℝ := (i1UnitScale w)⁻¹ • w

private theorem i1UnitScale_pos {m : ℕ} {w : Fin m → ℝ} (hw : w ∈ i1PositiveOrthant m) :
    0 < i1UnitScale w := by
  rw [i1UnitScale, i1UnitForm_apply]
  have h : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => (hw i).le
  positivity

private theorem i1UnitMap_sum {m : ℕ} (w : Fin m → ℝ) (hw : w ∈ i1PositiveOrthant m) :
    1 - ∑ i, i1UnitMap w i = (i1UnitScale w)⁻¹ := by
  simp only [i1UnitMap, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have HS : ∑ i, w i = i1UnitScale w - 1 := by rw [i1UnitScale, i1UnitForm_apply]; ring
  rw [HS]
  field_simp [(i1UnitScale_pos hw).ne']
  ring

private theorem i1UnitMap_barycentric {m : ℕ} {w : Fin m → ℝ} (hw : w ∈ i1PositiveOrthant m) :
    simplexPoint (i1UnitMap w) = (i1UnitScale w)⁻¹ • Fin.snoc w (1 : ℝ) := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    simp only [simplexPoint_last, Fin.snoc_last, Pi.smul_apply, smul_eq_mul, mul_one]
    exact i1UnitMap_sum w hw
  | cast i =>
    simp only [simplexPoint_castSucc, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
    rfl

private theorem i1UnitMap_injOn (m : ℕ) : InjOn (@i1UnitMap m) (i1PositiveOrthant m) := by
  intro u hu v hv he
  have he' := congrArg (fun w : Fin m → ℝ => 1 - ∑ i, w i) he
  have H := (i1UnitMap_sum u hu).symm.trans (he'.trans (i1UnitMap_sum v hv))
  funext i
  have hi := congrFun he i
  simp only [i1UnitMap, Pi.smul_apply, smul_eq_mul] at hi
  rw [H] at hi
  exact mul_left_cancel₀ (inv_ne_zero (i1UnitScale_pos hv).ne') hi

private theorem i1UnitMap_image (m : ℕ) :
    (@i1UnitMap m) '' i1PositiveOrthant m = openSimplex m := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine mem_openSimplex.mpr ⟨fun i => mul_pos (inv_pos.mpr (i1UnitScale_pos hw)) (hw i), ?_⟩
    apply sub_pos.mp
    rw [i1UnitMap_sum w hw]
    exact inv_pos.mpr (i1UnitScale_pos hw)
  intro hx
  obtain ⟨hp, ht⟩ := mem_openSimplex.mp hx
  let c := 1 - ∑ i, x i
  have hc : 0 < c := sub_pos.mpr ht
  let w := c⁻¹ • x
  have hw : w ∈ i1PositiveOrthant m := fun i => mul_pos (inv_pos.mpr hc) (hp i)
  refine ⟨w, hw, ?_⟩
  have HS : i1UnitScale w = c⁻¹ := by
    rw [i1UnitScale, i1UnitForm_apply]
    simp only [w, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have h : ∑ i, x i = 1 - c := by simp [c]
    rw [h]
    field_simp [hc.ne']
    ring
  rw [i1UnitMap, HS, inv_inv]
  change c • (c⁻¹ • x) = x
  rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

private noncomputable def i1UnitDeriv {m : ℕ} (w : Fin m → ℝ) :
    (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  (i1UnitScale w)⁻¹ • ContinuousLinearMap.id ℝ (Fin m → ℝ) +
    (-((i1UnitScale w ^ 2)⁻¹) • i1UnitForm m).smulRight w

private theorem hasFDerivAt_i1UnitMap {m : ℕ} {w : Fin m → ℝ} (hw : w ∈ i1PositiveOrthant m) :
    HasFDerivAt i1UnitMap (i1UnitDeriv w) w := by
  have hS : HasFDerivAt i1UnitScale (i1UnitForm m) w :=
    ((i1UnitForm m).hasFDerivAt).const_add 1
  have hinv := (hasFDerivAt_inv (i1UnitScale_pos hw).ne').comp w hS
  refine (hinv.smul (hasFDerivAt_id w)).congr_fderiv ?_
  ext v i
  simp [i1UnitDeriv, mul_comm]

private theorem matrix_i1UnitDeriv {m : ℕ} (w : Fin m → ℝ) :
    LinearMap.toMatrix' (i1UnitDeriv w : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) =
      (i1UnitScale w)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) +
        replicateCol (Fin 1) w * replicateRow (Fin 1) (fun _ => -((i1UnitScale w ^ 2)⁻¹)) := by
  ext i k
  rw [LinearMap.toMatrix'_apply]
  simp only [ContinuousLinearMap.coe_coe]
  have Hv : i1UnitForm m (Pi.single k 1) = 1 := by simp [i1UnitForm_apply]
  simp [Matrix.mul_apply, Pi.single_apply, Matrix.one_apply, i1UnitDeriv, Hv]
  ring

private theorem det_i1UnitDeriv {m : ℕ} {w : Fin m → ℝ} (hw : w ∈ i1PositiveOrthant m) :
    (i1UnitDeriv w).det = (i1UnitScale w ^ (m+1))⁻¹ := by
  have hS := (i1UnitScale_pos hw).ne'
  let S := i1UnitScale w
  let v : Fin m → ℝ := fun _ => -(S^2)⁻¹
  have hℓ : ∑ i, w i = S - 1 := by simp [S, i1UnitScale, i1UnitForm_apply]
  have hdot : v ⬝ᵥ (S • w) = -(S⁻¹ * (S-1)) := by
    simp only [dotProduct, v, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Finset.mul_sum, hℓ]
    field_simp
  have hM : (S⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) +
    replicateCol (Fin 1) w * replicateRow (Fin 1) v) =
      S⁻¹ • (1 + replicateCol (Fin 1) (S • w) * replicateRow (Fin 1) v) := by
    ext i k
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, replicateCol_apply,
      replicateRow_apply, Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul]
    field_simp [show S ≠ 0 from hS]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', matrix_i1UnitDeriv, hM, Matrix.det_smul]
  have hdet : (1 + replicateCol (Fin 1) (S • w) * replicateRow (Fin 1) v).det =
      1 + v ⬝ᵥ (S • w) := by
    rw [det_one_add_mul_comm, Matrix.det_fin_one]
    simp [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, replicateCol_apply,
      replicateRow_apply, dotProduct]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hdet, hdot, Fintype.card_fin]
  change (S⁻¹)^m * (1 + -(S⁻¹*(S-1))) = (S^(m+1))⁻¹
  have hh : 1 + -(S⁻¹*(S-1)) = S⁻¹ := by
    field_simp [show S ≠ 0 from hS]
    ring
  rw [hh, ← pow_succ, inv_pow]

private theorem i1UnitJacobian_mul {m : ℕ} {F : (Fin (m+1) → ℝ) → ℝ}
    (hF : ∀ z, (∀ i, 0 < z i) → ∀ t : ℝ, 0 < t → F (t • z) = (t^(m+1))⁻¹ * F z)
    {w : Fin m → ℝ} (hw : w ∈ i1PositiveOrthant m) :
    |(i1UnitDeriv w).det| • F (simplexPoint (i1UnitMap w)) = F (Fin.snoc w 1) := by
  have hS := i1UnitScale_pos hw
  have hz (i : Fin (m+1)) : 0 < (Fin.snoc w (1 : ℝ) : Fin (m+1) → ℝ) i := by
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa only [Fin.snoc_castSucc] using hw i
  rw [det_i1UnitDeriv hw, abs_of_pos (by positivity), i1UnitMap_barycentric hw,
    hF _ hz _ (inv_pos.mpr hS), smul_eq_mul, inv_pow, inv_inv, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

/-- Integrating in the single-coordinate chart preserves both value and integrability. -/
theorem i1UnitChart_integral {m : ℕ} (j : Fin m) (F : (Fin (m+1) → ℝ) → ℝ)
    (hF : ∀ z, (∀ i, 0 < z i) → ∀ t : ℝ, 0 < t → F (t • z) = (t^(m+1))⁻¹ * F z)
    (hi : IntegrableOn (fun x => F (simplexPoint x)) (simplexSet m)) :
    IntegrableOn (fun w => F (Fin.snoc w 1)) (i1PositiveOrthant m) ∧
    (∫ x in simplexSet m, F (simplexPoint x)) =
      ∫ w in i1PositiveOrthant m, F (Fin.snoc w 1) := by
  have hOpen := simplexSet_ae_eq_openSimplex j
  have ht (w : Fin m → ℝ) (hw : w ∈ i1PositiveOrthant m) :
      HasFDerivWithinAt i1UnitMap (i1UnitDeriv w) (i1PositiveOrthant m) w :=
    (hasFDerivAt_i1UnitMap hw).hasFDerivWithinAt
  have hm := measurableSet_i1PositiveOrthant m
  have hw := i1UnitMap_injOn m
  rw [setIntegral_congr_set hOpen, ← i1UnitMap_image,
    integral_image_eq_integral_abs_det_fderiv_smul volume hm ht hw]
  rw [IntegrableOn, Measure.restrict_congr_set hOpen, ← IntegrableOn, ← i1UnitMap_image,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm ht hw] at hi
  exact ⟨hi.congr_fun (fun _ hz => i1UnitJacobian_mul hF hz) hm,
    setIntegral_congr_fun hm (fun _ hz => i1UnitJacobian_mul hF hz)⟩

end QED.ThreeLoopE
