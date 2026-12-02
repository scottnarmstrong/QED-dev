/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.TwoLoopBridgeLPChange

/-!
# Bubble fraction and effective ray for the sunrise

The ray is the sum of the effective bubble coefficient and the
on-shell line. The first fraction splits the bubble pair and the second
gives the bubble's share of that ray.
-/

public section

open MeasureTheory Set Matrix

namespace QED.DimReg

/-- Domain in the order bubble fraction, effective fraction, and ray. -/
@[expose]
def d8SunriseDom : Set (Fin 3 → ℝ) :=
  {y | y 0 ∈ Ioo (0 : ℝ) 1 ∧ y 1 ∈ Ioo (0 : ℝ) 1 ∧ y 2 ∈ Ioi (0 : ℝ)}

theorem measurableSet_d8SunriseDom : MeasurableSet d8SunriseDom := by
  exact ((measurable_pi_apply 0) measurableSet_Ioo).inter
    (((measurable_pi_apply 1) measurableSet_Ioo).inter ((measurable_pi_apply 2) measurableSet_Ioi))

/-- The Schwinger parameters of the bubble pair and the on-shell line. -/
@[expose]
noncomputable def d8SunriseMap (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![y 2 * y 1 / (1 - y 0), y 2 * y 1 / y 0, y 2 * (1 - y 1)]

private noncomputable def d8SunriseInv (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let s := z 0 * z 1 / (z 0 + z 1)
  ![z 0 / (z 0 + z 1), s / (s + z 2), s + z 2]

private theorem d8SunriseMap_pos {y : Fin 3 → ℝ} (hy : y ∈ d8SunriseDom) :
    d8SunriseMap y ∈ posOrthant 3 := by
  have hx := hy.1.1
  have hx' := sub_pos.mpr hy.1.2
  have hu := hy.2.1.1
  have hu' := sub_pos.mpr hy.2.1.2
  have hr := hy.2.2
  apply mem_posOrthant.mpr
  intro i
  fin_cases i
  · exact div_pos (mul_pos hr hu) hx'
  · exact div_pos (mul_pos hr hu) hx
  · exact mul_pos hr hu'

private theorem d8SunriseInv_mem {z : Fin 3 → ℝ} (hz : z ∈ posOrthant 3) :
    d8SunriseInv z ∈ d8SunriseDom := by
  have h := mem_posOrthant.mp hz
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  let s := z 0 * z 1 / (z 0 + z 1)
  have hs : 0 < s := by dsimp [s]; positivity
  change (z 0 / (z 0 + z 1) ∈ Ioo 0 1) ∧ (s / (s + z 2) ∈ Ioo 0 1) ∧ 0 < s + z 2
  exact ⟨⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩,
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩, by positivity⟩

private theorem d8SunriseMap_inv {z : Fin 3 → ℝ} (hz : z ∈ posOrthant 3) :
    d8SunriseMap (d8SunriseInv z) = z := by
  have h := mem_posOrthant.mp hz
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  let s := z 0 * z 1 / (z 0 + z 1)
  have hs : 0 < s := by dsimp [s]; positivity
  have hsum : 0 < z 0 + z 1 := by positivity
  have href : 1 - z 0 / (z 0 + z 1) = z 1 / (z 0 + z 1) := by
    field_simp [hsum.ne']
    ring
  have hc : (s + z 2) * (s / (s + z 2)) = s := by field_simp [(add_pos hs h2).ne']
  funext i
  fin_cases i
  · change (s + z 2) * (s / (s + z 2)) / (1 - z 0 / (z 0 + z 1)) = z 0
    rw [hc, href]
    dsimp [s]
    field_simp [h1.ne', hsum.ne']
  · change (s + z 2) * (s / (s + z 2)) / (z 0 / (z 0 + z 1)) = z 1
    rw [hc]
    dsimp [s]
    field_simp [h0.ne', hsum.ne']
  · change (s + z 2) * (1 - s / (s + z 2)) = z 2
    field_simp [(add_pos hs h2).ne']
    ring

private theorem d8SunriseInv_map {y : Fin 3 → ℝ} (hy : y ∈ d8SunriseDom) :
    d8SunriseInv (d8SunriseMap y) = y := by
  let x := y 0
  let u := y 1
  let r := y 2
  let a := r * u / (1 - x)
  let b := r * u / x
  let z := r * (1 - u)
  have hx : 0 < x := hy.1.1
  have hx' : 0 < 1 - x := sub_pos.mpr hy.1.2
  have hu : 0 < u := hy.2.1.1
  have hr : 0 < r := hy.2.2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a + b = r * u / (x * (1 - x)) := by
    dsimp [a, b]
    field_simp [hx.ne', hx'.ne']
    ring
  have hs : a * b / (a + b) = r * u := by
    rw [hab]
    dsimp [a, b]
    field_simp [hx.ne', hx'.ne', hu.ne', hr.ne']
  have hsum : r * u + z = r := by dsimp [z]; ring
  funext i
  fin_cases i
  · change a / (a + b) = x
    rw [hab]
    dsimp [a]
    field_simp [hx.ne', hx'.ne', hu.ne', hr.ne']
  · change (a * b / (a + b)) / (a * b / (a + b) + z) = u
    rw [hs, hsum]
    field_simp [hr.ne']
  · change a * b / (a + b) + z = r
    rw [hs, hsum]

private theorem d8SunriseMap_inj : InjOn d8SunriseMap d8SunriseDom := by
  intro y hy z hz h
  rw [← d8SunriseInv_map hy, ← d8SunriseInv_map hz, h]

private theorem d8SunriseMap_image : d8SunriseMap '' d8SunriseDom = posOrthant 3 := by
  ext z
  exact ⟨fun ⟨_, hy, he⟩ => he ▸ d8SunriseMap_pos hy,
    fun hz => ⟨d8SunriseInv z, d8SunriseInv_mem hz, d8SunriseMap_inv hz⟩⟩

private noncomputable def d8SunriseMatrix (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let x := y 0
  let u := y 1
  let r := y 2
  !![r * u / (1 - x) ^ 2, r / (1 - x), u / (1 - x);
    -(r * u / x ^ 2), r / x, u / x;
    0, -r, 1 - u]

private noncomputable def d8SunriseDeriv (y : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (d8SunriseMatrix y))

private theorem d8Sunrise_hasFDerivAt {y : Fin 3 → ℝ} (hy : y ∈ d8SunriseDom) :
    HasFDerivAt d8SunriseMap (d8SunriseDeriv y) y := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) y
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) y
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) y
  have h01 : (1 - y 0) ≠ 0 := (sub_pos.mpr hy.1.2).ne'
  have h00 : y 0 ≠ 0 := hy.1.1.ne'
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · have H := (h2.mul h1).mul ((hasFDerivAt_inv h01).comp y (h0.const_sub 1))
    convert H using 1
    · funext q
      exact div_eq_mul_inv _ _
    · ext v
      norm_num [d8SunriseDeriv, d8SunriseMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        div_eq_mul_inv]
      ring
  · have H := (h2.mul h1).mul ((hasFDerivAt_inv h00).comp y h0)
    convert H using 1
    · funext q
      exact div_eq_mul_inv _ _
    · ext v
      norm_num [d8SunriseDeriv, d8SunriseMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        div_eq_mul_inv]
      ring
  · have H := h2.mul (h1.const_sub 1)
    convert H using 1
    · rfl
    · ext v
      norm_num [d8SunriseDeriv, d8SunriseMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem det_d8SunriseDeriv {y : Fin 3 → ℝ} (hy : y ∈ d8SunriseDom) :
    (d8SunriseDeriv y).det = y 2 ^ 2 * y 1 / (y 0 * (1 - y 0)) ^ 2 := by
  rw [d8SunriseDeriv, ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap,
    LinearMap.det_toLin', Matrix.det_fin_three]
  norm_num [d8SunriseMatrix]
  field_simp [hy.1.1.ne', (sub_pos.mpr hy.1.2).ne']
  ring

/-- The sunrise change of variables, including its positive Jacobian. -/
theorem d8_integral_sunrise_change (f : (Fin 3 → ℝ) → ℂ) :
    (∫ z in posOrthant 3, f z) =
      ∫ y in d8SunriseDom, (y 2 ^ 2 * y 1 / (y 0 * (1 - y 0)) ^ 2 : ℝ) • f (d8SunriseMap y) := by
  rw [← d8SunriseMap_image, integral_image_eq_integral_abs_det_fderiv_smul volume
    measurableSet_d8SunriseDom (fun _ hy => (d8Sunrise_hasFDerivAt hy).hasFDerivWithinAt)
    d8SunriseMap_inj]
  refine setIntegral_congr_fun measurableSet_d8SunriseDom fun y hy => ?_
  have h0 := hy.1.1
  have h0' := sub_pos.mpr hy.1.2
  have h1 := hy.2.1.1
  have h2 : 0 < y 2 := hy.2.2
  rw [det_d8SunriseDeriv hy, abs_of_pos (by positivity)]

/-- Integrability is preserved by the same sunrise change of variables. -/
theorem d8_integrableOn_sunrise_change (f : (Fin 3 → ℝ) → ℂ) :
    IntegrableOn f (posOrthant 3) ↔
      IntegrableOn
        (fun y => (y 2 ^ 2 * y 1 / (y 0 * (1 - y 0)) ^ 2 : ℝ) • f (d8SunriseMap y))
        d8SunriseDom := by
  rw [← d8SunriseMap_image, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    measurableSet_d8SunriseDom (fun _ hy => (d8Sunrise_hasFDerivAt hy).hasFDerivWithinAt)
    d8SunriseMap_inj]
  apply integrableOn_congr_fun _ measurableSet_d8SunriseDom
  intro y hy
  have h0 := hy.1.1
  have h0' := sub_pos.mpr hy.1.2
  have h1 := hy.2.1.1
  have h2 : 0 < y 2 := hy.2.2
  dsimp only
  rw [det_d8SunriseDeriv hy, abs_of_pos (by positivity)]

end QED.DimReg
