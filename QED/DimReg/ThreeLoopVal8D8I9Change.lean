/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8D8SunriseChange

/-!
# Schwinger coordinates for the massless and massive bubbles in I₉

The coordinates are the two bubble fractions, the share of the massive bubble,
the combined share of both bubbles, and the total scale.
-/

public section

open MeasureTheory Set Matrix

namespace QED.DimReg

/-- Domain in the order massive fraction, massless fraction, massive share, bubble share, scale. -/
@[expose]
def d8I9Dom : Set (Fin 5 → ℝ) :=
  {z | z 0 ∈ Ioo 0 1 ∧ z 1 ∈ Ioo 0 1 ∧ z 2 ∈ Ioo 0 1 ∧ z 3 ∈ Ioo 0 1 ∧ 0 < z 4}

theorem measurableSet_d8I9Dom : MeasurableSet d8I9Dom := by
  refine ((measurable_pi_apply 0) measurableSet_Ioo).inter
    (((measurable_pi_apply 1) measurableSet_Ioo).inter
      (((measurable_pi_apply 2) measurableSet_Ioo).inter
        (((measurable_pi_apply 3) measurableSet_Ioo).inter ?_)))
  exact (measurable_pi_apply 4) measurableSet_Ioi

/-- Convert the two bubble fractions and the joined scale to Schwinger parameters. -/
@[expose]
noncomputable def d8I9Map (z : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let u := z 4 * z 3 * z 2
  let v := z 4 * z 3 * (1 - z 2)
  ![u / (1 - z 0), u / z 0, v / (1 - z 1), v / z 1, z 4 * (1 - z 3)]

private noncomputable def d8I9Inv (z : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let u := z 0 * z 1 / (z 0 + z 1)
  let v := z 2 * z 3 / (z 2 + z 3)
  let r := u + v + z 4
  ![z 0 / (z 0 + z 1), z 2 / (z 2 + z 3), u / (u + v), (u + v) / r, r]

private theorem d8I9Map_pos {z : Fin 5 → ℝ} (hz : z ∈ d8I9Dom) :
    d8I9Map z ∈ posOrthant 5 := by
  obtain ⟨hx, hk, hy, hw, hr⟩ := hz
  have hx₀ := hx.1
  have hx₁ := sub_pos.mpr hx.2
  have hk₀ := hk.1
  have hk₁ := sub_pos.mpr hk.2
  have hy₀ := hy.1
  have hy₁ := sub_pos.mpr hy.2
  have hw₀ := hw.1
  have hw₁ := sub_pos.mpr hw.2
  apply mem_posOrthant.mpr
  intro i
  fin_cases i
  · exact div_pos (mul_pos (mul_pos hr hw₀) hy₀) hx₁
  · exact div_pos (mul_pos (mul_pos hr hw₀) hy₀) hx₀
  · exact div_pos (mul_pos (mul_pos hr hw₀) hy₁) hk₁
  · exact div_pos (mul_pos (mul_pos hr hw₀) hy₁) hk₀
  · exact mul_pos hr hw₁

private theorem i9Div_mem {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : a / (a + b) ∈ Ioo 0 1 :=
  ⟨div_pos ha (add_pos ha hb), (div_lt_one (add_pos ha hb)).mpr (by linarith)⟩

private theorem d8I9Inv_mem {z : Fin 5 → ℝ} (hz : z ∈ posOrthant 5) : d8I9Inv z ∈ d8I9Dom := by
  have h := mem_posOrthant.mp hz
  let u := z 0 * z 1 / (z 0 + z 1)
  let v := z 2 * z 3 / (z 2 + z 3)
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have h₄ := h 4
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  exact ⟨i9Div_mem h₀ h₁, i9Div_mem h₂ h₃, i9Div_mem hu hv,
    i9Div_mem (add_pos hu hv) h₄, add_pos (add_pos hu hv) h₄⟩

private theorem i9_div_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a * b / (a + b)) / (1 - a / (a + b)) = a ∧
    (a * b / (a + b)) / (a / (a + b)) = b := by
  have H : 1 - a / (a + b) = b / (a + b) := by
    field_simp [(add_pos ha hb).ne']
    ring
  rw [H]
  constructor <;> field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']

private theorem d8I9Map_inv {z : Fin 5 → ℝ} (hz : z ∈ posOrthant 5) : d8I9Map (d8I9Inv z) = z := by
  have h := mem_posOrthant.mp hz
  let u := z 0 * z 1 / (z 0 + z 1)
  let v := z 2 * z 3 / (z 2 + z 3)
  let r := u + v + z 4
  have hu : 0 < u := by dsimp [u]; exact div_pos (mul_pos (h 0) (h 1)) (add_pos (h 0) (h 1))
  have hv : 0 < v := by dsimp [v]; exact div_pos (mul_pos (h 2) (h 3)) (add_pos (h 2) (h 3))
  have hr : 0 < r := add_pos (add_pos hu hv) (h 4)
  have hu' : r * ((u + v) / r) * (u / (u + v)) = u := by
    field_simp [hr.ne', (add_pos hu hv).ne']
  have hv' : r * ((u + v) / r) * (1 - u / (u + v)) = v := by
    field_simp [hr.ne', (add_pos hu hv).ne']
    ring
  have hz' : r * (1 - (u + v) / r) = z 4 := by
    field_simp [hr.ne']
    dsimp [r]
    ring
  funext i
  fin_cases i
  · change (r * ((u + v) / r) * (u / (u + v))) / (1 - z 0 / (z 0 + z 1)) = z 0
    rw [hu']
    exact (i9_div_pair (h 0) (h 1)).1
  · change (r * ((u + v) / r) * (u / (u + v))) / (z 0 / (z 0 + z 1)) = z 1
    rw [hu']
    exact (i9_div_pair (h 0) (h 1)).2
  · change (r * ((u + v) / r) * (1 - u / (u + v))) / (1 - z 2 / (z 2 + z 3)) = z 2
    rw [hv']
    exact (i9_div_pair (h 2) (h 3)).1
  · change (r * ((u + v) / r) * (1 - u / (u + v))) / (z 2 / (z 2 + z 3)) = z 3
    rw [hv']
    exact (i9_div_pair (h 2) (h 3)).2
  · exact hz'

private theorem i9_rejoin {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo 0 1) :
    let b := a / (1 - x)
    let c := a / x
    b / (b + c) = x ∧ b * c / (b + c) = a := by
  dsimp only
  have hx' := sub_pos.mpr hx.2
  have h₀ := hx.1
  have H : a / (1 - x) + a / x = a / (x * (1 - x)) := by
    field_simp [h₀.ne', hx'.ne']
    ring
  rw [H]
  constructor <;> field_simp [h₀.ne', hx'.ne', ha.ne']

private theorem d8I9Inv_map {z : Fin 5 → ℝ} (hz : z ∈ d8I9Dom) : d8I9Inv (d8I9Map z) = z := by
  obtain ⟨hx, hk, hy, hw, hr⟩ := hz
  let u := z 4 * z 3 * z 2
  let v := z 4 * z 3 * (1 - z 2)
  let s := z 4 * (1 - z 3)
  have hu : 0 < u := mul_pos (mul_pos hr hw.1) hy.1
  have hv : 0 < v := mul_pos (mul_pos hr hw.1) (sub_pos.mpr hy.2)
  have huw : u + v = z 4 * z 3 := by dsimp [u, v]; ring
  have H : u + v + s = z 4 := by rw [huw]; dsimp [s]; ring
  have hA := i9_rejoin hu hx
  have hB := i9_rejoin hv hk
  let a := d8I9Map z
  change d8I9Inv a = z
  have hU : a 0 * a 1 / (a 0 + a 1) = u := hA.2
  have hV : a 2 * a 3 / (a 2 + a 3) = v := hB.2
  have hS : a 4 = s := rfl
  funext i
  fin_cases i
  · exact hA.1
  · exact hB.1
  · change (a 0 * a 1 / (a 0 + a 1)) /
      (a 0 * a 1 / (a 0 + a 1) + a 2 * a 3 / (a 2 + a 3)) = z 2
    rw [hU, hV, huw]
    dsimp [u]
    field_simp [hr.ne', hw.1.ne']
  · change (a 0 * a 1 / (a 0 + a 1) + a 2 * a 3 / (a 2 + a 3)) /
      (a 0 * a 1 / (a 0 + a 1) + a 2 * a 3 / (a 2 + a 3) + a 4) = z 3
    rw [hU, hV, hS, H, huw]
    field_simp [hr.ne']
  · change a 0 * a 1 / (a 0 + a 1) + a 2 * a 3 / (a 2 + a 3) + a 4 = z 4
    rw [hU, hV, hS, H]

private theorem d8I9Map_inj : InjOn d8I9Map d8I9Dom := by
  intro y hy z hz h
  rw [← d8I9Inv_map hy, ← d8I9Inv_map hz, h]

private theorem d8I9Map_image : d8I9Map '' d8I9Dom = posOrthant 5 := by
  ext z
  exact ⟨fun ⟨_, hy, he⟩ => he ▸ d8I9Map_pos hy,
    fun hz => ⟨d8I9Inv z, d8I9Inv_mem hz, d8I9Map_inv hz⟩⟩

private noncomputable def d8I9Matrix (z : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let x := z 0
  let k := z 1
  let y := z 2
  let w := z 3
  let r := z 4
  !![r*w*y/(1-x)^2, 0, r*w/(1-x), r*y/(1-x), w*y/(1-x);
    -(r*w*y/x^2), 0, r*w/x, r*y/x, w*y/x;
    0, r*w*(1-y)/(1-k)^2, -(r*w/(1-k)), r*(1-y)/(1-k), w*(1-y)/(1-k);
    0, -(r*w*(1-y)/k^2), -(r*w/k), r*(1-y)/k, w*(1-y)/k;
    0, 0, 0, -r, 1-w]

private noncomputable def d8I9Deriv (z : Fin 5 → ℝ) : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (d8I9Matrix z))

private theorem d8I9_hasFDerivAt {z : Fin 5 → ℝ} (hz : z ∈ d8I9Dom) :
    HasFDerivAt d8I9Map (d8I9Deriv z) z := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 5) z
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 5) z
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 5) z
  have h3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 5) z
  have h4 := hasFDerivAt_apply (𝕜 := ℝ) (4 : Fin 5) z
  have h0' := (sub_pos.mpr hz.1.2).ne'
  have h1' := (sub_pos.mpr hz.2.1.2).ne'
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · have H := ((h4.mul h3).mul h2).mul ((hasFDerivAt_inv h0').comp z (h0.const_sub 1))
    convert H using 1
    · funext q; exact div_eq_mul_inv _ _
    · ext v; norm_num [d8I9Deriv, d8I9Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        div_eq_mul_inv]; ring
  · have H := ((h4.mul h3).mul h2).mul ((hasFDerivAt_inv hz.1.1.ne').comp z h0)
    convert H using 1
    · funext q; exact div_eq_mul_inv _ _
    · ext v; norm_num [d8I9Deriv, d8I9Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        div_eq_mul_inv]; ring
  · have H := ((h4.mul h3).mul (h2.const_sub 1)).mul
      ((hasFDerivAt_inv h1').comp z (h1.const_sub 1))
    convert H using 1
    · funext q; exact div_eq_mul_inv _ _
    · ext v; norm_num [d8I9Deriv, d8I9Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        div_eq_mul_inv]; ring
  · have H := ((h4.mul h3).mul (h2.const_sub 1)).mul ((hasFDerivAt_inv hz.2.1.1.ne').comp z h1)
    convert H using 1
    · funext q; exact div_eq_mul_inv _ _
    · ext v; norm_num [d8I9Deriv, d8I9Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        div_eq_mul_inv]; ring
  · convert h4.mul (h3.const_sub 1) using 1
    · rfl
    · ext v; norm_num [d8I9Deriv, d8I9Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The positive Schwinger Jacobian for I₉. -/
@[expose]
noncomputable def d8I9Jac (z : Fin 5 → ℝ) : ℝ :=
  z 4 ^ 4 * z 3 ^ 3 * z 2 * (1 - z 2) / ((z 0 * (1 - z 0)) * (z 1 * (1 - z 1))) ^ 2

private theorem abs_det_d8I9Deriv {z : Fin 5 → ℝ} (hz : z ∈ d8I9Dom) :
    |(d8I9Deriv z).det| = d8I9Jac z := by
  obtain ⟨hx, hk, hy, hw, hr⟩ := hz
  have hx' := sub_pos.mpr hx.2
  have hk' := sub_pos.mpr hk.2
  have hy' := sub_pos.mpr hy.2
  have hx₀ := hx.1
  have hk₀ := hk.1
  have hy₀ := hy.1
  have hw₀ := hw.1
  have hj : 0 < d8I9Jac z := by unfold d8I9Jac; positivity
  have he : (d8I9Deriv z).det = -d8I9Jac z := by
    let b (u : ℝ) := ((1 - u) ^ 2)⁻¹ * u⁻¹ + (1 - u)⁻¹ * (u ^ 2)⁻¹
    have hb (u : ℝ) (hu : 0 < u) (hu' : 0 < 1 - u) :
        b u = ((u * (1 - u)) ^ 2)⁻¹ := by
      unfold b
      field_simp [hu.ne', hu'.ne']
      ring
    calc
      _ = -(z 4 ^ 4 * z 3 ^ 3 * z 2 * (1 - z 2)) * b (z 0) * b (z 1) := by
        rw [d8I9Deriv, ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap,
          LinearMap.det_toLin', Matrix.det_succ_row_zero]
        simp only [Fin.sum_univ_succ, Matrix.det_succ_row_zero]
        norm_num [d8I9Matrix, Matrix.submatrix, b, div_eq_mul_inv, Fin.succAbove,
          Fin.lt_def, Fin.castSucc, Fin.succ]
        ring
      _ = _ := by
        rw [hb _ hx₀ hx', hb _ hk₀ hk']
        simp only [d8I9Jac, div_eq_mul_inv, mul_pow, _root_.mul_inv_rev]
        ring
  rw [he, abs_neg, abs_of_pos hj]

/-- Transform an I₉ Schwinger integral and its absolute integrability. -/
theorem d8_i9_change (f : (Fin 5 → ℝ) → ℂ) :
    (IntegrableOn f (posOrthant 5) ↔
      IntegrableOn (fun z => d8I9Jac z • f (d8I9Map z)) d8I9Dom) ∧
    (∫ z in posOrthant 5, f z) = ∫ z in d8I9Dom, d8I9Jac z • f (d8I9Map z) := by
  have h : ∀ z ∈ d8I9Dom, HasFDerivWithinAt d8I9Map (d8I9Deriv z) d8I9Dom z :=
    fun _ hz => (d8I9_hasFDerivAt hz).hasFDerivWithinAt
  have hj (z : Fin 5 → ℝ) (hz : z ∈ d8I9Dom) :
      |(d8I9Deriv z).det| • f (d8I9Map z) = d8I9Jac z • f (d8I9Map z) := by
    rw [abs_det_d8I9Deriv hz]
  constructor
  · rw [← d8I9Map_image, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      measurableSet_d8I9Dom h d8I9Map_inj]
    exact integrableOn_congr_fun hj measurableSet_d8I9Dom
  · rw [← d8I9Map_image, integral_image_eq_integral_abs_det_fderiv_smul volume
      measurableSet_d8I9Dom h d8I9Map_inj]
    exact setIntegral_congr_fun measurableSet_d8I9Dom hj

end QED.DimReg
