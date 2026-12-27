/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerMoment
import QED.Integration.EnergyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Group IV(d): the loop momentum integral with a complex constant in the denominator

`ring_moment_slit` extends `ring_moment` from positive constants `D, D'` in the denominators to the
plane without the negative axis, with the principal branch of the logarithm. Both sides are
holomorphic in `D`, and they agree for `D > 0`. The numbers `M² - i ε` of the prescription are in
this domain.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set Filter Topology Metric
open QED.TotalProof.Lbl

namespace QED.FourLoop.InnerLight

/-- The value of one word for a complex constant in the denominator, up to a constant which cancels
in differences. -/
noncomputable def slitValue (H c : Fin 4 → Spin) (D : ℂ) : ℂ :=
  ringWord H c / D ^ 2 + ringWord₂ H c / (2 * D) - Complex.log D / 4 * ringWord₄ H

theorem slitValue_ofReal (H c : Fin 4 → Spin) {D : ℝ} (hD : 0 < D) :
    slitValue H c D = ringValue H c D := by
  rw [slitValue, ringValue, ofReal_log hD.le]

/-- The inverse fourth powers of two complex numbers with a lower bound. -/
theorem norm_inv_four_sub {a b : ℂ} {e : ℝ} (he : 0 < e) (ha : e ≤ ‖a‖) (hb : e ≤ ‖b‖) :
    ‖(a ^ 4)⁻¹ - (b ^ 4)⁻¹‖ ≤ 4 * ‖a - b‖ / e ^ 5 := by
  have ha0 : a ≠ 0 := norm_pos_iff.mp (he.trans_le ha)
  have hb0 : b ≠ 0 := norm_pos_iff.mp (he.trans_le hb)
  have h1 : ‖a⁻¹‖ ≤ e⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ he ha
  have h2 : ‖b⁻¹‖ ≤ e⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ he hb
  have e1 : (a ^ 4)⁻¹ - (b ^ 4)⁻¹ = -(a - b) * (a⁻¹ * b⁻¹) *
      (a⁻¹ ^ 3 + a⁻¹ ^ 2 * b⁻¹ + a⁻¹ * b⁻¹ ^ 2 + b⁻¹ ^ 3) := by
    field_simp
    ring
  have h3 : ‖a⁻¹ ^ 3 + a⁻¹ ^ 2 * b⁻¹ + a⁻¹ * b⁻¹ ^ 2 + b⁻¹ ^ 3‖ ≤
      e⁻¹ ^ 3 + e⁻¹ ^ 2 * e⁻¹ + e⁻¹ * e⁻¹ ^ 2 + e⁻¹ ^ 3 := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    all_goals simp only [norm_mul, norm_pow]
    all_goals gcongr
  rw [e1, norm_mul, norm_mul, norm_mul, norm_neg]
  calc _ ≤ ‖a - b‖ * (e⁻¹ * e⁻¹) * (e⁻¹ ^ 3 + e⁻¹ ^ 2 * e⁻¹ + e⁻¹ * e⁻¹ ^ 2 + e⁻¹ ^ 3) := by gcongr
    _ = _ := by field_simp; norm_num

/-- Near a point of the plane without the negative axis the denominators have a common lower
bound. -/
theorem slit_low {D : ℂ} (hD : D ∈ slitPlane) : ∃ δ > 0, ∃ c > 0, ∀ z ∈ ball D δ,
    ∀ L : Fin 4 → ℝ, c * (1 + ‖L‖) ^ 2 ≤ ‖(sqE L : ℂ) + z‖ := by
  obtain ⟨δ, hδ, c, hc, h⟩ := QED.Integration.exists_lower_bound_add_of_mem_slitPlane hD
  refine ⟨δ, hδ, c / 2, by positivity, fun z hz L => ?_⟩
  have h0 : 0 ≤ sqE L := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans ?_ (h z hz _ h0)
  have h1 := lblLoop_norm_sq_le L
  have h2 : (1 + ‖L‖) ^ 2 ≤ 2 * (1 + sqE L) := by nlinarith [sq_nonneg (1 - ‖L‖)]
  calc _ ≤ c / 2 * (2 * (1 + sqE L)) := by gcongr
    _ = _ := by ring

/-- The majorant of all integrands of this file. -/
theorem integrable_six (K : ℝ) : Integrable fun L : Fin 4 → ℝ => K * ((1 + ‖L‖) ^ 6)⁻¹ := by
  have h : Integrable (fun L : Fin 4 → ℝ => K * (1 + ‖L‖) ^ (-(6 : ℝ))) :=
    (integrable_one_add_norm (by simp; norm_num)).const_mul _
  refine h.congr (.of_forall fun L => ?_)
  have hp : 0 < 1 + ‖L‖ := by positivity
  simp only
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp.le, Real.rpow_natCast]

section Continuation

variable (H c : Fin 4 → Spin)

/-- The word of four propagators with the loop momentum `L`. -/
private noncomputable def num (L : Fin 4 → ℝ) : ℂ := ringWord H fun i => c i - slashE (castE L)

private noncomputable def den (D : ℂ) (L : Fin 4 → ℝ) : ℂ := (((sqE L : ℂ) + D) ^ 4)⁻¹

private noncomputable def drop (D : ℂ) (L : Fin 4 → ℝ) : ℂ := num H c L * (den D L - den 1 L)

private theorem continuous_den {D : ℂ} (h : ∀ L : Fin 4 → ℝ, (sqE L : ℂ) + D ≠ 0) (n : ℕ) :
    Continuous fun L : Fin 4 → ℝ => (((sqE L : ℂ) + D) ^ n)⁻¹ :=
  ((((continuous_ofReal.comp lblLoop_continuous_sqE).add continuous_const).pow n).inv₀
    fun L => pow_ne_zero n (h L))

private theorem ne_of_low {a : ℝ} (ha : 0 < a) {D : ℂ}
    (h : ∀ L : Fin 4 → ℝ, a * (1 + ‖L‖) ^ 2 ≤ ‖(sqE L : ℂ) + D‖) (L : Fin 4 → ℝ) :
    (sqE L : ℂ) + D ≠ 0 :=
  norm_pos_iff.mp ((by positivity : 0 < a * (1 + ‖L‖) ^ 2).trans_le (h L))

private theorem drop_integrable {D : ℂ} (hD : D ∈ slitPlane) : Integrable (drop H c D) := by
  obtain ⟨hφ, C, hC, hb⟩ := growth_ring H c
  obtain ⟨δ, hδ, a, ha, l⟩ := slit_low hD
  obtain ⟨δ', hδ', a', ha', l'⟩ := slit_low one_mem_slitPlane
  have l1 := l D (mem_ball_self hδ)
  have l2 := l' 1 (mem_ball_self hδ')
  set e := min a a'
  have he : 0 < e := lt_min ha ha'
  refine (integrable_six (C * (4 * ‖D - 1‖ / e ^ 5))).mono' ?_ (.of_forall fun L => ?_)
  · exact (hφ.mul ((continuous_den (ne_of_low ha l1) 4).sub
      (continuous_den (ne_of_low ha' l2) 4))).aestronglyMeasurable
  · have hp : 0 < 1 + ‖L‖ := by positivity
    have h1 := norm_inv_four_sub (a := (sqE L : ℂ) + D) (b := (sqE L : ℂ) + 1)
      (e := e * (1 + ‖L‖) ^ 2) (by positivity)
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (l1 L))
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (l2 L))
    rw [add_sub_add_left_eq_sub] at h1
    calc ‖drop H c D L‖ ≤ C * (1 + ‖L‖) ^ 4 * (4 * ‖D - 1‖ / (e * (1 + ‖L‖) ^ 2) ^ 5) := by
          rw [drop, norm_mul]
          exact mul_le_mul (hb L) h1 (norm_nonneg _) (by positivity)
      _ = _ := by field_simp

private theorem drop_differentiable :
    DifferentiableOn ℂ (fun D => ∫ L, drop H c D L) slitPlane := by
  intro D hD
  obtain ⟨hφ, C, hC, hb⟩ := growth_ring H c
  obtain ⟨δ, hδ, a, ha, l⟩ := slit_low hD
  have hlow (z : ℂ) (hz : z ∈ ball D δ) := l z hz
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume)
    (F := drop H c) (x₀ := D) (F' := fun z L => num H c L * (-4 * (((sqE L : ℂ) + z) ^ 5)⁻¹))
    (bound := fun L => C * (4 / a ^ 5) * ((1 + ‖L‖) ^ 6)⁻¹) (ball_mem_nhds D hδ) ?_
    (drop_integrable H c hD) ?_ ?_ (integrable_six _) ?_
  · exact h.2.differentiableAt.differentiableWithinAt
  · filter_upwards [isOpen_slitPlane.mem_nhds hD] with z hz
      using (drop_integrable H c hz).aestronglyMeasurable
  · exact (hφ.mul (continuous_const.mul
      (continuous_den (ne_of_low ha (hlow D (mem_ball_self hδ))) 5))).aestronglyMeasurable
  · refine .of_forall fun L z hz => ?_
    have hp : 0 < 1 + ‖L‖ := by positivity
    have h1 : ‖(((sqE L : ℂ) + z) ^ 5)⁻¹‖ ≤ ((a * (1 + ‖L‖) ^ 2) ^ 5)⁻¹ := by
      rw [norm_inv, norm_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (hlow z hz L) 5)
    calc ‖num H c L * (-4 * (((sqE L : ℂ) + z) ^ 5)⁻¹)‖ ≤
          C * (1 + ‖L‖) ^ 4 * (4 * ((a * (1 + ‖L‖) ^ 2) ^ 5)⁻¹) := by
          rw [norm_mul, norm_mul]
          refine mul_le_mul (hb L) ?_ (by positivity) (by positivity)
          norm_num
          simpa using h1
      _ = _ := by field_simp
  · refine .of_forall fun L z hz => ?_
    have h0 := ne_of_low ha (hlow z hz) L
    have h1 := (((hasDerivAt_id z).const_add (sqE L : ℂ)).fun_pow 4).fun_inv (pow_ne_zero 4 h0)
    refine ((h1.sub_const (den 1 L)).const_mul (num H c L)).congr_deriv ?_
    simp only [id]
    field_simp
    push_cast
    ring

private theorem value_differentiable : DifferentiableOn ℂ
    (fun D => (Real.pi : ℂ) ^ 2 / 6 * (slitValue H c D - slitValue H c 1)) slitPlane := by
  intro D hD
  have h0 : D ≠ 0 := slitPlane_ne_zero hD
  have h : DifferentiableAt ℂ (slitValue H c) D := by
    have h1 : DifferentiableAt ℂ (fun z : ℂ => ringWord H c / z ^ 2) D := by
      fun_prop (disch := simp [h0])
    have h2 : DifferentiableAt ℂ (fun z : ℂ => ringWord₂ H c / (2 * z)) D := by
      fun_prop (disch := simp [h0])
    exact (h1.add h2).sub (((Complex.differentiableAt_log hD).div_const 4).mul_const _)
  exact ((h.sub_const _).const_mul _).differentiableWithinAt

private theorem drop_value {D : ℂ} (hD : D ∈ slitPlane) :
    ∫ L, drop H c D L = (Real.pi : ℂ) ^ 2 / 6 * (slitValue H c D - slitValue H c 1) := by
  have hpre : IsPreconnected slitPlane :=
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
  have hreal (a : ℝ) (ha : 0 < a) : ∫ L, drop H c a L =
      (Real.pi : ℂ) ^ 2 / 6 * (slitValue H c a - slitValue H c 1) := by
    have h := (ring_drop H c ha one_pos).2
    have h1 := slitValue_ofReal H c one_pos
    rw [ofReal_one] at h1
    rw [slitValue_ofReal H c ha, h1]
    have e : (fun L : Fin 4 → ℝ => ringWord H (fun i => c i - slashE (castE L)) *
        ((((sqE L + a) ^ 4 : ℝ) : ℂ)⁻¹ - (((sqE L + 1) ^ 4 : ℝ) : ℂ)⁻¹)) = drop H c a := by
      funext L
      simp only [drop, num, den]
      push_cast
      rfl
    rw [e] at h
    linear_combination h / 6
  have hlim : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 1) (𝓝[≠] ((1 : ℝ) : ℂ)) :=
    continuous_ofReal.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      fun t ht => ofReal_injective.ne ht
  rw [ofReal_one] at hlim
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 1, 0 < t :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds one_pos)
  have ha := (drop_differentiable H c).analyticOnNhd isOpen_slitPlane
  exact ha.eqOn_of_preconnected_of_frequently_eq
    ((value_differentiable H c).analyticOnNhd isOpen_slitPlane) hpre one_mem_slitPlane
      (hlim.frequently (hev.mono fun t ht => hreal t ht).frequently) hD

end Continuation

/-- **The loop momentum integral of four propagators** with complex constants in the denominators,
as a difference of two terms. -/
theorem ring_moment_slit (H c c' : Fin 4 → Spin) {D D' : ℂ} (hD : D ∈ slitPlane)
    (hD' : D' ∈ slitPlane) :
    Integrable (fun L : Fin 4 → ℝ =>
        ringWord H (fun i => c i - slashE (castE L)) * (((sqE L : ℂ) + D) ^ 4)⁻¹ -
          ringWord H (fun i => c' i - slashE (castE L)) * (((sqE L : ℂ) + D') ^ 4)⁻¹) ∧
      6 * ∫ L : Fin 4 → ℝ,
          (ringWord H (fun i => c i - slashE (castE L)) * (((sqE L : ℂ) + D) ^ 4)⁻¹ -
            ringWord H (fun i => c' i - slashE (castE L)) * (((sqE L : ℂ) + D') ^ 4)⁻¹) =
        (Real.pi : ℂ) ^ 2 * (slitValue H c D - slitValue H c' D') := by
  obtain ⟨i0, v0⟩ := ring_moment H c c' one_pos one_pos
  have i1 := drop_integrable H c hD
  have i2 := drop_integrable H c' hD'
  have e : (fun L : Fin 4 → ℝ =>
      ringWord H (fun i => c i - slashE (castE L)) * (((sqE L : ℂ) + D) ^ 4)⁻¹ -
        ringWord H (fun i => c' i - slashE (castE L)) * (((sqE L : ℂ) + D') ^ 4)⁻¹) = fun L =>
      drop H c D L - drop H c' D' L +
        (ringWord H (fun i => c i - slashE (castE L)) * (((sqE L + 1) ^ 4 : ℝ) : ℂ)⁻¹ -
          ringWord H (fun i => c' i - slashE (castE L)) * (((sqE L + 1) ^ 4 : ℝ) : ℂ)⁻¹) := by
    funext L
    simp only [drop, num, den]
    push_cast
    ring
  have i3 : Integrable fun L => drop H c D L - drop H c' D' L := i1.sub i2
  rw [e, integral_add i3 i0, integral_sub i1 i2, drop_value H c hD, drop_value H c' hD']
  refine ⟨i3.add i0, ?_⟩
  have h1 := slitValue_ofReal H c one_pos
  have h2 := slitValue_ofReal H c' one_pos
  rw [ofReal_one] at h1 h2
  rw [mul_add, v0, ← h1, ← h2]
  ring

end QED.FourLoop.InnerLight

end
