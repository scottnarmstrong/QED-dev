/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadR1Elem
import QED.ThreeLoopD.SetDMastersI12RSecondTri
import QED.ThreeLoopD.SetDMastersI12RHighPt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Set (d), master `I₁₂`: beta reduction of the square in the `F₁` Mellin term

The variables `x=ur`, `u` give a triangle. At fixed `x`, the affine substitution
`u=x+(1-x)t` splits off the inner beta factor. Both integrals converge on the
negative regulator strip `-1 < Re ε < 0`.
-/

public section

open Set Filter MeasureTheory Complex

namespace QED.ThreeLoopD

/-- The order-independent square integral after the (z) rescaling in the (F₁) term. -/
@[expose] noncomputable def i12HSF1Square (ε : ℂ) (r u : ℝ) : ℂ :=
  (u : ℂ) ^ (-2 * ε) * ((1 - u : ℝ) : ℂ) ^ (2 : ℂ) *
    (r : ℂ) ^ (-ε) * ((1 - r : ℝ) : ℂ) ^ (-ε - 1) *
      ((1 - u * r : ℝ) : ℂ) ^ (2 * ε - 2)

private noncomputable def i12HSF1Tri (ε : ℂ) (x u : ℝ) : ℂ :=
  (x : ℂ) ^ (-ε) * ((u - x : ℝ) : ℂ) ^ (-ε - 1) *
    ((1 - u : ℝ) : ℂ) ^ (2 : ℂ) * ((1 - x : ℝ) : ℂ) ^ (2 * ε - 2)

private theorem i12HSF1Tri_point (ε : ℂ) {x t : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1 - x : ℝ) • i12HSF1Tri ε x (x + (1 - x) * t) =
      ((x : ℂ) ^ (-ε) * ((1 - x : ℝ) : ℂ) ^ ε) *
        ((t : ℂ) ^ (-ε - 1) * ((1 - t : ℝ) : ℂ) ^ (2 : ℂ)) := by
  have hx₁ := sub_pos.mpr hx.2
  have ht₁ := sub_pos.mpr ht.2
  unfold i12HSF1Tri
  rw [Complex.real_smul, show x + (1 - x) * t - x = (1 - x) * t by ring,
    show 1 - (x + (1 - x) * t) = (1 - x) * (1 - t) by ring]
  have hE : (((1 - x : ℝ) : ℂ)) = exp (Real.log (1 - x) : ℂ) := by
    rw [← ofReal_exp, Real.exp_log hx₁]
  conv_lhs => arg 1; rw [hE]
  rw [i12_cpow_lin hx.1, i12_cpow_lin (mul_pos hx₁ ht.1),
    i12_cpow_lin (mul_pos hx₁ ht₁), i12_cpow_lin hx₁, i12_cpow_lin hx₁,
    i12_cpow_lin ht.1, i12_cpow_lin ht₁]
  simp only [← exp_add]
  congr 1
  rw [Real.log_mul hx₁.ne' ht.1.ne', Real.log_mul hx₁.ne' ht₁.ne']
  push_cast
  ring

private theorem i12HSF1Tri_fibre {ε : ℂ} (h0 : ε.re < 0) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    let b := i12HSBeta (-ε) 3
    let C := (x : ℂ) ^ (-ε) * ((1 - x : ℝ) : ℂ) ^ ε
    IntegrableOn (i12HSF1Tri ε x) (Ioo x 1) ∧
    (∫ u in Ioo x 1, i12HSF1Tri ε x u) = C * b ∧
    (∫ u in Ioo x 1, ‖i12HSF1Tri ε x u‖) =
      ‖C‖ * (∫ t in Ioo (0 : ℝ) 1, ‖(t : ℂ) ^ (-ε - 1) * ((1 - t : ℝ) : ℂ) ^ (2 : ℂ)‖) := by
  dsimp only
  let f : ℝ → ℝ := fun t => x + (1 - x) * t
  let C := (x : ℂ) ^ (-ε) * ((1 - x : ℝ) : ℂ) ^ ε
  let g : ℝ → ℂ := fun t => (t : ℂ) ^ (-ε - 1) * ((1 - t : ℝ) : ℂ) ^ (2 : ℂ)
  have hx₁ := sub_pos.mpr hx.2
  have hm : StrictMono f := fun t v h => add_lt_add_right (mul_lt_mul_of_pos_left h hx₁) x
  have hf : Continuous f := by dsimp [f]; fun_prop
  have himg : f '' Ioo 0 1 = Ioo x 1 := by
    rw [hf.image_Ioo_of_strictMono hm]
    dsimp [f]
    rw [mul_zero, add_zero, mul_one]
    congr 1
    ring
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt f (1 - x) (Ioo 0 1) t := by
    intro t _
    exact (((hasDerivAt_id t).const_mul (1 - x)).const_add x
      |>.congr_deriv (by rw [mul_one])).hasDerivWithinAt
  have hp : EqOn (fun t => |1 - x| • i12HSF1Tri ε x (f t)) (fun t => C * g t) (Ioo 0 1) := by
    intro t ht
    dsimp only
    rw [abs_of_pos hx₁]
    exact i12HSF1Tri_point ε hx ht
  obtain ⟨hi, hv⟩ := i12HS_beta_sub_one (p := -ε) (q := 3)
    (by rw [neg_re]; linarith) (by norm_num)
  rw [show (3 : ℂ) - 1 = 2 by norm_num] at hi hv
  refine ⟨?_, ?_, ?_⟩
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd
      hm.injective.injOn]
    exact IntegrableOn.congr_fun (hi.const_mul C) hp.symm measurableSet_Ioo
  · rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hm.injective.injOn,
      setIntegral_congr_fun measurableSet_Ioo hp, integral_const_mul, hv]
  · have hn : EqOn (fun t => |1 - x| • ‖i12HSF1Tri ε x (f t)‖)
        (fun t => ‖C‖ * ‖g t‖) (Ioo 0 1) := by
      intro t ht
      have h := congrArg norm (hp ht)
      dsimp only at h ⊢
      simpa only [norm_smul, Real.norm_eq_abs, norm_mul, abs_abs, smul_eq_mul] using h
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hm.injective.injOn,
      setIntegral_congr_fun measurableSet_Ioo hn, integral_const_mul]

private theorem i12HSF1_triangle {ε : ℂ} (h0 : ε.re < 0) (h1 : -1 < ε.re) :
    IntegrableOn (fun p : ℝ × ℝ => i12HSF1Tri ε p.1 p.2) i12Tri ∧
    (∫ p in i12Tri, i12HSF1Tri ε p.1 p.2) =
      i12HSBeta (1 - ε) (1 + ε) * i12HSBeta (-ε) 3 := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let T : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let f : ℝ × ℝ → ℂ := fun p => i12HSF1Tri ε p.1 p.2
  let F : ℝ × ℝ → ℂ := T.indicator f
  let C : ℝ → ℂ := fun x => (x : ℂ) ^ (-ε) * ((1 - x : ℝ) : ℂ) ^ ε
  have hT : MeasurableSet T := measurableSet_lt measurable_fst measurable_snd
  have hm : Measurable F := by
    apply Measurable.indicator _ hT
    dsimp [f, i12HSF1Tri]
    fun_prop
  have hset : ∀ x ∈ Ioo (0 : ℝ) 1, Ioo (0 : ℝ) 1 ∩ Ioi x = Ioo x 1 := by
    intro x hx
    ext t
    simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hx.1.trans h.1, h.2⟩, h.1⟩⟩
  have hp : ∀ x : ℝ, (fun u => F (x, u)) = (Ioi x).indicator (i12HSF1Tri ε x) := by
    intro x
    funext u
    simp only [F, f, T, indicator_apply, mem_ofPred_eq, mem_Ioi]
  have hn : ∀ x ∈ Ioo (0 : ℝ) 1,
      (∫ u, ‖F (x, u)‖ ∂μ) = ‖C x‖ *
        (∫ t in Ioo (0 : ℝ) 1, ‖(t : ℂ) ^ (-ε - 1) * ((1 - t : ℝ) : ℂ) ^ (2 : ℂ)‖) := by
    intro x hx
    change (∫ u in Ioo (0 : ℝ) 1, ‖F (x, u)‖) = _
    simp_rw [congrFun (hp x), norm_indicator_eq_indicator_norm]
    rw [setIntegral_indicator measurableSet_Ioi, hset x hx]
    exact (i12HSF1Tri_fibre h0 hx).2.2
  have hcb : 0 < (1 - ε).re := by simp; linarith
  have hca : 0 < (1 + ε).re := by simp; linarith
  obtain ⟨hc, hcV⟩ := i12HS_beta_sub_one hcb hca
  rw [show (1 - ε) - 1 = -ε by ring, show (1 + ε) - 1 = ε by ring] at hc hcV
  have hi : Integrable F (μ.prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [hp, integrable_indicator_iff measurableSet_Ioi]
      change Integrable (i12HSF1Tri ε x) ((volume.restrict (Ioo 0 1)).restrict (Ioi x))
      rw [Measure.restrict_restrict measurableSet_Ioi, inter_comm, hset x hx]
      exact (i12HSF1Tri_fibre h0 hx).1
    · refine (hc.norm.mul_const
        (∫ t in Ioo (0 : ℝ) 1, ‖(t : ℂ) ^ (-ε - 1) * ((1 - t : ℝ) : ℂ) ^ (2 : ℂ)‖)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact (hn x hx).symm
  have he : (μ.prod μ).restrict T = volume.restrict i12Tri := by
    change ((volume.restrict (Ioo (0 : ℝ) 1)).prod
      (volume.restrict (Ioo (0 : ℝ) 1))).restrict T = _
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, Measure.restrict_restrict hT, inter_comm]
    rfl
  refine ⟨?_, ?_⟩
  · have h := (integrable_indicator_iff hT).1 hi
    change Integrable f ((μ.prod μ).restrict T) at h
    rw [he] at h
    exact h
  · rw [← he, ← integral_indicator hT, integral_prod F hi]
    have hpt : ∀ x ∈ Ioo (0 : ℝ) 1, (∫ u, F (x, u) ∂μ) = C x * i12HSBeta (-ε) 3 := by
      intro x hx
      rw [hp, integral_indicator measurableSet_Ioi]
      change (∫ u, i12HSF1Tri ε x u ∂((volume.restrict (Ioo 0 1)).restrict (Ioi x))) = _
      rw [Measure.restrict_restrict measurableSet_Ioi, inter_comm, hset x hx]
      exact (i12HSF1Tri_fibre h0 hx).2.1
    rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_mul_const, hcV]

private theorem i12HSF1_square_point (ε : ℂ) {r u : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (u : ℝ) • i12HSF1Tri ε (r * u) u = i12HSF1Square ε r u := by
  have hu₁ := sub_pos.mpr hu.2
  have hr₁ := sub_pos.mpr hr.2
  have hru : 0 < 1 - u * r := by
    linarith [(mul_lt_of_lt_one_right hu.1 hr.2).trans hu.2]
  have huE : (u : ℂ) = exp (Real.log u : ℂ) := by rw [← ofReal_exp, Real.exp_log hu.1]
  unfold i12HSF1Tri i12HSF1Square
  rw [Complex.real_smul, show u - r * u = u * (1 - r) by ring, mul_comm r u]
  conv_lhs => arg 1; rw [huE]
  rw [i12_cpow_lin (mul_pos hu.1 hr.1), i12_cpow_lin (mul_pos hu.1 hr₁),
    i12_cpow_lin hu₁, i12_cpow_lin hru, i12_cpow_lin hu.1, i12_cpow_lin hr.1,
    i12_cpow_lin hr₁]
  simp only [← exp_add]
  congr 1
  rw [Real.log_mul hu.1.ne' hr.1.ne', Real.log_mul hu.1.ne' hr₁.ne']
  push_cast
  ring

/-- The square left by the `F₁` Mellin substitution evaluates as a beta product. -/
theorem i12HSF1_square_integral {ε : ℂ} (h0 : ε.re < 0) (h1 : -1 < ε.re) :
    IntegrableOn (fun p : ℝ × ℝ => i12HSF1Square ε p.1 p.2) (Ioo 0 1 ×ˢ Ioo 0 1) ∧
    (∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, i12HSF1Square ε p.1 p.2) =
      i12HSBeta (1 - ε) (1 + ε) * i12HSBeta (-ε) 3 := by
  let s := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  have hM : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hs : MeasurableSet s := measurableSet_Ioo.prod measurableSet_Ioo
  have hd : ∀ z ∈ s, HasFDerivWithinAt i12TriMap (i12TriDeriv z) s z :=
    fun z _ => (hasFDerivAt_i12TriMap z).hasFDerivWithinAt
  have he : ∀ p ∈ s, |(i12TriDeriv p).det| •
      i12HSF1Tri ε (i12TriMap p).1 (i12TriMap p).2 = i12HSF1Square ε p.1 p.2 := by
    intro p hp
    rw [det_i12TriDeriv, abs_of_pos hp.2.1]
    exact i12HSF1_square_point ε hp.1 hp.2
  obtain ⟨hi, hv⟩ := i12HSF1_triangle h0 h1
  rw [← image_i12TriMap, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hd
    injOn_i12TriMap] at hi
  rw [← image_i12TriMap, integral_image_eq_integral_abs_det_fderiv_smul volume hs hd
    injOn_i12TriMap, setIntegral_congr_fun hs he] at hv
  exact ⟨IntegrableOn.congr_fun hi he hs, hv⟩

end QED.ThreeLoopD
