/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadF1Square
public import QED.ThreeLoopD.SetDMastersI12RHighSBadR1Fubini
import QED.ThreeLoopD.SetDMastersI12RHighPt
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Set (d), master `I₁₂`: Mellin integral of the exact `U` kernel

The change `z=u(1-r)/(1-u)^2` connects the curved (U) region to the square in
`QED/ThreeLoopD/SetDMastersI12RHighSBadF1Square.lean`. Its norm integral also
transfers, so the subsequent reversal of integration order is absolute.
-/

public section

open Set Filter MeasureTheory Complex

namespace QED.ThreeLoopD

private noncomputable def i12HSF1Raw (ε : ℂ) (z u : ℝ) : ℂ :=
  (z : ℂ) ^ (-ε - 1) * i12HSURaw ε z u

private theorem i12HSF1_raw_point (ε : ℂ) {u r : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    (u / (1 - u) ^ 2 : ℝ) • i12HSF1Raw ε ((u / (1 - u) ^ 2) * (1 - r)) u =
      i12HSF1Square ε r u := by
  let c := u / (1 - u) ^ 2
  let z := c * (1 - r)
  have hu₁ := sub_pos.mpr hu.2
  have hr₁ := sub_pos.mpr hr.2
  have hc : 0 < c := div_pos hu.1 (sq_pos_of_pos hu₁)
  have hz : 0 < z := mul_pos hc hr₁
  have hP : 0 < 1 - u * r := by
    linarith [(mul_lt_of_lt_one_right hu.1 hr.2).trans hu.2]
  have hA : 1 + z * (1 - u) = (1 - u * r) / (1 - u) := by
    dsimp [z, c]
    field_simp [hu₁.ne']
    ring
  have hB : u - z * (1 - u) ^ 2 = u * r := by
    dsimp [z, c]
    field_simp [hu₁.ne']
    ring
  have hcE : (c : ℂ) = exp (Real.log c : ℂ) := by
    rw [← ofReal_exp, Real.exp_log hc]
  change (c : ℝ) • i12HSF1Raw ε z u = _
  unfold i12HSF1Raw i12HSURaw i12HSF1Square
  rw [Complex.real_smul, hA, hB]
  conv_lhs => arg 1; rw [hcE]
  rw [i12_cpow_lin hz, i12_cpow_lin (div_pos hP hu₁), i12_cpow_lin (mul_pos hu.1 hr.1),
    i12_cpow_lin hu.1, i12_cpow_lin hu₁, i12_cpow_lin hr.1, i12_cpow_lin hr₁,
    i12_cpow_lin hP]
  simp only [← exp_add]
  congr 1
  dsimp [z]
  rw [Real.log_mul hc.ne' hr₁.ne', Real.log_div hP.ne' hu₁.ne',
    Real.log_mul hu.1.ne' hr.1.ne']
  dsimp [c]
  rw [Real.log_div hu.1.ne' (pow_ne_zero _ hu₁.ne'), Real.log_pow]
  push_cast
  ring

private theorem i12HSF1_raw_fibre (ε : ℂ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hi : IntegrableOn (fun r => i12HSF1Square ε r u) (Ioo 0 1)) :
    let I := Ioo (0 : ℝ) (u / (1 - u) ^ 2)
    IntegrableOn (fun z => i12HSF1Raw ε z u) I ∧
    (∫ z in I, i12HSF1Raw ε z u) = (∫ r in Ioo (0 : ℝ) 1, i12HSF1Square ε r u) ∧
    (∫ z in I, ‖i12HSF1Raw ε z u‖) = (∫ r in Ioo (0 : ℝ) 1, ‖i12HSF1Square ε r u‖) := by
  dsimp only
  let c := u / (1 - u) ^ 2
  let f : ℝ → ℝ := fun r => c * (1 - r)
  have hc : 0 < c := div_pos hu.1 (sq_pos_of_pos (sub_pos.mpr hu.2))
  have hm : StrictAnti f := fun _ _ h => mul_lt_mul_of_pos_left (sub_lt_sub_left h _) hc
  have hfc : Continuous f := by dsimp [f]; fun_prop
  have himg : f '' Ioo 0 1 = Ioo 0 c := by
    rw [hfc.continuousOn.image_Ioo_of_strictAntiOn zero_le_one (hm.strictAntiOn _)]
    simp only [f, sub_self, mul_zero, sub_zero, mul_one]
  have hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt f (-c) (Ioo 0 1) r := by
    intro r _
    exact (((hasDerivAt_id r).const_sub 1).const_mul c
      |>.congr_deriv (by rw [mul_neg, mul_one])).hasDerivWithinAt
  have he : EqOn (fun r => |-c| • i12HSF1Raw ε (f r) u) (fun r => i12HSF1Square ε r u)
      (Ioo 0 1) := by
    intro r hr
    dsimp only
    rw [abs_neg, abs_of_pos hc]
    exact i12HSF1_raw_point ε hu hr
  change IntegrableOn (fun z => i12HSF1Raw ε z u) (Ioo 0 c) ∧
    (∫ z in Ioo (0 : ℝ) c, i12HSF1Raw ε z u) = (∫ r in Ioo (0 : ℝ) 1, i12HSF1Square ε r u) ∧
    (∫ z in Ioo (0 : ℝ) c, ‖i12HSF1Raw ε z u‖) =
      (∫ r in Ioo (0 : ℝ) 1, ‖i12HSF1Square ε r u‖)
  refine ⟨?_, ?_, ?_⟩
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd
      hm.injective.injOn]
    exact hi.congr_fun he.symm measurableSet_Ioo
  · rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hm.injective.injOn]
    exact setIntegral_congr_fun measurableSet_Ioo he
  · rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hm.injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have h := congrArg norm (he hr)
    dsimp only at h ⊢
    simpa only [norm_smul, Real.norm_eq_abs, abs_abs, smul_eq_mul] using h

/-- The absolutely convergent Mellin integral of `U` on the negative regulator strip. -/
theorem i12HSF1_raw_mellin {ε : ℂ} (h0 : ε.re < 0) (h1 : -1 < ε.re) :
    IntegrableOn (fun z : ℝ => (z : ℂ) ^ (-ε - 1) * i12HSUParam ε (i12HSWofZ z)) (Ioi 0) ∧
    (∫ z in Ioi (0 : ℝ), (z : ℂ) ^ (-ε - 1) * i12HSUParam ε (i12HSWofZ z)) =
      i12HSBeta (1 - ε) (1 + ε) * i12HSBeta (-ε) 3 := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℝ × ℝ → ℂ := fun p => i12HSF1Square ε p.1 p.2
  let S : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (0 : ℝ) (p.2 / (1 - p.2) ^ 2)}
  let G : ℝ × ℝ → ℂ := S.indicator fun p => i12HSF1Raw ε p.1 p.2
  obtain ⟨hFi, hFb⟩ := i12HSF1_square_integral h0 h1
  have hF : Integrable F (μ.prod μ) := by
    change Integrable F ((volume.restrict (Ioo (0 : ℝ) 1)).prod
      (volume.restrict (Ioo (0 : ℝ) 1)))
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hFi
  have hS : MeasurableSet S := by
    change MeasurableSet ({p : ℝ × ℝ | 0 < p.1} ∩ {p : ℝ × ℝ | p.1 < p.2 / (1 - p.2) ^ 2})
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst (by fun_prop))
  have hm : Measurable G := by
    apply Measurable.indicator _ hS
    unfold i12HSF1Raw i12HSURaw
    fun_prop
  have hGu : ∀ u : ℝ, (fun z => G (z, u)) =
      (Ioo (0 : ℝ) (u / (1 - u) ^ 2)).indicator (fun z => i12HSF1Raw ε z u) := by
    intro u
    funext z
    simp only [G, S, indicator_apply, mem_ofPred_eq]
  have hae : ∀ᵐ u ∂μ, u ∈ Ioo (0 : ℝ) 1 ∧ Integrable (fun r => F (r, u)) μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hF.prod_left_ae] with u hu hi
    exact ⟨hu, hi⟩
  have hG : Integrable G (volume.prod μ) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hae] with u hu
      rw [hGu, integrable_indicator_iff measurableSet_Ioo]
      exact (i12HSF1_raw_fibre ε hu.1 hu.2).1
    · refine hF.integral_norm_prod_right.congr ?_
      filter_upwards [hae] with u hu
      change (∫ r in Ioo (0 : ℝ) 1, ‖F (r, u)‖) = ∫ z, ‖G (z, u)‖
      simp_rw [congrFun (hGu u), norm_indicator_eq_indicator_norm,
        integral_indicator measurableSet_Ioo]
      exact (i12HSF1_raw_fibre ε hu.1 hu.2).2.2.symm
  have hEq : (∫ p, G p ∂(volume.prod μ)) = ∫ p, F p ∂(μ.prod μ) := by
    rw [integral_prod_symm G hG, integral_prod_symm F hF]
    apply integral_congr_ae
    filter_upwards [hae] with u hu
    rw [hGu, integral_indicator measurableSet_Ioo]
    exact (i12HSF1_raw_fibre ε hu.1 hu.2).2.1
  let H : ℝ → ℂ := fun z => (z : ℂ) ^ (-ε - 1) * i12HSUParam ε (i12HSWofZ z)
  have hH : ∀ z : ℝ, (∫ u, G (z, u) ∂μ) = (Ioi (0 : ℝ)).indicator H z := by
    intro z
    by_cases hz : 0 < z
    · let w := i12HSWofZ z
      have hw : 0 ≤ w := i12HSWofZ_nonneg hz.le
      have hwz : w * (1 + w) = z := i12HSWofZ_mul_one_add hz.le
      have hb : Ioo (w / (1 + w)) 1 ⊆ Ioo (0 : ℝ) 1 :=
        Ioo_subset_Ioo_left (div_nonneg hw (by positivity))
      have he : ∀ u ∈ Ioo (0 : ℝ) 1,
          G (z, u) = (Ioo (w / (1 + w)) 1).indicator (fun v => i12HSF1Raw ε z v) u := by
        intro u hu
        have hiff := i12HSR1Pos_slice_iff hw hu
        rw [hwz] at hiff
        simp only [G, S, indicator_apply, mem_ofPred_eq, mem_Ioo, hz, true_and, hiff, hu.2,
          and_true]
      change (∫ u in Ioo (0 : ℝ) 1, G (z, u)) = _
      rw [indicator_of_mem (mem_Ioi.2 hz), setIntegral_congr_fun measurableSet_Ioo he,
        setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hb]
      unfold i12HSF1Raw
      change _ = (z : ℂ) ^ (-ε - 1) * i12HSUParam ε w
      rw [integral_const_mul, i12HSUParam_eq_raw ε hw, hwz]
    · have he : (fun u => G (z, u)) = 0 := by
        funext u
        simp only [G, S, indicator_apply, mem_ofPred_eq, mem_Ioo, hz, false_and, ite_false,
          Pi.zero_apply]
      have hN : z ∉ Ioi (0 : ℝ) := fun h => hz h
      rw [he, indicator_of_notMem hN]
      exact integral_zero _ _
  have hHi : Integrable ((Ioi (0 : ℝ)).indicator H) := hG.integral_prod_left.congr
    (ae_of_all _ hH)
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).1 hHi, ?_⟩
  change (∫ z in Ioi (0 : ℝ), H z) = _
  rw [← integral_indicator measurableSet_Ioi]
  simp_rw [← hH]
  rw [← integral_prod G hG, hEq]
  change (∫ p, F p ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod
    (volume.restrict (Ioo (0 : ℝ) 1)))) = _
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact hFb

end QED.ThreeLoopD
