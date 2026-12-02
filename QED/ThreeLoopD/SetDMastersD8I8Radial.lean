/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersD8I8RadialBound
public import Mathlib.Analysis.Meromorphic.Basic
import QED.DimReg.BetaPrimeNested
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Continuation of the radial I₈ integral

The leading subtraction controls the tail in the positive half of the disk.
The other two subtractions are already integrable there and their explicit
integrals cancel their contributions to the master counterterms.
-/

public section

open MeasureTheory Set Filter Metric Complex QED.DimReg

namespace QED.ThreeLoopD

private theorem i8_diff_angular {ε : ℂ} (hε : ‖ε‖ < 1 / 2) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℂ (fun z => i8Ang z t) ε := by
  have hre := (re_le_norm ε).trans_lt hε
  let R := 1 / 2 - ε.re
  have hR : 0 < R := sub_pos.mpr hre
  have hr : ∀ z ∈ ball ε R, z.re ≤ 1 / 2 := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have H := (re_le_norm (z - ε)).trans_lt hz
    rw [sub_re] at H
    change z.re - ε.re < 1 / 2 - ε.re at H
    linarith
  simp only [i8Ang_eq]
  refine (differentiableAt_i8Nrm hε).mul ?_
  unfold i8J
  refine differentiableAt_integral_of_holomorphic hR (b := fun _ => t⁻¹) (integrable_const _)
    (fun z hz => (integrableOn_i8J (hr z hz) ht).aestronglyMeasurable) ?_ ?_
  · refine ae_restrict_of_forall_mem measurableSet_Ioo fun z hz w hw => ?_
    rw [div_eq_mul_inv, norm_mul]
    exact (mul_le_mul (norm_i8Wt_le (hr w hw) hz) (norm_i8_inv_den_le ht z)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · refine ae_restrict_of_forall_mem measurableSet_Ioo fun z hz => ?_
    unfold i8Wt
    exact ((Differentiable.const_cpow (by fun_prop)
      (Or.inl (ofReal_ne_zero.mpr (i8_one_sub_sq_pos hz).ne'))).div_const _).differentiableOn

private theorem i8_diff_small {ε : ℂ} (hε : ‖ε‖ < 1 / 2) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℂ (i8RemInt1 t) ε := by
  unfold i8RemInt1
  exact ((Differentiable.const_cpow (by fun_prop)
    (Or.inl (ofReal_ne_zero.mpr ht.ne'))).differentiableAt.mul
    ((differentiable_i13Bub ht.le).differentiableAt.pow 2)).mul (i8_diff_angular hε ht)

private theorem i8_diff_leading {ε : ℂ} (hε : ‖ε‖ < 1 / 2) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℂ (d8I8LeadingSub t) ε := by
  unfold d8I8LeadingSub
  refine (i8_diff_small hε ht).sub ((differentiableAt_i13_coeffs hε).1.pow 2 |>.mul ?_)
  exact (Differentiable.const_cpow (by fun_prop)
    (Or.inl (ofReal_ne_zero.mpr ht.ne'))).differentiableAt

private theorem i8_measurable_leading (ε : ℂ) : Measurable fun t => d8I8LeadingSub t ε :=
  (measurable_i8RemInt1 ε).sub (measurable_const.mul (measurable_ofReal.pow_const _))

private theorem i8_positiveBall {ε : ℂ} (ha : 0 < ε.re) (hb : ‖ε‖ < 1 / 2) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ closedBall ε r, ε.re / 2 ≤ z.re ∧ ‖z‖ < 1 / 2 := by
  let r := min (ε.re / 2) ((1 / 2 - ‖ε‖) / 2)
  have h₁ : r ≤ ε.re / 2 := min_le_left _ _
  have h₂ : r ≤ (1 / 2 - ‖ε‖) / 2 := min_le_right _ _
  refine ⟨r, lt_min (by positivity) (by linarith), fun z hz => ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hz
  have hz' := (abs_re_le_norm (z - ε)).trans hz
  rw [sub_re, abs_le] at hz'
  exact ⟨by linarith [hz'.1], by linarith [norm_sub_norm_le z ε]⟩

private theorem i8_analytic_positive_rem {ε : ℂ} (ha : 0 < ε.re) (hb : ‖ε‖ < 1 / 2) :
    AnalyticAt ℂ (fun z => (∫ t in Ioo (0 : ℝ) 1, i8RemInt1 t z) +
      ∫ t in Ioi (1 : ℝ), d8I8LeadingSub t z) ε := by
  let U : Set ℂ := {z | 0 < z.re} ∩ ball 0 (1 / 2)
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter isOpen_ball
  refine DifferentiableOn.analyticAt (s := U) ?_ (hU.mem_nhds ⟨ha, by simpa using hb⟩)
  intro w hw
  obtain ⟨r, hr, hB⟩ := i8_positiveBall hw.1 (by simpa using hw.2)
  have hR : 0 < w.re / 2 := half_pos hw.1
  obtain ⟨C, hC⟩ := d8_norm_i8_small (isCompact_closedBall w r) fun z hz => by
    have h := hB z hz
    exact ⟨hR.le.trans h.1, h.2⟩
  obtain ⟨L, _, hL⟩ := d8_norm_i8LeadingSub (isCompact_closedBall w r) hR hB
  refine (DifferentiableAt.add ?_ ?_).differentiableWithinAt
  · exact differentiableAt_integral_of_holomorphic (F := fun z t => i8RemInt1 t z)
      (z₁ := w) hr ((integrableOn_rpow_Ioo (by norm_num : -1 < -(1 / 2 : ℝ))).const_mul C)
      (fun z _ => (measurable_i8RemInt1 z).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht z hz =>
        hC z (ball_subset_closedBall hz) t ht)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht z hz =>
        (i8_diff_small (hB z (ball_subset_closedBall hz)).2 ht.1).differentiableWithinAt)
  · exact differentiableAt_integral_of_holomorphic (F := fun z t => d8I8LeadingSub t z)
      (z₁ := w) hr ((integrableOn_Ioi_rpow_of_lt (by linarith : -1 - w.re / 2 < -1)
        one_pos).const_mul L)
      (fun z _ => (i8_measurable_leading z).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht z hz =>
        hL z (ball_subset_closedBall hz) t ht.le)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht z hz =>
        (i8_diff_leading (hB z (ball_subset_closedBall hz)).2
          (zero_lt_one.trans ht)).differentiableWithinAt)

private theorem i8_positive_integrable {ε : ℂ} (ha : 0 < ε.re) (hb : ‖ε‖ < 1 / 2) :
    IntegrableOn (fun t => i8RemInt1 t ε) (Ioo 0 1) ∧
      IntegrableOn (fun t => d8I8LeadingSub t ε) (Ioi 1) := by
  let K := ({ε} : Set ℂ)
  have hK : IsCompact K := isCompact_singleton
  have hm : ε ∈ K := mem_singleton _
  obtain ⟨C, hC⟩ := d8_norm_i8_small hK fun z hz => by
    rw [mem_singleton_iff.mp hz]
    exact ⟨ha.le, hb⟩
  obtain ⟨L, _, hL⟩ := d8_norm_i8LeadingSub hK ha fun z hz => by
    rw [mem_singleton_iff.mp hz]
    exact ⟨le_rfl, hb⟩
  refine ⟨((integrableOn_rpow_Ioo (by norm_num : -1 < -(1 / 2 : ℝ))).const_mul C).mono'
    (measurable_i8RemInt1 ε).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => hC ε hm t ht), ?_⟩
  exact ((integrableOn_Ioi_rpow_of_lt (by linarith : -1 - ε.re < -1) one_pos).const_mul L).mono'
    (i8_measurable_leading ε).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => hL ε hm t ht.le)

/-- Power integrals used by the radial subtractions. -/
theorem d8_integral_tail_power {p : ℂ} (hp : p.re < -1) (c : ℂ) :
    IntegrableOn (fun t : ℝ => c * (t : ℂ) ^ p) (Ioi 1) ∧
      (∫ t in Ioi (1 : ℝ), c * (t : ℂ) ^ p) = c * (-1 / (p + 1)) := by
  refine ⟨(integrableOn_Ioi_cpow_of_lt hp one_pos).const_mul _, ?_⟩
  rw [integral_const_mul, integral_Ioi_cpow_of_lt hp one_pos, ofReal_one, one_cpow]

/-- Split an absolutely integrable radial function at one. -/
theorem d8_integral_split_radial {f : ℝ → ℂ}
    (h₁ : IntegrableOn f (Ioo 0 1)) (h₂ : IntegrableOn f (Ioi 1)) :
    (∫ t in Ioi (0 : ℝ), f t) = (∫ t in Ioo (0 : ℝ) 1, f t) + ∫ t in Ioi (1 : ℝ), f t := by
  have hd : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) := disjoint_left.mpr fun _ h h' =>
    (not_lt_of_ge h') h.2
  rw [← Ioo_union_Ici_eq_Ioi zero_lt_one, setIntegral_union hd measurableSet_Ici h₁
    (by rwa [integrableOn_Ici_iff_integrableOn_Ioi]), integral_Ici_eq_integral_Ioi]

private noncomputable def i8Positive (ε : ℂ) : ℂ :=
  i13Al0 ε ^ 2 / (3 * ε - 1) +
    ((∫ t in Ioo (0 : ℝ) 1, i8RemInt1 t ε) + ∫ t in Ioi (1 : ℝ), d8I8LeadingSub t ε)

private theorem i8Positive_eq_T {ε : ℂ} (ha : 0 < ε.re) (hb : ‖ε‖ < 1 / 2) :
    i8Positive ε = i8T ε := by
  obtain ⟨_, hR⟩ := i8_positive_integrable ha hb
  let a := 2 * i13Al0 ε * i13Al1 ε - i8Kap ε * i13Al0 ε ^ 2
  let b := 2 * i13Al0 ε * i13Be0 ε
  obtain ⟨h₁, e₁⟩ := d8_integral_tail_power
    (p := -1 - 3 * ε) (by norm_num [sub_re, mul_re]; linarith) a
  obtain ⟨h₂, e₂⟩ := d8_integral_tail_power
    (p := -1 - 2 * ε) (by norm_num [sub_re, mul_re]; linarith) b
  have he (t : ℝ) : i8RemInt2 t ε = (d8I8LeadingSub t ε - a * (t : ℂ) ^ (-1 - 3 * ε)) -
      b * (t : ℂ) ^ (-1 - 2 * ε) := by
    unfold i8RemInt2 d8I8LeadingSub i8RemInt1 i8Asym a b
    ring
  have H := integral_sub (hR.sub h₁) h₂
  have H' := integral_sub hR h₁
  simp only [Pi.sub_apply] at H H'
  rw [H', e₁, e₂] at H
  unfold i8Positive i8T i8Tail i8Rem
  change _ = _ + ((∫ t in Ioo (0 : ℝ) 1, i8RemInt1 t ε) + ∫ t in Ioi (1 : ℝ), i8RemInt2 t ε)
  simp_rw [he]
  rw [H, show -1 - 3 * ε + 1 = -(3 * ε) by ring, show -1 - 2 * ε + 1 = -(2 * ε) by ring]
  simp only [div_neg, neg_div, neg_neg]
  unfold a b
  ring

/-- On the common strip, the continued radial definition is the unsubtracted integral. -/
theorem d8_i8T_eq_radial {ε : ℂ} (ha : 1 / 3 < ε.re) (hb : ‖ε‖ < 1 / 2) :
    i8T ε = ∫ t in Ioi (0 : ℝ), i8RemInt1 t ε := by
  have hε := (by norm_num : (0 : ℝ) < 1 / 3).trans ha
  obtain ⟨hS, hR⟩ := i8_positive_integrable hε hb
  obtain ⟨h₁, e₁⟩ := d8_integral_tail_power
    (p := -3 * ε) (by norm_num [neg_re, mul_re]; linarith) (i13Al0 ε ^ 2)
  have he (t : ℝ) : i8RemInt1 t ε = d8I8LeadingSub t ε + i13Al0 ε ^ 2 * (t : ℂ) ^ (-3 * ε) := by
    unfold d8I8LeadingSub
    exact (sub_add_cancel _ _).symm
  have hL : IntegrableOn (fun t => i8RemInt1 t ε) (Ioi 1) :=
    (hR.add h₁).congr_fun (fun t _ => (he t).symm) measurableSet_Ioi
  rw [← i8Positive_eq_T hε hb, d8_integral_split_radial hS hL]
  unfold i8Positive
  have hTail := integral_add hR h₁
  rw [← setIntegral_congr_fun measurableSet_Ioi (fun t _ => he t)] at hTail
  rw [hTail, e₁, show -3 * ε + 1 = -(3 * ε - 1) by ring]
  rw [neg_div_neg_eq (1 : ℂ) (3 * ε - 1)]
  ring

private theorem i8_analyticOn_rem_disk : AnalyticOnNhd ℂ i8Rem (ball 0 (1 / 20)) := by
  intro ε hε
  apply DifferentiableOn.analyticAt (s := ball 0 (1 / 20)) ?_ (isOpen_ball.mem_nhds hε)
  intro w hw
  have hw' : ‖w‖ < 1 / 20 := by simpa only [mem_ball, dist_zero_right] using hw
  have hr : ∀ z ∈ ball w (1 / 20), ‖z‖ < 1 / 10 := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    linarith [norm_sub_norm_le z w]
  obtain ⟨C, hC⟩ := i8Nrm_bound
  obtain ⟨L, hL⟩ := norm_i8RemInt2_le
  change DifferentiableWithinAt ℂ (fun z => (∫ t in Ioo (0 : ℝ) 1, i8RemInt1 t z) +
    ∫ t in Ioi (1 : ℝ), i8RemInt2 t z) _ _
  refine (DifferentiableAt.add ?_ ?_).differentiableWithinAt
  · exact differentiableAt_integral_of_holomorphic (F := fun z t => i8RemInt1 t z)
      (z₁ := w) (by norm_num : 0 < (1 / 20 : ℝ))
      ((integrableOn_rpow_Ioo (by norm_num : -1 < -(1 : ℝ) / 10)).const_mul (4 * C))
      (fun z _ => (measurable_i8RemInt1 z).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht z hz =>
        norm_i8RemInt1_le hC ht (hr z hz).le)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht z hz =>
        (i8_diff_small ((hr z hz).trans (by norm_num)) ht.1).differentiableWithinAt)
  · exact differentiableAt_integral_of_holomorphic (F := fun z t => i8RemInt2 t z)
      (z₁ := w) (by norm_num : 0 < (1 / 20 : ℝ))
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (3 : ℝ) / 10 - 2 < -1) one_pos).const_mul L)
      (fun z _ => (measurable_i8RemInt2 z).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht z hz => hL z (hr z hz).le t ht.le)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht z hz => by
        have h : ‖z‖ < 1 / 5 := (hr z hz).trans (by norm_num)
        have h' : z ∈ ball (0 : ℂ) (1 / 5) := by simpa only [mem_ball, dist_zero_right] using h
        exact ((differentiableOn_i8RemInt2 (zero_lt_one.trans ht) z h').differentiableAt
          (isOpen_ball.mem_nhds h')).differentiableWithinAt)

private theorem i8_meromorphicAt_tail {ε : ℂ} (hε : ‖ε‖ < 1 / 2) :
    MeromorphicAt i8Tail ε := by
  let U := ball (0 : ℂ) (1 / 2)
  have hU := isOpen_ball.mem_nhds (show ε ∈ ball (0 : ℂ) (1 / 2) by
    simpa only [mem_ball, dist_zero_right] using hε)
  have hc : ∀ z ∈ U, DifferentiableAt ℂ i13Al0 z ∧ DifferentiableAt ℂ i13Al1 z ∧
      DifferentiableAt ℂ i13Be0 z := by
    intro z hz
    obtain ⟨h₁, h₂, _, h₄, _⟩ := differentiableAt_i13_coeffs (by simpa [U] using hz)
    exact ⟨h₁, h₂, h₄⟩
  have h₀ := DifferentiableOn.analyticAt (fun z hz => (hc z hz).1.differentiableWithinAt) hU
  have h₁ := DifferentiableOn.analyticAt (fun z hz => (hc z hz).2.1.differentiableWithinAt) hU
  have h₂ := DifferentiableOn.analyticAt (fun z hz => (hc z hz).2.2.differentiableWithinAt) hU
  have hK := DifferentiableOn.analyticAt
    (fun z hz => (differentiableAt_i8Kap (by simpa [U] using hz)).differentiableWithinAt) hU
  unfold i8Tail
  refine MeromorphicAt.add (MeromorphicAt.add ?_ ?_) ?_
  all_goals apply MeromorphicAt.div <;> apply AnalyticAt.meromorphicAt <;> fun_prop

/-- The subtracted definition is meromorphic throughout the disk around zero. -/
theorem d8_meromorphicAt_i8T_disk {ε : ℂ} (hε : ε ∈ ball (0 : ℂ) (1 / 20)) :
    MeromorphicAt i8T ε := by
  have h : ‖ε‖ < 1 / 2 := by rw [mem_ball, dist_zero_right] at hε; linarith
  exact (i8_meromorphicAt_tail h).add (i8_analyticOn_rem_disk ε hε).meromorphicAt

/-- The same definition is meromorphic on the positive half of the larger disk. -/
theorem d8_meromorphicAt_i8T_positive {ε : ℂ} (ha : 0 < ε.re) (hb : ‖ε‖ < 1 / 2) :
    MeromorphicAt i8T ε := by
  have hA : AnalyticAt ℂ i13Al0 ε := DifferentiableOn.analyticAt
    (s := ball 0 (1 / 2)) (fun z hz => ((differentiableAt_i13_coeffs
      (by simpa only [mem_ball, dist_zero_right] using hz)).1).differentiableWithinAt)
    (isOpen_ball.mem_nhds (by simpa only [mem_ball, dist_zero_right] using hb))
  have hD : AnalyticAt ℂ (fun z : ℂ => 3 * z - 1) ε := by fun_prop
  have HM : MeromorphicAt i8Positive ε :=
    ((hA.pow 2).meromorphicAt.div hD.meromorphicAt).add
      (i8_analytic_positive_rem ha hb).meromorphicAt
  refine HM.congr ?_
  filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_re).mem_nhds ha),
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds
      (show ε ∈ ball 0 (1 / 2) by simpa only [mem_ball, dist_zero_right] using hb))] with z hA' hB'
  exact i8Positive_eq_T hA' (by simpa only [mem_ball, dist_zero_right] using hB')

end QED.ThreeLoopD
