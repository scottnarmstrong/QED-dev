/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3IdentifyI13RadialBound
public import Mathlib.Analysis.Meromorphic.Basic
import QED.DimReg.CubeMellin
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Meromorphic continuation of the I₁₃ radial integral on the positive strip

Local domination of the subtracted integrand gives holomorphy of the
remainder. In the region of absolute convergence the six subtractions
integrate to the explicit tail.
-/

@[expose] public section

open Complex MeasureTheory Set Topology Metric QED.DimReg

namespace QED.ThreeLoopD

/-- The open strip for the subtracted radial representation. -/
def i13RadialStrip : Set ℂ := {z | 0 < z.re ∧ z.re < 1}

/-- The continuation by radial subtraction on the positive strip. -/
noncomputable def i13TStrip (ε : ℂ) : ℂ :=
  i13TailStrip ε + ((∫ t in Ioo (0 : ℝ) 1, i13RemInt1 t ε) +
    ∫ t in Ioi (1 : ℝ), i13RemInt2Strip t ε)

theorem i13TStrip_eq_old {ε : ℂ} (h : 1 - 2 * ε ≠ 0) : i13TStrip ε = i13T ε := by
  simp only [i13TStrip, i13T, i13TailStrip, i13Tail, i13Al0Strip_eq h, i13Rem,
    i13RemInt1, i13RemInt2Strip_eq_old h, i13RemInt2]

private theorem diff_i13CoeffStrip {ε : ℂ} (h : ε.re < 1) :
    DifferentiableAt ℂ i13Al0Strip ε ∧ DifferentiableAt ℂ i13Al1 ε ∧
      DifferentiableAt ℂ i13Al2 ε ∧ DifferentiableAt ℂ i13Be0 ε ∧
      DifferentiableAt ℂ i13Be1 ε := by
  have hG := (analyticAt_i13G_strip h).differentiableAt
  have h1 : ε - 1 ≠ 0 := by
    intro he
    have H := congrArg Complex.re he
    simp only [sub_re, one_re, zero_re] at H
    linarith
  have h2 : ε - 2 ≠ 0 := by
    intro he
    have H := congrArg Complex.re he
    norm_num [sub_re] at H
    linarith
  have hd := mul_ne_zero h1 h2
  refine ⟨(analyticAt_i13Al0Strip h).differentiableAt, ?_, ?_, ?_, ?_⟩
  · unfold i13Al1
    fun_prop
  · unfold i13Al2
    fun_prop
  · unfold i13Be0
    fun_prop
  · unfold i13Be1
    fun_prop

private theorem analytic_i13CoeffStrip {ε : ℂ} (h : ε.re < 1) :
    AnalyticAt ℂ i13Al0Strip ε ∧ AnalyticAt ℂ i13Al1 ε ∧
      AnalyticAt ℂ i13Al2 ε ∧ AnalyticAt ℂ i13Be0 ε ∧ AnalyticAt ℂ i13Be1 ε := by
  have hu : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  have hm : ε ∈ {z : ℂ | z.re < 1} := h
  refine ⟨analyticAt_i13Al0Strip h, ?_, ?_, ?_, ?_⟩
  · exact DifferentiableOn.analyticAt (fun z hz =>
      (diff_i13CoeffStrip hz).2.1.differentiableWithinAt) (hu.mem_nhds hm)
  · exact DifferentiableOn.analyticAt (fun z hz =>
      (diff_i13CoeffStrip hz).2.2.1.differentiableWithinAt) (hu.mem_nhds hm)
  · exact DifferentiableOn.analyticAt (fun z hz =>
      (diff_i13CoeffStrip hz).2.2.2.1.differentiableWithinAt) (hu.mem_nhds hm)
  · exact DifferentiableOn.analyticAt (fun z hz =>
      (diff_i13CoeffStrip hz).2.2.2.2.differentiableWithinAt) (hu.mem_nhds hm)

private theorem meromorphicAt_i13TailStrip {ε : ℂ} (h : ε.re < 1) :
    MeromorphicAt i13TailStrip ε := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := analytic_i13CoeffStrip h
  unfold i13TailStrip
  refine MeromorphicAt.add (MeromorphicAt.add (MeromorphicAt.add
    (MeromorphicAt.sub (MeromorphicAt.sub ?_ ?_) ?_) ?_) ?_) ?_
  all_goals apply MeromorphicAt.div <;> apply AnalyticAt.meromorphicAt <;> fun_prop

private theorem diff_i13RemInt2Strip {t : ℝ} (ht : 0 < t) {ε : ℂ} (h : ε.re < 1) :
    DifferentiableAt ℂ (i13RemInt2Strip t) ε := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  obtain ⟨d0,d1,d2,e0,e1⟩ := diff_i13CoeffStrip h
  have hc : ∀ f : ℂ → ℂ, DifferentiableAt ℂ f ε →
      DifferentiableAt ℂ (fun z => (t : ℂ) ^ f z) ε := fun _ hf =>
    hf.const_cpow (Or.inl ht0)
  have p1 := hc (fun z => 1 - 3 * z) (by fun_prop)
  have p2 := hc (fun z => -3 * z) (by fun_prop)
  have p3 := hc (fun z => -2 * z) (by fun_prop)
  have p4 := hc (fun z => -1 - 3 * z) (by fun_prop)
  have p5 := hc (fun z => -1 - 2 * z) (by fun_prop)
  have p6 := hc (fun z => -1 - z) (by fun_prop)
  have hd := differentiable_i13RemInt1 ht ε
  change DifferentiableAt ℂ (fun z => i13RemInt1 t z - i13AsymStrip z t) ε
  unfold i13AsymStrip
  fun_prop

private theorem measurable_i13RemInt2Strip (ε : ℂ) :
    Measurable fun t => i13RemInt2Strip t ε := by
  change Measurable fun t => i13RemInt1 t ε - i13AsymStrip ε t
  unfold i13AsymStrip
  have hc : ∀ c : ℂ, Measurable fun t : ℝ => (t : ℂ) ^ c := fun c =>
    measurable_ofReal.pow_const c
  exact (measurable_i13RemInt1 ε).sub (by
    refine (((((measurable_const.mul (hc _)).add (measurable_const.mul (hc _))).add
      (measurable_const.mul (hc _))).add (measurable_const.mul (hc _))).add
      (measurable_const.mul (hc _))).add (measurable_const.mul (hc _)))

private theorem norm_i13RemInt1_strip {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {ε : ℂ} (hε : 0 ≤ ε.re) (hε' : ε.re < 1) : ‖i13RemInt1 t ε‖ ≤ 1 := by
  unfold i13RemInt1
  have h1 : ‖(t : ℂ) ^ (1 - ε)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos ht.1, sub_re, one_re]
    exact Real.rpow_le_one ht.1.le ht.2.le (by linarith)
  have h2 := norm_i13Bub_le_one_of_re_nonneg hε ht.1.le
  rw [norm_mul, norm_pow]
  simpa only [one_pow, mul_one] using
    mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) h2 2) (by positivity) zero_le_one

private theorem integrable_i13RadialMajorant (C : ℝ) :
    IntegrableOn (fun t : ℝ => C / t ^ 2) (Ioi 1) := by
  have h : IntegrableOn (fun t : ℝ => C * t ^ (-2 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul C
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  change C * t ^ (-2 : ℝ) = C / t ^ 2
  rw [div_eq_mul_inv, Real.rpow_neg (zero_le_one.trans ht.le), Real.rpow_two]

private theorem i13RadialBall {ε : ℂ} (h : ε ∈ i13RadialStrip) :
    ∃ r b : ℝ, 0 < r ∧ 1 / 2 ≤ b ∧ b < 1 ∧
      ∀ z ∈ closedBall ε r, 0 ≤ z.re ∧ z.re ≤ b := by
  obtain ⟨h0,h1⟩ := h
  let r := min (ε.re / 2) ((1 - ε.re) / 2)
  let b := max (1 / 2) ((1 + ε.re) / 2)
  refine ⟨r,b,lt_min (by linarith) (by linarith),le_max_left _ _,
    max_lt (by norm_num) (by linarith), ?_⟩
  intro z hz
  have H := (abs_re_le_norm (z - ε)).trans (by
    rwa [← dist_eq_norm, ← mem_closedBall])
  rw [sub_re, abs_le] at H
  exact ⟨by linarith [min_le_left (ε.re / 2) ((1 - ε.re) / 2)],
    by linarith [min_le_right (ε.re / 2) ((1 - ε.re) / 2),
      le_max_right (1 / 2 : ℝ) ((1 + ε.re) / 2)]⟩

private theorem differentiable_i13RadialRem :
    DifferentiableOn ℂ (fun ε =>
      (∫ t in Ioo (0 : ℝ) 1, i13RemInt1 t ε) + ∫ t in Ioi (1 : ℝ), i13RemInt2Strip t ε)
      i13RadialStrip := by
  intro ε hε
  obtain ⟨r,b,hr,hb,hb',hK⟩ := i13RadialBall hε
  obtain ⟨C,_,hC⟩ := norm_i13RemInt2Strip_le (isCompact_closedBall ε r) hb' hb hK
  refine (DifferentiableAt.add ?_ ?_).differentiableWithinAt
  · exact differentiableAt_integral_of_holomorphic (F := fun z t => i13RemInt1 t z)
      (z₁ := ε) hr (b := fun _ => 1) (integrable_const _)
      (fun z _ => (measurable_i13RemInt1 z).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht z hz =>
        norm_i13RemInt1_strip ht (hK z (ball_subset_closedBall hz)).1
          ((hK z (ball_subset_closedBall hz)).2.trans_lt hb'))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
        (differentiable_i13RemInt1 ht.1).differentiableOn)
  · exact differentiableAt_integral_of_holomorphic (F := fun z t => i13RemInt2Strip t z)
      (z₁ := ε) hr (integrable_i13RadialMajorant C)
      (fun z _ => (measurable_i13RemInt2Strip z).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht z hz =>
        hC z (ball_subset_closedBall hz) t ht.le)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht z hz =>
        (diff_i13RemInt2Strip (zero_lt_one.trans ht)
          ((hK z (ball_subset_closedBall hz)).2.trans_lt hb')).differentiableWithinAt)

theorem meromorphicOn_i13TStrip : MeromorphicOn i13TStrip i13RadialStrip := by
  intro ε hε
  have hs : IsOpen i13RadialStrip :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  exact (meromorphicAt_i13TailStrip hε.2).add
    (differentiable_i13RadialRem.analyticAt (hs.mem_nhds hε)).meromorphicAt

private theorem integrable_i13RemInt2Strip {ε : ℂ} (hε : ε ∈ i13RadialStrip) :
    IntegrableOn (fun t => i13RemInt2Strip t ε) (Ioi (1 : ℝ)) := by
  obtain ⟨r,b,hr,hb,hb',hK⟩ := i13RadialBall hε
  obtain ⟨C,_,hC⟩ := norm_i13RemInt2Strip_le (isCompact_closedBall ε r) hb' hb hK
  refine (integrable_i13RadialMajorant C).mono' (measurable_i13RemInt2Strip ε).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      hC ε (mem_closedBall_self hr.le) t ht.le)

private theorem integrable_i13RemInt1_unit {ε : ℂ} (hε : ε ∈ i13RadialStrip) :
    IntegrableOn (fun t => i13RemInt1 t ε) (Ioo (0 : ℝ) 1) :=
  (integrable_const (1 : ℝ)).mono' (measurable_i13RemInt1 ε).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun _t ht => norm_i13RemInt1_strip ht hε.1.le hε.2)

private theorem integral_i13AsymStrip {ε : ℂ} (h : 2 / 3 < ε.re) :
    IntegrableOn (i13AsymStrip ε) (Ioi (1 : ℝ)) ∧
      (∫ t in Ioi (1 : ℝ), i13AsymStrip ε t) = i13TailStrip ε := by
  have H (a c : ℂ) (ha : a.re < -1) :
      IntegrableOn (fun t : ℝ => c * (t : ℂ) ^ a) (Ioi 1) ∧
      (∫ t in Ioi (1 : ℝ), c * (t : ℂ) ^ a) = c * (-1 / (a + 1)) := by
    refine ⟨(integrableOn_Ioi_cpow_of_lt ha one_pos).const_mul _, ?_⟩
    rw [integral_const_mul, integral_Ioi_cpow_of_lt ha one_pos, ofReal_one, one_cpow]
  have h1 := H (1 - 3 * ε) (i13Al0Strip ε ^ 2) (by norm_num [sub_re,mul_re]; linarith)
  have h2 := H (-3 * ε) (2 * i13Al0Strip ε * i13Al1 ε) (by norm_num [mul_re]; linarith)
  have h3 := H (-2 * ε) (2 * i13Al0Strip ε * i13Be0 ε) (by norm_num [mul_re]; linarith)
  have h4 := H (-1 - 3 * ε) (i13Al1 ε ^ 2 + 2 * i13Al0Strip ε * i13Al2 ε)
    (by norm_num [sub_re,mul_re]; linarith)
  have h5 := H (-1 - 2 * ε) (2 * (i13Al1 ε * i13Be0 ε + i13Al0Strip ε * i13Be1 ε))
    (by norm_num [sub_re,mul_re]; linarith)
  have h6 := H (-1 - ε) (i13Be0 ε ^ 2) (by norm_num [sub_re]; linarith)
  have H12 := h1.1.add h2.1
  have H123 := H12.add h3.1
  have H1234 := H123.add h4.1
  have H12345 := H1234.add h5.1
  refine ⟨H12345.add h6.1, ?_⟩
  unfold i13AsymStrip i13TailStrip
  have E6 := integral_add H12345 h6.1
  have E5 := integral_add H1234 h5.1
  have E4 := integral_add H123 h4.1
  have E3 := integral_add H12 h3.1
  have E2 := integral_add h1.1 h2.1
  simp only [Pi.add_apply] at E6 E5 E4 E3 E2
  rw [E6, E5, E4, E3, E2, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2]
  rw [show 1 - 3 * ε + 1 = -(3 * ε - 2) by ring,
    show -3 * ε + 1 = 1 - 3 * ε by ring, show -2 * ε + 1 = 1 - 2 * ε by ring,
    show -1 - 3 * ε + 1 = -(3 * ε) by ring, show -1 - 2 * ε + 1 = -(2 * ε) by ring,
    show -1 - ε + 1 = -ε by ring]
  simp only [div_eq_mul_inv, inv_neg, neg_mul_neg]
  ring

theorem i13TStrip_eq_integral {ε : ℂ} (h : 2 / 3 < ε.re) (h' : ε.re < 1) :
    i13TStrip ε = ∫ t in Ioi (0 : ℝ), i13RemInt1 t ε := by
  have he : ε ∈ i13RadialStrip := ⟨by linarith, h'⟩
  obtain ⟨ha,hA⟩ := integral_i13AsymStrip h
  have hI := integrable_i13RemInt2Strip he
  have hJ := hI.add ha
  have heq : (fun t => i13RemInt2Strip t ε + i13AsymStrip ε t) = fun t => i13RemInt1 t ε := by
    funext t
    unfold i13RemInt2Strip i13RemInt1
    ring
  change IntegrableOn (fun t => i13RemInt2Strip t ε + i13AsymStrip ε t) _ at hJ
  rw [heq] at hJ
  have hE := integral_add hI ha
  change (∫ t in Ioi (1 : ℝ), (fun t => i13RemInt2Strip t ε + i13AsymStrip ε t) t) = _ at hE
  rw [heq, hA] at hE
  have hU := integrable_i13RemInt1_unit he
  have hEq : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioc 0 1 := Ioo_ae_eq_Ioc
  have hU' := hU
  rw [IntegrableOn, Measure.restrict_congr_set hEq] at hU'
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1),
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hU' hJ,
    ← setIntegral_congr_set hEq, hE, i13TStrip]
  ring

end QED.ThreeLoopD
