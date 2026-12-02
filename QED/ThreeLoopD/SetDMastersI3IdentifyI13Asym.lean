/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI13RemAsy2
import QED.DimReg.ThreeLoopVal8AnalyticCpow
import QED.DimReg.TwoLoopSEVal

/-!
# The vacuum-bubble subtraction on the full physical strip

The leading bubble coefficient has a removable singularity at
`ε = 1/2`. Write it as a beta function. For a fixed positive radial
parameter the exact subtraction identity then extends by holomorphy
from `QED/ThreeLoopD/SetDMastersI13RemAsy2.lean`.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology QED.DimReg

namespace QED.ThreeLoopD

/-- The leading bubble coefficient with the removable singularity filled in. -/
noncomputable def i13Al0Strip (ε : ℂ) : ℂ :=
  Gamma (1 - ε) ^ 2 / Gamma (2 - 2 * ε)

theorem i13Al0Strip_eq {ε : ℂ} (h : 1 - 2 * ε ≠ 0) : i13Al0Strip ε = i13Al0 ε := by
  unfold i13Al0Strip i13Al0 i13G
  rw [show 2 - 2 * ε = (1 - 2 * ε) + 1 by ring, Gamma_add_one _ h, div_div, mul_comm]

/-- The three-power bubble subtraction with the regular leading coefficient. -/
noncomputable def i13BubAsymStrip (ε : ℂ) (t : ℝ) : ℂ :=
  i13Al0Strip ε * (t : ℂ) ^ (-ε) + (i13Al1 ε * (t : ℂ) ^ (-ε) + i13Be0 ε) / t +
    (i13Al2 ε * (t : ℂ) ^ (-ε) + i13Be1 ε) / t ^ 2

theorem i13BubAsymStrip_eq {ε : ℂ} (h : 1 - 2 * ε ≠ 0) (t : ℝ) :
    i13BubAsymStrip ε t = i13BubAsym ε t := by
  simp only [i13BubAsymStrip, i13Al0Strip_eq h, i13BubAsym]

private theorem analyticAt_i13Gamma_pos {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ Gamma z := by
  let U := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  refine DifferentiableOn.analyticAt (s := U) (fun x hx => ?_) (hU.mem_nhds hz)
  refine (differentiableAt_Gamma _ fun k hk => ?_).differentiableWithinAt
  have H := congrArg Complex.re hk
  simp only [neg_re, natCast_re] at H
  have hx' : 0 < x.re := hx
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem analyticAt_i13G_strip {ε : ℂ} (hε : ε.re < 1) : AnalyticAt ℂ i13G ε := by
  have hp : 0 < (1 - ε).re := by simp [sub_re]; linarith
  have hG : AnalyticAt ℂ (fun z : ℂ => Gamma (1 - z)) ε :=
    (analyticAt_i13Gamma_pos hp).comp (f := fun z : ℂ => 1 - z) (by fun_prop)
  have hI : AnalyticAt ℂ (fun z : ℂ => (Gamma (1 - 2 * z))⁻¹) ε :=
    TwoLoopSESector.analyticAt_inv_Gamma_comp (by fun_prop)
  unfold i13G
  simp only [div_eq_mul_inv]
  exact (hG.fun_pow 2).fun_mul hI

theorem analyticAt_i13Al0Strip {ε : ℂ} (hε : ε.re < 1) : AnalyticAt ℂ i13Al0Strip ε := by
  have hp : 0 < (1 - ε).re := by simp [sub_re]; linarith
  have hG : AnalyticAt ℂ (fun z : ℂ => Gamma (1 - z)) ε :=
    (analyticAt_i13Gamma_pos hp).comp (f := fun z : ℂ => 1 - z) (by fun_prop)
  have hI : AnalyticAt ℂ (fun z : ℂ => (Gamma (2 - 2 * z))⁻¹) ε :=
    TwoLoopSESector.analyticAt_inv_Gamma_comp (by fun_prop)
  unfold i13Al0Strip
  simp only [div_eq_mul_inv]
  exact (hG.fun_pow 2).fun_mul hI

private theorem i13_ne_real_of_re_lt_one {ε : ℂ} (hε : ε.re < 1) {r : ℝ} (hr : 1 ≤ r) :
    ε ≠ (r : ℂ) := by
  intro h; rw [h, ofReal_re] at hε
  linarith

theorem analyticAt_i13BubAsymStrip {ε : ℂ} (hε : ε.re < 1) {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℂ (fun z : ℂ => i13BubAsymStrip z t) ε := by
  have h0 := analyticAt_i13Al0Strip hε
  have hG := analyticAt_i13G_strip hε
  have h1 : ε - 1 ≠ 0 := sub_ne_zero.mpr (i13_ne_real_of_re_lt_one hε (by norm_num))
  have h2 : ε - 2 ≠ 0 := sub_ne_zero.mpr (i13_ne_real_of_re_lt_one hε (by norm_num))
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hD : Differentiable ℂ (fun z : ℂ => (t : ℂ) ^ (-z)) :=
    Differentiable.const_cpow (by fun_prop) (Or.inl ht')
  have hp := hD.analyticAt ε
  have hd : (ε - 1) * (ε - 2) ≠ 0 := mul_ne_zero h1 h2
  unfold i13BubAsymStrip i13Al1 i13Al2 i13Be0 i13Be1
  fun_prop

private theorem differentiable_i13Bin3_pos {δ : ℝ} (hδ : 0 ≤ δ) :
    Differentiable ℂ (fun z : ℂ => i13Bin3 z δ) := by
  let r (σ : ℝ) := 1 + δ * σ
  let g (σ : ℝ) := (((1 - σ) ^ 2 : ℝ) : ℂ)
  have hm : Measurable g := by unfold g; fun_prop
  have hi : IntegrableOn g (Ioo (0 : ℝ) 1) := by
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun w hw => ?_)
    unfold g
    rw [norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [hw.1, hw.2, mul_nonneg hw.1.le (sub_nonneg.mpr hw.2.le)]
  have hh : ∀ᵐ σ ∂volume.restrict (Ioo (0 : ℝ) 1), 1 ≤ r σ ∧ r σ ≤ 1 + δ := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
      with σ hσ
    dsimp [r]
    constructor <;> nlinarith [hσ.1, hσ.2, mul_le_mul_of_nonneg_left hσ.2.le hδ]
  simpa only [i13Bin3, r, g, one_mul, sub_eq_add_neg] using differentiable_integral_affine_cpow
    (r := r) (by unfold r; fun_prop) hm hi one_pos (by linarith) hh 1 (-3)

private theorem differentiable_i13Psi_shift {δ : ℝ} (hδ : 0 < δ) :
    Differentiable ℂ (fun z : ℂ =>
      ∫ w in Ioo (0 : ℝ) 1, ((δ + w : ℝ) : ℂ) ^ (-z) * ((w ^ 3 * i13Psi w : ℝ) : ℂ)) := by
  let g (w : ℝ) := ((w ^ 3 * i13Psi w : ℝ) : ℂ)
  have hgm : Measurable g := by unfold g; fun_prop
  have hg : IntegrableOn g (Ioo (0 : ℝ) 1) := by
    refine integrableOn_i13Phi.mono' hgm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun w hw => ?_)
    have h := i13Psi_bounds hw
    unfold g
    rw [norm_real, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hw.1.le _) h.1)]
    exact (mul_le_of_le_one_left h.1 (pow_le_one₀ hw.1.le hw.2.le)).trans h.2
  have hb : ∀ᵐ w ∂volume.restrict (Ioo (0 : ℝ) 1), δ ≤ δ + w ∧ δ + w ≤ δ + 1 := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
      with w hw using ⟨le_add_of_nonneg_right hw.1.le, add_le_add_right hw.2.le δ⟩
  have h := differentiable_integral_affine_cpow
    (r := fun w => δ + w) (by fun_prop) hgm hg hδ (by linarith) hb (-1) 0
  simp only [neg_one_mul, add_zero] at h
  simpa only [g, mul_comm] using h

private theorem analyticAt_i13Rpsi_strip {ε : ℂ} (hε : ε.re < 1) {δ : ℝ} (hδ : 0 < δ) :
    AnalyticAt ℂ (fun z : ℂ => i13Rpsi z δ) ε := by
  have hshift := (differentiable_i13Psi_shift hδ).analyticAt ε
  have hPsi (r : ℂ) (hr : -3 < r.re) : AnalyticAt ℂ i13PsiInt r :=
    differentiableOn_i13PsiInt.analyticAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds hr)
  have h₀ : AnalyticAt ℂ (fun z : ℂ => i13PsiInt (1 - z - 0)) ε :=
    (hPsi _ (by simp [sub_re]; linarith)).comp (f := fun z : ℂ => 1 - z - 0) (by fun_prop)
  have h₁ : AnalyticAt ℂ (fun z : ℂ => i13PsiInt (1 - z - 1)) ε :=
    (hPsi _ (by simp; linarith)).comp (f := fun z : ℂ => 1 - z - 1) (by fun_prop)
  have h₂ : AnalyticAt ℂ (fun z : ℂ => i13PsiInt (1 - z - 2)) ε :=
    (hPsi _ (by simp [sub_re]; linarith)).comp (f := fun z : ℂ => 1 - z - 2) (by fun_prop)
  unfold i13Rpsi
  fun_prop

private theorem analyticAt_i13M1_strip {ε : ℂ} (hε : ε.re < 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    AnalyticAt ℂ (fun z : ℂ => i13M1 z δ) ε := by
  have h₁ : 1 - ε ≠ 0 := sub_ne_zero.mpr (Ne.symm (i13_ne_real_of_re_lt_one hε (by norm_num)))
  have h₂ : 2 - ε ≠ 0 := sub_ne_zero.mpr (Ne.symm (i13_ne_real_of_re_lt_one hε (by norm_num)))
  have h₃ : 3 - ε ≠ 0 := sub_ne_zero.mpr (Ne.symm (i13_ne_real_of_re_lt_one hε (by norm_num)))
  have hDen : (32 : ℂ) * ((1 - ε) * (2 - ε) * (3 - ε)) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)
  have hB : AnalyticAt ℂ (fun z : ℂ => i13Bin3 (-z) δ) ε :=
    ((differentiable_i13Bin3_pos hδ).analyticAt (-ε)).comp (f := fun z : ℂ => -z) (by fun_prop)
  unfold i13M1 i13Qp i13Hb
  fun_prop

/-- The exact bubble subtraction error throughout `Re ε < 1`. -/
theorem i13Bub_sub_asym_eq_strip {ε : ℂ} (hε : ε.re < 1) {t : ℝ} (ht : 0 < t) :
    i13Bub ε t - i13BubAsymStrip ε t =
      ((4 / t : ℝ) : ℂ) ^ 3 * (((t / 4 : ℝ) : ℂ) ^ (-ε) * i13M1 ε (4 / t) - i13Q3 ε) +
        ((t / 4 : ℝ) : ℂ) ^ (-ε) * i13Rpsi ε (4 / t) := by
  let U := {z : ℂ | z.re < 1}
  let V := ball (0 : ℂ) (1 / 10)
  let f (z : ℂ) := i13Bub z t - i13BubAsymStrip z t
  let g (z : ℂ) := ((4 / t : ℝ) : ℂ) ^ 3 *
      (((t / 4 : ℝ) : ℂ) ^ (-z) * i13M1 z (4 / t) - i13Q3 z) +
        ((t / 4 : ℝ) : ℂ) ^ (-z) * i13Rpsi z (4 / t)
  have hf (z : ℂ) (hz : z ∈ U) : AnalyticAt ℂ f z :=
    ((differentiable_i13Bub ht.le).analyticAt z).fun_sub (analyticAt_i13BubAsymStrip hz ht)
  have hg (z : ℂ) (hz : z ∈ U) : AnalyticAt ℂ g z := by
    have hz' : z.re < 1 := hz
    have h₁ : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm (i13_ne_real_of_re_lt_one hz' (by norm_num)))
    have h₂ : 2 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm (i13_ne_real_of_re_lt_one hz' (by norm_num)))
    have h₃ : 3 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm (i13_ne_real_of_re_lt_one hz' (by norm_num)))
    have hD : Differentiable ℂ (fun w : ℂ => ((t / 4 : ℝ) : ℂ) ^ (-w)) :=
      Differentiable.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr (by positivity)))
    have hp := hD.analyticAt z
    have hDen : (8 : ℂ) * ((1 - z) * (2 - z) * (3 - z)) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)
    have hm := analyticAt_i13M1_strip hz' (δ := 4/t) (by positivity)
    have hR := analyticAt_i13Rpsi_strip hz' (δ := 4/t) (by positivity)
    unfold g i13Q3
    fun_prop
  have hV (z : ℂ) (hz : z ∈ V) : ‖z‖ < 1 / 10 := mem_ball_zero_iff.mp hz
  have heq : EqOn f g V := by
    intro z hz
    have h0 : 1 - 2 * z ≠ 0 := by
      intro h
      have hh := congrArg Complex.re h
      norm_num [sub_re, mul_re] at hh
      linarith [abs_re_le_norm z, le_abs_self z.re, hV z hz]
    unfold f g
    rw [i13BubAsymStrip_eq h0]
    exact i13Bub_sub_asym_eq (hV z hz).le ht
  have hu : V ⊆ U := fun z hz => by
    change z.re < 1
    linarith [le_abs_self z.re, abs_re_le_norm z, hV z hz]
  have hev := eventuallyEq_nhdsNE_of_meromorphicOn (fun z hz => (hf z hz).meromorphicAt)
    (fun z hz => (hg z hz).meromorphicAt) (convex_halfSpace_re_lt (1 : ℝ)).isPreconnected
    hu isOpen_ball ⟨0, mem_ball_self (by norm_num)⟩ heq (y := ε) hε
  exact tendsto_nhds_unique
    (((hf ε hε).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
    ((hg ε hε).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

end QED.ThreeLoopD
