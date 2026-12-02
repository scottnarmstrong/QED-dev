/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3IdentifyI13PsiBound

/-!
# Uniform vacuum-bubble asymptotics on compact subsets of the positive strip

The exact fixed-parameter subtraction becomes an integrable bound
at large radial variable. The compactness bounds are local in dimension.
-/

public section

open Complex MeasureTheory Set Topology QED.DimReg

namespace QED.ThreeLoopD

private theorem i13RightDen_ne {ε : ℂ} (hp : ε.re < 1) {r : ℝ} (hr : 1 ≤ r) :
    (r : ℂ) - ε ≠ 0 := by
  intro h
  have H := congrArg Complex.re h
  simp only [sub_re, ofReal_re, zero_re] at H
  linarith

private theorem i13Norm_tau_le_four {ε : ℂ} (he : 0 ≤ ε.re) (he' : ε.re ≤ 1) {t : ℝ}
    (ht : 1 ≤ t) : ‖((t / 4 : ℝ) : ℂ) ^ (-ε)‖ ≤ 4 := by
  have hτ : 0 < t / 4 := by linarith
  rw [norm_cpow_eq_rpow_re_of_pos hτ, neg_re]
  by_cases h : 1 ≤ t / 4
  · have H := Real.rpow_le_one_of_one_le_of_nonpos h (neg_nonpos.mpr he)
    linarith
  · have H := Real.rpow_le_rpow_of_exponent_ge hτ (not_le.mp h).le
      (show -(1 : ℝ) ≤ -ε.re by linarith)
    rw [Real.rpow_neg_one] at H
    exact H.trans ((inv_le_iff_one_le_mul₀ hτ).2 (by linarith))

private theorem i13UpperRational {K : Set ℂ} (hK : IsCompact K)
    (hε : ∀ z ∈ K, z.re < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ K, ∀ δ ∈ Icc (0 : ℝ) 4,
      ‖i13Qp z δ (1 + δ)‖ ≤ B ∧ ‖i13Hb z δ‖ ≤ B := by
  let F (p : ℂ × ℝ) := ‖i13Qp p.1 p.2 (1 + p.2)‖ + ‖i13Hb p.1 p.2‖
  have hF : ContinuousOn F (K ×ˢ Icc (0 : ℝ) 4) := by
    intro p hp
    have h := hε p.1 hp.1
    have h₁ : 1 - p.1 ≠ 0 := i13RightDen_ne h (by norm_num)
    have h₂ : 2 - p.1 ≠ 0 := i13RightDen_ne h (by norm_num)
    have h₃ : 3 - p.1 ≠ 0 := i13RightDen_ne h (by norm_num)
    have hden : 32 * ((1 - p.1) * (2 - p.1) * (3 - p.1)) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)
    apply ContinuousAt.continuousWithinAt
    unfold F i13Qp i13Hb
    fun_prop
  obtain ⟨B,hB⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hF
  refine ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro z hz δ hδ
  have h := hB (z,δ) (show (z,δ) ∈ K ×ˢ Icc (0 : ℝ) 4 from ⟨hz,hδ⟩)
  have he : ‖i13Qp z δ (1 + δ)‖ + ‖i13Hb z δ‖ ≤ B := by
    simpa [F, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using h
  constructor <;> linarith [le_max_left B 1, norm_nonneg (i13Qp z δ (1 + δ)),
    norm_nonneg (i13Hb z δ)]

private theorem i13UniformThird {K : Set ℂ} (hK : IsCompact K)
    (hε : ∀ z ∈ K, z.re < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ K, ‖i13ThirdBinomial z‖ ≤ B ∧ ‖i13Q3 z‖ ≤ B := by
  let F (z : ℂ) := ‖i13ThirdBinomial z‖ + ‖i13Q3 z‖
  have hF : ContinuousOn F K := by
    intro z hz
    have h := hε z hz
    have h₁ : 1 - z ≠ 0 := i13RightDen_ne h (by norm_num)
    have h₂ : 2 - z ≠ 0 := i13RightDen_ne h (by norm_num)
    have h₃ : 3 - z ≠ 0 := i13RightDen_ne h (by norm_num)
    have hden : 8 * ((1 - z) * (2 - z) * (3 - z)) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)
    apply ContinuousAt.continuousWithinAt
    unfold F i13ThirdBinomial i13Q3
    fun_prop
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hF
  refine ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro z hz
  have he : ‖i13ThirdBinomial z‖ + ‖i13Q3 z‖ ≤ B := by
    simpa [F, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using hB z hz
  constructor <;> linarith [le_max_left B 1, norm_nonneg (i13ThirdBinomial z),
    norm_nonneg (i13Q3 z)]

/-- The subtracted bubble is uniformly of order `t⁻³` on a compact positive strip. -/
theorem norm_i13BubSub_strip_le {K : Set ℂ} (hK : IsCompact K) {b : ℝ} (hb : b < 1)
    (hb' : 1 / 2 ≤ b) (hε : ∀ z ∈ K, 0 ≤ z.re ∧ z.re ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ t : ℝ, 1 ≤ t →
      ‖i13Bub z t - i13BubAsymStrip z t‖ ≤ C / t ^ 3 := by
  have hS (z : ℂ) (hz : z ∈ K) : z.re < 1 := (hε z hz).2.trans_lt hb
  obtain ⟨B,hB,hQR⟩ := i13UpperRational hK hS
  obtain ⟨L,hL,hKQ⟩ := i13UniformThird hK hS
  let P := ∫ w in Ioo (0 : ℝ) 1, i13PsiMajorant b w
  have hP : 0 ≤ P := by
    unfold P
    refine integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun w hw => ?_)
    exact mul_nonneg (Real.rpow_nonneg hw.1.le _) (i13Phi_pos hw.2).le
  refine ⟨64 * (4 * (L * B + B) + L + 4 * L * P),
    by positivity, ?_⟩
  intro z hz t ht
  have ht0 : 0 < t := by linarith
  let δ : ℝ := 4 / t
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ4 : δ ≤ 4 := by unfold δ; rw [div_le_iff₀ ht0]; linarith
  obtain ⟨hQ,hH⟩ := hQR z hz δ ⟨hδ.le,hδ4⟩
  obtain ⟨hK',hQ3⟩ := hKQ z hz
  have hBin := norm_i13Bin3_le (c := -z) (by simp; linarith [(hε z hz).1]) hδ.le
  have hM : ‖i13M1 z δ‖ ≤ L * B + B := by
    unfold i13M1
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    change ‖i13ThirdBinomial z‖ * ‖i13Bin3 (-z) δ‖ * ‖i13Qp z δ (1 + δ)‖ +
      ‖i13Hb z δ‖ ≤ _
    have hl := mul_le_mul hK' hBin (norm_nonneg _) hL.le
    have hp := mul_le_mul (by simpa only [mul_one] using hl) hQ (norm_nonneg _) hL.le
    linarith
  have hτ := i13Norm_tau_le_four (hε z hz).1 ((hS z hz).le) ht
  have hψ := norm_i13Rpsi_strip (hε z hz).1 (hε z hz).2 hb hb' hδ
  have hψ' : ‖i13Rpsi z δ‖ ≤ δ ^ 3 * L * P := by
    refine hψ.trans (mul_le_mul_of_nonneg_right ?_ hP)
    exact mul_le_mul_of_nonneg_left hK' (by positivity)
  rw [i13Bub_sub_asym_eq_strip (hS z hz) ht0]
  change ‖(δ : ℂ) ^ 3 * (((t / 4 : ℝ) : ℂ) ^ (-z) * i13M1 z δ - i13Q3 z) +
      ((t / 4 : ℝ) : ℂ) ^ (-z) * i13Rpsi z δ‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hδ.le, norm_mul]
  have hfirst : ‖((t / 4 : ℝ) : ℂ) ^ (-z) * i13M1 z δ - i13Q3 z‖ ≤
      4 * (L * B + B) + L := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ hQ3)
    rw [norm_mul]
    exact mul_le_mul hτ hM (norm_nonneg _) (by norm_num)
  refine (add_le_add (mul_le_mul_of_nonneg_left hfirst (by positivity))
    (mul_le_mul hτ hψ' (norm_nonneg _) (by norm_num))).trans ?_
  unfold δ
  ring_nf
  rfl

/-- On the positive strip the undotted bubble has norm at most one. -/
theorem norm_i13Bub_le_one_of_re_nonneg {ε : ℂ} (he : 0 ≤ ε.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖i13Bub ε t‖ ≤ 1 := by
  unfold i13Bub
  have H := norm_setIntegral_le_of_norm_le_const (s := Ioo (0 : ℝ) 1)
    (measure_Ioo_lt_top (μ := volume) (a := (0 : ℝ)) (b := 1)) (C := 1)
    (f := fun x : ℝ => ((1 + x * (1 - x) * t : ℝ) : ℂ) ^ (-ε)) (fun x hx => by
      have h : 1 ≤ 1 + x * (1 - x) * t :=
        le_add_of_nonneg_right (mul_nonneg (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)) ht)
      rw [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le h), neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos h (neg_nonpos.mpr he))
  simpa [Real.volume_real_Ioo_of_le zero_le_one] using H

end QED.ThreeLoopD
