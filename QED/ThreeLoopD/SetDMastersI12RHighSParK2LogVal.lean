/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSParK2EParts
import QED.ThreeLoopE.SetEMastersI10KabVal
import QED.ThreeLoopE.SetEMastersI4P2MElementary
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Set (d), master `I₁₂`: the two parameter-free logarithmic moments

After splitting `log (1 - σ²) = log (1 - σ) + log (1 + σ)`, the two affine changes of
variable and symmetry reduce the moments to elementary logarithms on `(0, 1)`.
-/

public section

open Real Set MeasureTheory

namespace QED.ThreeLoopD

open QED.Polylog.ParamHPL

private theorem i12HSQK2Log_affine_sum {F : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 1) :
    (∫ σ in (0 : ℝ)..1, F ((-1 / 2) * σ + 1 / 2) + F ((1 / 2) * σ + 1 / 2)) =
      2 * ∫ r in (0 : ℝ)..1, F r := by
  have hh : (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; norm_num
  have hl := hF.mono_set (uIcc_subset_uIcc_left hh)
  have hr := hF.mono_set (uIcc_subset_uIcc_right hh)
  have h₁ : IntervalIntegrable (fun σ : ℝ => F ((-1 / 2) * σ + 1 / 2)) volume 0 1 := by
    have hi := (hl.symm.comp_sub_left (1 / 2)).comp_mul_left (c := 1 / 2)
    norm_num at hi
    convert hi using 1
    ext σ
    congr 1
    ring
  have h₂ : IntervalIntegrable (fun σ : ℝ => F ((1 / 2) * σ + 1 / 2)) volume 0 1 := by
    have hi := (hr.comp_add_right (1 / 2)).comp_mul_left (c := 1 / 2)
    norm_num at hi
    exact hi
  rw [intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_comp_mul_add F (by norm_num : (-1 / 2 : ℝ) ≠ 0),
    intervalIntegral.integral_comp_mul_add F (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  norm_num [smul_eq_mul]
  rw [intervalIntegral.integral_symm (f := F) 0 (1 / 2), mul_neg, neg_neg, ← mul_add,
    intervalIntegral.integral_add_adjacent_intervals hl hr]

private theorem i12HSQK2Log_affine_pow_integrable (n : ℕ) :
    IntervalIntegrable (fun r : ℝ => log (2 * r) ^ n) volume 0 1 := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
  refine integrableOn_Ioo_of_abs_le_logs i12HSQK_log_two_nonneg zero_le_one n
    ((continuousOn_of_forall_continuousAt fun r hr => ?_).aestronglyMeasurable
      measurableSet_Ioo) (fun r hr => ?_)
  · have hh : 2 * r ≠ 0 := mul_ne_zero (by norm_num) hr.1.ne'
    fun_prop (disch := assumption)
  · rw [abs_pow, one_mul, log_mul (by norm_num) hr.1.ne']
    apply pow_le_pow_left₀ (abs_nonneg _) _ n
    exact (abs_add_le _ _).trans (by
      rw [abs_of_nonneg i12HSQK_log_two_nonneg]
      exact le_add_of_nonneg_right (abs_nonneg _))

private theorem i12HSQK2Log_affine_pow (n : ℕ) :
    (∫ σ in Ioo (0 : ℝ) 1, log (1 - σ) ^ n + log (1 + σ) ^ n) =
      2 * ∫ r in Ioo (0 : ℝ) 1, log (2 * r) ^ n := by
  have he : ∀ σ : ℝ, 2 * ((-1 / 2) * σ + 1 / 2) = 1 - σ := fun _ => by ring
  have he' : ∀ σ : ℝ, 2 * ((1 / 2) * σ + 1 / 2) = 1 + σ := fun _ => by ring
  have h := i12HSQK2Log_affine_sum (i12HSQK2Log_affine_pow_integrable n)
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    he, he'] at h
  exact h

private theorem i12HSQK2Log_split {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    log (1 - σ ^ 2) = log (1 - σ) + log (1 + σ) := by
  rw [show 1 - σ ^ 2 = (1 - σ) * (1 + σ) by ring,
    log_mul (sub_pos.mpr hσ.2).ne' (by linarith [hσ.1])]

private theorem i12HSQK2Log_basic :
    (∫ r in Ioo (0 : ℝ) 1, log r) = -1 ∧
      (∫ r in Ioo (0 : ℝ) 1, log (1 - r)) = -1 := by
  constructor
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_log]
    simp
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left (fun r => log r) 1]
    norm_num [integral_log]

/-- First moment of `log (1 - σ²)`. -/
theorem integral_i12HSQK2LogT :
    (∫ σ in Ioo (0 : ℝ) 1, log (1 - σ ^ 2)) = 2 * log 2 - 2 := by
  rw [setIntegral_congr_fun measurableSet_Ioo (fun σ hσ => i12HSQK2Log_split hσ)]
  have he := i12HSQK2Log_affine_pow 1
  simp only [pow_one] at he
  rw [he, setIntegral_congr_fun measurableSet_Ioo (g := fun r => log 2 + log r)
    (fun r hr => log_mul two_ne_zero hr.1.ne')]
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1))
  rw [integral_add (integrableOn_const (by simp)) hi, i12HSQK2Log_basic.1]
  simp only [setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
    ENNReal.toReal_one, one_smul]
  ring

private theorem i12HSQK2Log_cross :
    IntegrableOn (fun σ : ℝ => log (1 - σ) * log (1 + σ)) (Ioo 0 1) ∧
      (∫ σ in Ioo (0 : ℝ) 1, log (1 - σ) * log (1 + σ)) =
        log 2 ^ 2 - 2 * log 2 + 2 - π ^ 2 / 6 := by
  let G : ℝ → ℝ := fun r => log (2 * r) * log (2 * (1 - r))
  have hI : IntervalIntegrable G volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
    refine integrableOn_Ioo_of_abs_le_logs i12HSQK_log_two_nonneg zero_le_one 2
      ((continuousOn_of_forall_continuousAt fun r hr => ?_).aestronglyMeasurable
        measurableSet_Ioo) (fun r hr => ?_)
    · have h₁ : 2 * r ≠ 0 := mul_ne_zero two_ne_zero hr.1.ne'
      have h₂ : 2 * (1 - r) ≠ 0 := mul_ne_zero two_ne_zero (sub_pos.mpr hr.2).ne'
      dsimp [G]
      fun_prop (disch := assumption)
    · dsimp [G]
      rw [one_mul, abs_mul, log_mul two_ne_zero hr.1.ne',
        log_mul two_ne_zero (sub_pos.mpr hr.2).ne', sq]
      apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
      · exact (abs_add_le _ _).trans (by
          rw [abs_of_nonneg i12HSQK_log_two_nonneg]
          exact le_add_of_nonneg_right (abs_nonneg _))
      · exact (abs_add_le _ _).trans (by
          rw [abs_of_nonneg i12HSQK_log_two_nonneg]
          linarith [abs_nonneg (log r)])
  have hhalf : (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; norm_num
  have hl := hI.mono_set (uIcc_subset_uIcc_left hhalf)
  have hr := hI.mono_set (uIcc_subset_uIcc_right hhalf)
  have h₁ : IntervalIntegrable (fun σ : ℝ => G ((-1 / 2) * σ + 1 / 2)) volume 0 1 := by
    have hh := (hl.symm.comp_sub_left (1 / 2)).comp_mul_left (c := 1 / 2)
    norm_num at hh
    convert hh using 1
    ext σ
    congr 1
    ring
  have hG : ∀ σ : ℝ, G ((-1 / 2) * σ + 1 / 2) = log (1 - σ) * log (1 + σ) := by
    intro σ
    dsimp [G]
    rw [show 2 * ((-1 / 2) * σ + 1 / 2) = 1 - σ by ring,
      show 2 * (1 - ((-1 / 2) * σ + 1 / 2)) = 1 + σ by ring]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (by simpa only [hG] using h₁), ?_⟩
  have hsymm : (∫ r in (0 : ℝ)..(1 / 2), G r) = ∫ r in (1 / 2 : ℝ)..1, G r := by
    have hs : ∀ r : ℝ, G (1 - r) = G r := by
      intro r
      dsimp [G]
      rw [sub_sub_cancel, mul_comm]
    have h := intervalIntegral.integral_comp_sub_left G 1 (a := 0) (b := 1 / 2)
    simp only [hs, sub_zero, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
    exact h
  have he : (∫ σ in (0 : ℝ)..1, G ((-1 / 2) * σ + 1 / 2)) = ∫ r in (0 : ℝ)..1, G r := by
    rw [intervalIntegral.integral_comp_mul_add G (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
    norm_num [smul_eq_mul]
    rw [intervalIntegral.integral_symm (f := G) 0 (1 / 2), mul_neg, neg_neg,
      ← intervalIntegral.integral_add_adjacent_intervals hl hr, ← hsymm]
    ring
  simp only [hG, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at he
  rw [he]
  have hEq : ∀ r ∈ Ioo (0 : ℝ) 1, G r =
      log 2 ^ 2 + log 2 * log r + log 2 * log (1 - r) + log r * log (1 - r) := by
    intro r hr
    dsimp [G]
    rw [log_mul two_ne_zero hr.1.ne', log_mul two_ne_zero (sub_pos.mpr hr.2).ne']
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hEq]
  have hlog := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1))
  have hlog'' : IntegrableOn (fun r : ℝ => log (1 - r)) (Ioo 0 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    simpa using (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 0)).comp_sub_left 1
  obtain ⟨hi, hv⟩ := QED.ThreeLoopE.intervalIntegrable_and_integral_log_mul_log_one_sub
  have hprod := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hi
  have hconst : IntegrableOn (fun _ : ℝ => log 2 ^ 2) (Ioo 0 1) := integrableOn_const (by simp)
  have hi₁ : IntegrableOn (fun r : ℝ => log 2 ^ 2 + log 2 * log r) (Ioo 0 1) :=
    hconst.add (hlog.const_mul _)
  have hi₂ : IntegrableOn (fun r : ℝ => log 2 ^ 2 + log 2 * log r + log 2 * log (1 - r))
      (Ioo 0 1) := hi₁.add (hlog''.const_mul _)
  rw [integral_add hi₂ hprod, integral_add hi₁ (hlog''.const_mul _),
    integral_add hconst (hlog.const_mul _)]
  simp only [integral_const_mul, i12HSQK2Log_basic.1, i12HSQK2Log_basic.2, setIntegral_const,
    measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hv
  rw [hv]
  ring

/-- Second moment of `log (1 - σ²)`. -/
theorem integral_i12HSQK2LogTSq :
    (∫ σ in Ioo (0 : ℝ) 1, log (1 - σ ^ 2) ^ 2) =
      (2 * log 2 - 2) ^ 2 + 4 - π ^ 2 / 3 := by
  have hEq : ∀ σ ∈ Ioo (0 : ℝ) 1, log (1 - σ ^ 2) ^ 2 =
      (log (1 - σ) ^ 2 + log (1 + σ) ^ 2) + 2 * (log (1 - σ) * log (1 + σ)) := by
    intro σ hσ
    rw [i12HSQK2Log_split hσ]
    ring
  have hi₀ : IntegrableOn (fun σ : ℝ => log (1 - σ) ^ 2 + log (1 + σ) ^ 2) (Ioo 0 1) := by
    refine integrableOn_Ioo_of_abs_le_logs i12HSQK_log_two_nonneg (by norm_num : (0 : ℝ) ≤ 2) 2
      ((continuousOn_of_forall_continuousAt fun σ hσ => ?_).aestronglyMeasurable
        measurableSet_Ioo) (fun σ hσ => ?_)
    · have h₁ := (sub_pos.mpr hσ.2).ne'
      have h₂ : 1 + σ ≠ 0 := by linarith [hσ.1]
      fun_prop (disch := assumption)
    · have hB : 0 ≤ log 2 + |log σ| + |log (1 - σ)| := by
        have := i12HSQK_log_two_nonneg
        positivity
      have h₁ : 0 ≤ log (1 + σ) := log_nonneg (by linarith [hσ.1])
      have h₂ : log (1 + σ) ≤ log 2 := log_le_log (by linarith [hσ.1]) (by linarith [hσ.2])
      have h₃ : |log (1 + σ)| ≤ log 2 + |log σ| + |log (1 - σ)| := by
        rw [abs_of_nonneg h₁]
        linarith [abs_nonneg (log σ), abs_nonneg (log (1 - σ))]
      have h₄ : |log (1 - σ)| ≤ log 2 + |log σ| + |log (1 - σ)| := by
        linarith [i12HSQK_log_two_nonneg, abs_nonneg (log σ)]
      rw [abs_of_nonneg (by positivity)]
      have h := add_le_add (pow_le_pow_left₀ (abs_nonneg _) h₄ 2)
        (pow_le_pow_left₀ (abs_nonneg _) h₃ 2)
      simpa only [sq_abs, two_mul] using h
  rw [setIntegral_congr_fun measurableSet_Ioo hEq, integral_add hi₀
    (i12HSQK2Log_cross.1.const_mul 2), integral_const_mul, i12HSQK2Log_cross.2,
    i12HSQK2Log_affine_pow 2]
  have he : ∀ r ∈ Ioo (0 : ℝ) 1, log (2 * r) ^ 2 =
      log 2 ^ 2 + 2 * log 2 * log r + log r ^ 2 := by
    intro r hr
    rw [log_mul two_ne_zero hr.1.ne']
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo he]
  have hlog := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1))
  have hsq : IntegrableOn (fun r : ℝ => log r ^ 2) (Ioo 0 1) := by
    refine integrableOn_Ioo_of_abs_le_logs zero_le_one zero_le_one 2
      ((continuousOn_of_forall_continuousAt fun r hr => ?_).aestronglyMeasurable
        measurableSet_Ioo) (fun r _ => ?_)
    · have hn := hr.1.ne'
      fun_prop (disch := assumption)
    · rw [abs_pow, one_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        linarith [abs_nonneg (log (1 - r))]) 2
  have hconst : IntegrableOn (fun _ : ℝ => log 2 ^ 2) (Ioo 0 1) := integrableOn_const (by simp)
  have hi : IntegrableOn (fun r : ℝ => log 2 ^ 2 + 2 * log 2 * log r) (Ioo 0 1) :=
    hconst.add (hlog.const_mul _)
  rw [integral_add hi hsq, integral_add hconst (hlog.const_mul _), integral_const_mul,
    i12HSQK2Log_basic.1, QED.ThreeLoopE.i4P2_integral_log_sq_unit]
  simp only [setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
    ENNReal.toReal_one, one_smul]
  ring

end QED.ThreeLoopD
