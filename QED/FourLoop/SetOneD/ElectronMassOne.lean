/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronFrame
import QED.FourLoop.SetOneD.ElectronRays
import QED.ThreeLoopE.SetECtDensOne
import QED.ThreeLoopE.SetEOneWard
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first mass counterterm without its leading term

`massOne` is minus a quarter of the integral of `massKernel` over one electron parameter
(`massOne_eq`). Its leading term for a small photon parameter `t` is `-massLead t`, with
`massLead t = 3 exp (-t) / (4 t)`; the rest is `-massRest t`.

* `massRest_measurable`: the rest is measurable on the positive axis;
* `massRest_bound`: it is at most `4 * logMajor (1 / 2)`, so it is integrable at zero and at
  infinity;
* `massRest_integrable`: it is integrable also with the factor `1 + |log t|`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open QED.ThreeLoopE QED.ThreeLoopE.OneFix QED.ThreeLoopE.OneBlock

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-- The leading term of minus the first mass counterterm for a small photon parameter. -/
def massLead (t : ℝ) : ℝ := 3 * exp (-t) / (4 * t)

/-- Minus the first mass counterterm, without its leading term. -/
def massRest (t : ℝ) : ℝ := -massOne t - massLead t

/-- The integrand of minus four times the first mass counterterm in the photon parameter `t` and
the electron parameter `b`. -/
def massKernel (t b : ℝ) : ℝ := (2 * t + 4 * b) / (t + b) ^ 3 * exp (-(b ^ 2 / (t + b)))

/-- **The first mass counterterm** as an integral over the electron parameter. -/
theorem massOne_eq {t : ℝ} (ht : 0 < t) : massOne t = -(∫ b in Ioi 0, massKernel t b) / 4 := by
  have h := ctS₁_eq (d := 4) four_pos ht
  rw [show ((4 : ℝ) : ℂ) = 4 by norm_num] at h
  have e : ∫ b in Ioi 0, (2 + (4 - 2) * (b / (t + b))) * oneW 4 t b =
      ∫ b in Ioi 0, massKernel t b := by
    refine setIntegral_congr_fun measurableSet_Ioi fun b (hb : 0 < b) => ?_
    have hu : 0 < t + b := add_pos ht hb
    have h2 : (t + b) ^ (-(4 / 2) : ℝ) = ((t + b) ^ 2)⁻¹ := by
      rw [rpow_neg hu.le, show (4 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
    simp only [oneW, massKernel, h2]
    field_simp
    ring
  rw [massOne, h, Complex.ofReal_re, m1Fix_eq four_pos ht, e]
  ring

theorem massRest_eq {t : ℝ} (ht : 0 < t) :
    massRest t = ((∫ b in Ioi 0, massKernel t b) - 3 * exp (-t) / t) / 4 := by
  rw [massRest, massLead, massOne_eq ht]
  field_simp

/-! ### Measurability -/

theorem massRest_measurable :
    AEStronglyMeasurable massRest (volume.restrict (Ioi 0)) := by
  have hk : StronglyMeasurable fun p : ℝ × ℝ => massKernel p.1 p.2 := by
    refine Measurable.stronglyMeasurable ?_
    unfold massKernel
    fun_prop
  have h1 : StronglyMeasurable fun t : ℝ => ∫ b in Ioi 0, massKernel t b :=
    hk.integral_prod_right (ν := volume.restrict (Ioi 0))
  have h2 : Measurable fun t : ℝ => 3 * exp (-t) / t := by fun_prop
  refine (((h1.measurable.sub h2).div_const 4).aestronglyMeasurable).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (massRest_eq ht).symm

/-! ### The kernel -/

section Kernel
variable {t b : ℝ}

theorem ratio_le (ht : 0 < t) (hb : 0 < b) : (2 * t + 4 * b) / (t + b) ^ 3 ≤ 4 / (t + b) ^ 2 := by
  have hu : 0 < t + b := add_pos ht hb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ (t + b) ^ 2 * (2 * t) := by positivity
  nlinarith

theorem massKernel_nonneg (ht : 0 < t) (hb : 0 < b) : 0 ≤ massKernel t b := by
  unfold massKernel; positivity

private theorem tendsto_shift (t : ℝ) : Tendsto (fun b : ℝ => t + b) atTop atTop :=
  tendsto_atTop_add_const_left _ _ tendsto_id

/-- The integral of the kernel without the exponential. -/
theorem ratio_integral (ht : 0 < t) :
    IntegrableOn (fun b => (2 * t + 4 * b) / (t + b) ^ 3) (Ioi 0) ∧
      ∫ b in Ioi 0, (2 * t + 4 * b) / (t + b) ^ 3 = 3 / t := by
  have hd : ∀ b ∈ Ici (0 : ℝ), HasDerivAt (fun b => t * ((t + b)⁻¹) ^ 2 - 4 * (t + b)⁻¹)
      ((2 * t + 4 * b) / (t + b) ^ 3) b := by
    intro b (hb : 0 ≤ b)
    have hu : t + b ≠ 0 := by positivity
    have h1 : HasDerivAt (fun b : ℝ => (t + b)⁻¹) (-1 / (t + b) ^ 2) b :=
      ((hasDerivAt_id' b).const_add t).inv hu
    have h2 := ((h1.pow 2).const_mul t).sub (h1.const_mul 4)
    refine h2.congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    field_simp
    ring
  have hl : Tendsto (fun b => t * ((t + b)⁻¹) ^ 2 - 4 * (t + b)⁻¹) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_shift t)
    simpa using ((h.pow 2).const_mul t).sub (h.const_mul 4)
  have hn : ∀ b ∈ Ioi (0 : ℝ), 0 ≤ (2 * t + 4 * b) / (t + b) ^ 3 := by
    intro b (hb : 0 < b); positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hl]
  field_simp
  ring

/-- The integral of `4 (t + b) ^ (-3 / 2)`, written with a square root. -/
theorem root_integral (ht : 0 < t) :
    IntegrableOn (fun b => 4 / (t + b) ^ 2 * √(t + b)) (Ioi 0) ∧
      ∫ b in Ioi 0, 4 / (t + b) ^ 2 * √(t + b) = 8 / √t := by
  have hd : ∀ b ∈ Ici (0 : ℝ), HasDerivAt (fun b => -(8 * (√(t + b))⁻¹))
      (4 / (t + b) ^ 2 * √(t + b)) b := by
    intro b (hb : 0 ≤ b)
    have hu : 0 < t + b := by positivity
    have hs : 0 < √(t + b) := sqrt_pos.mpr hu
    have h1 : HasDerivAt (fun b : ℝ => √(t + b)) (1 / (2 * √(t + b))) b :=
      ((hasDerivAt_id' b).const_add t).sqrt hu.ne'
    refine ((h1.inv hs.ne').const_mul 8).neg.congr_deriv ?_
    have h2 : (t + b) ^ 2 = √(t + b) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt hu.le]
    rw [h2]
    field_simp
    ring
  have hl : Tendsto (fun b => -(8 * (√(t + b))⁻¹)) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp (tendsto_shift t))
    simpa using (h.const_mul 8).neg
  have hn : ∀ b ∈ Ioi (0 : ℝ), 0 ≤ 4 / (t + b) ^ 2 * √(t + b) := by
    intro b _; positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hl, add_zero]
  ring

theorem massKernel_integrable (ht : 0 < t) : IntegrableOn (massKernel t) (Ioi 0) := by
  refine (ratio_integral ht).1.mono' (Measurable.aestronglyMeasurable (by
    unfold massKernel; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with b (hb : 0 < b)
  rw [norm_of_nonneg (massKernel_nonneg ht hb)]
  have hu : 0 < t + b := add_pos ht hb
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by
    have : 0 ≤ b ^ 2 / (t + b) := by positivity
    linarith))

/-- The loss by the exponential, for a small photon parameter. -/
theorem loss_le (ht : 0 < t) (hb : 0 < b) :
    (2 * t + 4 * b) / (t + b) ^ 3 - massKernel t b ≤ 4 / (t + b) ^ 2 * √(t + b) := by
  have hu : 0 < t + b := add_pos ht hb
  have hz : b ^ 2 / (t + b) ≤ t + b := by
    rw [div_le_iff₀ hu]
    nlinarith [mul_pos ht hb, sq_nonneg t]
  have h1 : 1 - exp (-(b ^ 2 / (t + b))) ≤ √(t + b) := by
    have a1 := add_one_le_exp (-(b ^ 2 / (t + b)))
    have a2 := exp_pos (-(b ^ 2 / (t + b)))
    rcases le_total 1 (t + b) with h | h
    · linarith [one_le_sqrt.mpr h]
    · have := le_sqrt_of_sq_le (show (t + b) ^ 2 ≤ t + b by nlinarith)
      linarith
  have h0 : 0 ≤ 1 - exp (-(b ^ 2 / (t + b))) := by
    have : exp (-(b ^ 2 / (t + b))) ≤ 1 := exp_le_one_iff.mpr (by
      have : 0 ≤ b ^ 2 / (t + b) := by positivity
      linarith)
    linarith
  calc _ = (2 * t + 4 * b) / (t + b) ^ 3 * (1 - exp (-(b ^ 2 / (t + b)))) := by
        rw [massKernel]; ring
    _ ≤ _ := mul_le_mul (ratio_le ht hb) h1 h0 (by positivity)

/-- The kernel for a large photon parameter. -/
theorem massKernel_le (ht : 0 < t) (hb : 0 < b) : massKernel t b ≤
    4 / t ^ 2 * (exp (-(2 * t)⁻¹ * b ^ 2) + exp (-(1 / 2) * b)) := by
  have hu : 0 < t + b := add_pos ht hb
  have h1 : (2 * t + 4 * b) / (t + b) ^ 3 ≤ 4 / t ^ 2 :=
    (ratio_le ht hb).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ ht.le (by linarith) 2))
  refine mul_le_mul h1 ?_ (exp_pos _).le (by positivity)
  rcases le_total b t with h | h
  · refine (exp_le_exp.mpr ?_).trans (le_add_of_nonneg_right (exp_pos _).le)
    rw [neg_mul, neg_le_neg_iff, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (by positivity) hu (by linarith)
  · refine (exp_le_exp.mpr ?_).trans (le_add_of_nonneg_left (exp_pos _).le)
    rw [neg_mul, neg_le_neg_iff, le_div_iff₀ hu]
    nlinarith

end Kernel

/-! ### The bound -/

/-- **The rest is at most `4 t⁻¹ min (t, 1 / t) ^ (1 / 2)`.** -/
theorem massRest_bound {t : ℝ} (ht : 0 < t) : |massRest t| ≤ 4 * logMajor (1 / 2) t := by
  have hs : 0 < √t := sqrt_pos.mpr ht
  have hq : √t ^ 2 = t := sq_sqrt ht.le
  rw [massRest_eq ht, abs_div, abs_of_pos (four_pos (α := ℝ)), div_le_iff₀ four_pos]
  rcases le_total t 1 with h1 | h1
  · have hm : logMajor (1 / 2) t = (√t)⁻¹ := by
      rw [logMajor, min_eq_left (h1.trans ((one_le_inv₀ ht).mpr h1)), ← sqrt_eq_rpow]
      nth_rewrite 1 [← hq]
      field_simp
    have hr := ratio_integral ht
    have hk := massKernel_integrable ht
    have a1 : (∫ b in Ioi 0, ((2 * t + 4 * b) / (t + b) ^ 3 - massKernel t b)) ≤ 8 / √t := by
      rw [← (root_integral ht).2]
      exact setIntegral_mono_on (hr.1.sub hk) (root_integral ht).1 measurableSet_Ioi
        fun b hb => loss_le ht hb
    have a2 : 0 ≤ ∫ b in Ioi 0, ((2 * t + 4 * b) / (t + b) ^ 3 - massKernel t b) := by
      refine setIntegral_nonneg measurableSet_Ioi fun b (hb : 0 < b) => ?_
      have hu : 0 < t + b := add_pos ht hb
      rw [sub_nonneg]
      exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by
        have : 0 ≤ b ^ 2 / (t + b) := by positivity
        linarith))
    rw [integral_sub hr.1 hk, hr.2] at a1 a2
    have a3 : 3 * exp (-t) / t ≤ 3 / t :=
      div_le_div_of_nonneg_right (by linarith [exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)]) ht.le
    have a4 : 3 / t - 3 ≤ 3 * exp (-t) / t := by
      rw [div_sub' ht.ne', div_le_div_iff_of_pos_right ht]
      linarith [add_one_le_exp (-t)]
    have a5 : 1 ≤ (√t)⁻¹ := (one_le_inv₀ hs).mpr (sqrt_le_one.mpr h1)
    rw [div_eq_mul_inv 8] at a1
    rw [hm, abs_le]
    constructor <;> linarith
  · have hm : logMajor (1 / 2) t = √t / t ^ 2 := by
      rw [logMajor, min_eq_right ((inv_le_one_of_one_le₀ h1).trans h1), ← sqrt_eq_rpow, sqrt_inv]
      field_simp
      exact hq.symm
    have b1 : 1 ≤ √t := one_le_sqrt.mpr h1
    have hg := integrable_exp_neg_mul_sq (b := (2 * t)⁻¹) (by positivity)
    have he : IntegrableOn (fun b : ℝ => exp (-(1 / 2) * b)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by norm_num) 0
    have g1 : ∫ b in Ioi 0, exp (-(2 * t)⁻¹ * b ^ 2) ≤ 3 / 2 * √t := by
      rw [integral_gaussian_Ioi, div_inv_eq_mul]
      have : √(π * (2 * t)) ≤ 3 * √t := by
        refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, hq]
        nlinarith [pi_lt_four]
      linarith
    have g2 : ∫ b in Ioi 0, exp (-(1 / 2) * b) = 2 := by
      rw [integral_exp_mul_Ioi (by norm_num)]
      norm_num
    have a1 : ∫ b in Ioi 0, massKernel t b ≤ 4 / t ^ 2 * (3 / 2 * √t + 2) := by
      refine (setIntegral_mono_on (massKernel_integrable ht)
        ((hg.integrableOn.add he).const_mul _) measurableSet_Ioi
          fun b hb => massKernel_le ht hb).trans ?_
      rw [integral_const_mul, integral_add' hg.integrableOn he, g2]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have a2 : 0 ≤ ∫ b in Ioi 0, massKernel t b :=
      setIntegral_nonneg measurableSet_Ioi fun b hb => massKernel_nonneg ht hb
    have a3 : 3 * exp (-t) / t ≤ 3 * (√t / t ^ 2) := by
      have h3 : t * exp (-t) ≤ 1 := by
        rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos t)]
        linarith [add_one_le_exp t]
      rw [← mul_div_assoc, div_le_div_iff₀ ht (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h3 ht.le]
    have a4 : 0 ≤ 3 * exp (-t) / t := by positivity
    have a5 : 4 / t ^ 2 * (3 / 2 * √t + 2) ≤ 14 * (√t / t ^ 2) := by
      rw [div_mul_eq_mul_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have a6 : 0 ≤ √t / t ^ 2 := by positivity
    rw [hm, abs_le]
    constructor <;> linarith

/-! ### Integrability -/

/-- A logarithm costs a part of the exponent. -/
theorem log_mul_logMajor {t : ℝ} (ht : 0 < t) :
    (1 + |log t|) * logMajor (1 / 2) t ≤ 5 * logMajor (1 / 4) t := by
  have hi : 0 < t⁻¹ := inv_pos.mpr ht
  set m := min t t⁻¹ with hmdef
  have hm : 0 < m := lt_min ht hi
  have hm1 : m ≤ 1 := by
    rcases le_total t 1 with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (inv_le_one_of_one_le₀ h)
  have hl : |log t| = log m⁻¹ := by
    rcases le_total t 1 with h | h
    · rw [hmdef, min_eq_left (h.trans ((one_le_inv₀ ht).mpr h)), log_inv,
        abs_of_nonpos (log_nonpos ht.le h)]
    · rw [hmdef, min_eq_right ((inv_le_one_of_one_le₀ h).trans h), inv_inv,
        abs_of_nonneg (log_nonneg h)]
  have h1 : log m⁻¹ ≤ m⁻¹ ^ (1 / 4 : ℝ) / (1 / 4) :=
    log_le_rpow_div (inv_pos.mpr hm).le (by norm_num)
  have h2 : 1 ≤ m⁻¹ ^ (1 / 4 : ℝ) := one_le_rpow ((one_le_inv₀ hm).mpr hm1) (by norm_num)
  have h3 : m⁻¹ ^ (1 / 4 : ℝ) * m ^ (1 / 2 : ℝ) = m ^ (1 / 4 : ℝ) := by
    rw [inv_rpow hm.le, ← rpow_neg hm.le, ← rpow_add hm]
    norm_num
  have h4 : 0 < m ^ (1 / 2 : ℝ) := rpow_pos_of_pos hm _
  have h5 : (1 + |log t|) * m ^ (1 / 2 : ℝ) ≤ 5 * m ^ (1 / 4 : ℝ) := by
    rw [← h3, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by rw [hl]; linarith) h4.le
  calc _ = t⁻¹ * ((1 + |log t|) * m ^ (1 / 2 : ℝ)) := by rw [logMajor]; ring
    _ ≤ t⁻¹ * (5 * m ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left h5 hi.le
    _ = _ := by rw [logMajor]; ring

/-- **The rest is integrable** over the photon parameter, also with a logarithm. -/
theorem massRest_integrable :
    IntegrableOn (fun t => |massRest t| * (1 + |log t|)) (Ioi 0) := by
  have hm : Measurable fun t : ℝ => 1 + |log t| :=
    measurable_const.add (continuous_abs.measurable.comp measurable_log)
  refine ((logMajor_integrable (δ := 1 / 4) (by norm_num)).const_mul 20).mono'
    ((continuous_abs.comp_aestronglyMeasurable massRest_measurable).mul
      hm.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have h0 : 0 ≤ 1 + |log t| := by positivity
  rw [norm_of_nonneg (mul_nonneg (abs_nonneg _) h0)]
  calc _ ≤ 4 * logMajor (1 / 2) t * (1 + |log t|) :=
        mul_le_mul_of_nonneg_right (massRest_bound ht) h0
    _ = 4 * ((1 + |log t|) * logMajor (1 / 2) t) := by ring
    _ ≤ 4 * (5 * logMajor (1 / 4) t) := by linarith [log_mul_logMajor ht]
    _ = _ := by ring

/-- The rest itself is integrable. -/
theorem massRest_integrable_self : IntegrableOn massRest (Ioi 0) := by
  refine massRest_integrable.mono' massRest_measurable (ae_of_all _ fun t => ?_)
  rw [norm_eq_abs]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg (log t)])

end

end QED.FourLoop.QuenchedLoop.Electron

end
