/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenPhoton
public import QED.FourLoop.SetThree.CounterJoinShare
import QED.FourLoop.SetOneD.ElectronMassOne
import QED.ThreeLoopE.SetECtDensOne
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Group IV(c): the counterterms of the open line

`waveOne` and `massOne` are the densities of the first charge counterterm and of the first mass
shift of the electron in the parameter `s` of the photon.

* `waveOne_level`: the counterterms `d₁ = d₂` at level `0` are the integral of `waveOne`;
* `waveOne_zero`: `waveOne s` is `-1 / (4 s)` for small `s`, up to `s ^ (-1 / 2)`;
* `waveOne_top`: `waveOne s` is `1 / (2 s)` for large `s`, up to `s ^ (-3 / 2)`. This term gives the
  logarithm of the photon mass;
* `massOne_bound`: `massOne s` is `-3 / (4 s)` for small `s`, and at most of order `s ^ (-3 / 2)`
  for large `s`. The mass shift has no logarithm of the photon mass.

The value for large `s` comes from an integration by parts: the leading part of the integrand is the
derivative of `-2 / (s + f) * exp (-(f ^ 2 / (s + f)))` in the electron parameter `f`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open QED.WickModel QED.OrderNine
open QED.ThreeLoopE QED.ThreeLoopE.OneBlock
open QED.ChainPilot.KS (Physical)
open QED.FourLoop.QuenchedLoop (massOne)

namespace QED.FourLoop.OpenPhoton

/-! ### The kernel -/

/-- The integrand of `4 * waveOne b` in the electron parameter `f`. -/
noncomputable def waveKernel (b f : ℝ) : ℝ :=
  b / (b + f) ^ 3 * (4 * f + 4 * (f ^ 2 / (b + f)) - 2) * exp (-(f ^ 2 / (b + f)))

/-- `waveOne` as an integral over the electron parameter. -/
theorem waveOne_eq (b : ℝ) (hb : 0 < b) : waveOne b = (∫ f in Ioi 0, waveKernel b f) / 4 := by
  rw [waveOne, zFix]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun f (hf : 0 < f) => ?_
  have hu : 0 < b + f := add_pos hb hf
  have h2 : (b + f) ^ (-(4 / 2) : ℝ) = ((b + f) ^ 2)⁻¹ := by
    rw [rpow_neg hu.le, show (4 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  simp only [OneFix.oneW, waveKernel, h2]
  field_simp
  ring

section Kernel
variable {b f : ℝ}

/-- The exponent is at most `f`. -/
theorem slack_le (hb : 0 < b) (hf : 0 < f) : 0 ≤ f ^ 2 / (b + f) ∧ f ^ 2 / (b + f) ≤ f := by
  have hu : 0 < b + f := add_pos hb hf
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hu]
  nlinarith [mul_pos hb hf]

private theorem tendsto_shift (b : ℝ) : Tendsto (fun f : ℝ => b + f) atTop atTop :=
  tendsto_atTop_add_const_left _ _ tendsto_id

/-- The integral of `(b + f) ^ (-2)`. -/
theorem square_integral (hb : 0 < b) : IntegrableOn (fun f => 1 / (b + f) ^ 2) (Ioi 0) ∧
    ∫ f in Ioi 0, 1 / (b + f) ^ 2 = 1 / b := by
  have hd : ∀ f ∈ Ici (0 : ℝ), HasDerivAt (fun f => -(b + f)⁻¹) (1 / (b + f) ^ 2) f := by
    intro f (hf : 0 ≤ f)
    have hu : b + f ≠ 0 := by positivity
    refine (((hasDerivAt_id' f).const_add b).inv hu).neg.congr_deriv ?_
    rw [neg_div, neg_neg]
  have hl : Tendsto (fun f => -(b + f)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_shift b)).neg
  have hn : ∀ f ∈ Ioi (0 : ℝ), 0 ≤ 1 / (b + f) ^ 2 := fun f _ => by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hl]
  simp

/-- The integral of `(b + f) ^ (-3)`. -/
theorem cube_integral (hb : 0 < b) : IntegrableOn (fun f => 1 / (b + f) ^ 3) (Ioi 0) ∧
    ∫ f in Ioi 0, 1 / (b + f) ^ 3 = 1 / (2 * b ^ 2) := by
  have hd : ∀ f ∈ Ici (0 : ℝ),
      HasDerivAt (fun f => -(2⁻¹ * ((b + f)⁻¹) ^ 2)) (1 / (b + f) ^ 3) f := by
    intro f (hf : 0 ≤ f)
    have hu : b + f ≠ 0 := by positivity
    have h1 : HasDerivAt (fun f : ℝ => (b + f)⁻¹) (-1 / (b + f) ^ 2) f :=
      ((hasDerivAt_id' f).const_add b).inv hu
    refine ((h1.pow 2).const_mul 2⁻¹).neg.congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    field_simp
  have hl : Tendsto (fun f => -(2⁻¹ * ((b + f)⁻¹) ^ 2)) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_shift b)
    simpa using ((h.pow 2).const_mul 2⁻¹).neg
  have hn : ∀ f ∈ Ioi (0 : ℝ), 0 ≤ 1 / (b + f) ^ 3 := by
    intro f (hf : 0 < f); positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hl]
  field_simp
  ring

/-- The kernel without its leading term for small `b`. -/
theorem kernel_zero (hb : 0 < b) (hf : 0 < f) :
    |waveKernel b f + 2 * b * (1 / (b + f) ^ 3)| ≤ 10 * b * (1 / (b + f) ^ 2) := by
  have hu : 0 < b + f := add_pos hb hf
  obtain ⟨z0, z1⟩ := slack_le hb hf
  set z := f ^ 2 / (b + f) with hz
  have e0 := exp_pos (-z)
  have e1 : exp (-z) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have e2 : 1 - exp (-z) ≤ b + f := by linarith [add_one_le_exp (-z)]
  have h : waveKernel b f + 2 * b * (1 / (b + f) ^ 3) =
      b / (b + f) ^ 3 * ((4 * f + 4 * z) * exp (-z) + 2 * (1 - exp (-z))) := by
    rw [waveKernel, ← hz]; ring
  have h3 : (4 * f + 4 * z) * exp (-z) ≤ 8 * (b + f) :=
    (mul_le_of_le_one_right (by positivity) e1).trans (by linarith)
  have h4 : 0 ≤ (4 * f + 4 * z) * exp (-z) := by positivity
  rw [h, abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
  calc _ ≤ b / (b + f) ^ 3 * (10 * (b + f)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp

theorem waveKernel_measurable (b : ℝ) : Measurable (waveKernel b) := by
  unfold waveKernel
  fun_prop

theorem waveKernel_integrable (hb : 0 < b) : IntegrableOn (waveKernel b) (Ioi 0) := by
  have h1 := (cube_integral hb).1.const_mul (2 * b)
  have h2 : IntegrableOn (fun f => waveKernel b f + 2 * b * (1 / (b + f) ^ 3)) (Ioi 0) := by
    refine ((square_integral hb).1.const_mul (10 * b)).mono' (Measurable.aestronglyMeasurable
      ((waveKernel_measurable b).add (by fun_prop))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with f hf
    exact kernel_zero hb hf
  exact (h2.sub h1).congr (ae_of_all _ fun f => by simp)

/-! ### Large photon parameter -/

/-- The leading part of the kernel for large `b`: a derivative. -/
noncomputable def waveLead (b f : ℝ) : ℝ :=
  (2 * f * (2 * b + f) / (b + f) ^ 3 + 2 / (b + f) ^ 2) * exp (-(f ^ 2 / (b + f)))

theorem waveLead_integral (hb : 0 < b) :
    IntegrableOn (waveLead b) (Ioi 0) ∧ ∫ f in Ioi 0, waveLead b f = 2 / b := by
  have hd : ∀ f ∈ Ici (0 : ℝ),
      HasDerivAt (fun f => -(2 * (b + f)⁻¹ * exp (-(f ^ 2 / (b + f))))) (waveLead b f) f := by
    intro f (hf : 0 ≤ f)
    have hu : b + f ≠ 0 := by positivity
    have h0 : HasDerivAt (fun f : ℝ => b + f) 1 f := (hasDerivAt_id' f).const_add b
    have h1 : HasDerivAt (fun f : ℝ => (b + f)⁻¹) (-1 / (b + f) ^ 2) f := h0.inv hu
    have h2 : HasDerivAt (fun f : ℝ => exp (-(f ^ 2 / (b + f))))
        (exp (-(f ^ 2 / (b + f))) * -((2 * f * (b + f) - f ^ 2) / (b + f) ^ 2)) f := by
      have h3 : HasDerivAt (fun f : ℝ => f ^ 2) (2 * f) f := by simpa using hasDerivAt_pow 2 f
      simpa using (h3.div h0 hu).neg.exp
    refine ((h1.const_mul 2).mul h2).neg.congr_deriv ?_
    rw [waveLead]
    field_simp
    ring
  have hn : ∀ f ∈ Ioi (0 : ℝ), 0 ≤ waveLead b f := by
    intro f (hf : 0 < f); unfold waveLead; positivity
  have hl : Tendsto (fun f => -(2 * (b + f)⁻¹ * exp (-(f ^ 2 / (b + f))))) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_shift b)).const_mul 2
    rw [mul_zero] at h
    have h' : Tendsto (fun f => 2 * (b + f)⁻¹ * exp (-(f ^ 2 / (b + f)))) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ h
      · filter_upwards [eventually_gt_atTop 0] with f hf
        positivity
      · filter_upwards [eventually_gt_atTop 0] with f hf
        exact mul_le_of_le_one_right (by positivity)
          (exp_le_one_iff.mpr (by linarith [(slack_le hb hf).1]))
    simpa using h'.neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hl]
  simp [div_eq_mul_inv]

/-- The majorant of the exponential for large `b`. -/
noncomputable def waveMajor (b f : ℝ) : ℝ := exp (-(4 * b)⁻¹ * f ^ 2) + exp (-(1 / 4) * f)

/-- Half of the exponent is enough for the majorant. -/
theorem exp_half_le (hb : 0 < b) (hf : 0 < f) :
    exp (-(f ^ 2 / (b + f) / 2)) ≤ waveMajor b f := by
  have hu : 0 < b + f := add_pos hb hf
  rcases le_total f b with h | h
  · refine (exp_le_exp.mpr ?_).trans (le_add_of_nonneg_right (exp_pos _).le)
    rw [neg_mul, neg_le_neg_iff, inv_mul_eq_div, div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  · refine (exp_le_exp.mpr ?_).trans (le_add_of_nonneg_left (exp_pos _).le)
    rw [neg_mul, neg_le_neg_iff, div_div, le_div_iff₀ (by positivity)]
    nlinarith

theorem waveMajor_integrable (hb : 0 < b) : IntegrableOn (waveMajor b) (Ioi 0) :=
  (integrable_exp_neg_mul_sq (b := (4 * b)⁻¹) (by positivity)).integrableOn.add
    (integrableOn_exp_mul_Ioi (by norm_num) 0)

theorem waveMajor_integral_le (h1 : 1 ≤ b) : ∫ f in Ioi 0, waveMajor b f ≤ 6 * √b := by
  have hb : 0 < b := one_pos.trans_le h1
  have hq : √b ^ 2 = b := sq_sqrt hb.le
  have b1 : 1 ≤ √b := one_le_sqrt.mpr h1
  have hg := (integrable_exp_neg_mul_sq (b := (4 * b)⁻¹) (by positivity)).integrableOn (s := Ioi 0)
  have he : IntegrableOn (fun f : ℝ => exp (-(1 / 4) * f)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have g1 : ∫ f in Ioi 0, exp (-(4 * b)⁻¹ * f ^ 2) ≤ 2 * √b := by
    rw [integral_gaussian_Ioi, div_inv_eq_mul]
    have : √(π * (4 * b)) ≤ 4 * √b := by
      refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, hq]
      nlinarith [pi_lt_four]
    linarith
  have g2 : ∫ f in Ioi 0, exp (-(1 / 4) * f) = 4 := by
    rw [integral_exp_mul_Ioi (by norm_num)]
    norm_num
  unfold waveMajor
  rw [integral_add hg he, g2]
  linarith

/-- The kernel without its leading part for large `b`. -/
theorem kernel_top (hb : 0 < b) (hf : 0 < f) : |waveKernel b f - waveLead b f| ≤
    6 / b ^ 2 * waveMajor b f := by
  have hu : 0 < b + f := add_pos hb hf
  have z0 := (slack_le hb hf).1
  set z := f ^ 2 / (b + f) with hz
  have hfz : f ^ 2 = z * (b + f) := by rw [hz]; field_simp
  have h : waveKernel b f - waveLead b f =
      -(1 / (b + f) ^ 2 * ((2 * (b / (b + f)) + 2 + 2 * z * ((f - b) / (b + f))) * exp (-z))) := by
    rw [waveKernel, waveLead, ← hz, hz]
    field_simp
    ring
  have h1 : 0 ≤ b / (b + f) ∧ b / (b + f) ≤ 1 :=
    ⟨by positivity, (div_le_one hu).mpr (by linarith)⟩
  have h2 : |(f - b) / (b + f)| ≤ 1 := by
    rw [abs_div, abs_of_pos hu, div_le_one hu, abs_le]
    constructor <;> linarith
  have h3 : |2 * (b / (b + f)) + 2 + 2 * z * ((f - b) / (b + f))| ≤ 4 + 2 * z := by
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * z by positivity)
    have h4 : |2 * z * ((f - b) / (b + f))| ≤ 2 * z := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * z by positivity)]
      linarith
    rw [abs_le] at h4 ⊢
    constructor <;> linarith [h1.1, h1.2]
  -- half of the exponent pays for the factor `z`
  have h5 : (4 + 2 * z) * exp (-z) ≤ 6 * exp (-(z / 2)) := by
    have e : exp (-z) = exp (-(z / 2)) * exp (-(z / 2)) := by rw [← exp_add]; ring_nf
    have a1 : (1 + z / 2) * exp (-(z / 2)) ≤ 1 := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
      linarith [add_one_le_exp (z / 2)]
    rw [e]
    calc _ = 4 * ((1 + z / 2) * exp (-(z / 2))) * exp (-(z / 2)) := by ring
      _ ≤ 6 * exp (-(z / 2)) := mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
  have h6 : exp (-(z / 2)) ≤ waveMajor b f := exp_half_le hb hf
  have h7 : 1 / (b + f) ^ 2 ≤ 1 / b ^ 2 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_left₀ hb.le (by linarith) 2)
  rw [h, abs_neg, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1 / (b + f) ^ 2 by positivity),
    abs_of_pos (exp_pos _)]
  calc _ ≤ 1 / b ^ 2 * (6 * waveMajor b f) :=
        mul_le_mul h7 (((mul_le_mul_of_nonneg_right h3 (exp_pos _).le).trans h5).trans
          (mul_le_mul_of_nonneg_left h6 (by norm_num))) (by positivity) (by positivity)
    _ = _ := by ring

end Kernel

/-! ### The bounds -/

/-- Ultraviolet end: `waveOne s + 1 / (4 s)` is bounded. -/
theorem waveOne_add_le {s : ℝ} (hs : 0 < s) : |waveOne s + 1 / (4 * s)| ≤ 5 / 2 := by
  have h2 := cube_integral hs
  have h1 := square_integral hs
  have e : waveOne s + 1 / (4 * s) =
      (∫ f in Ioi 0, (waveKernel s f + 2 * s * (1 / (s + f) ^ 3))) / 4 := by
    rw [integral_add (waveKernel_integrable hs) (h2.1.const_mul _), integral_const_mul, h2.2,
      waveOne_eq s hs]
    field_simp
  have a : |∫ f in Ioi 0, (waveKernel s f + 2 * s * (1 / (s + f) ^ 3))| ≤ 10 := by
    rw [← norm_eq_abs]
    refine (norm_integral_le_of_norm_le (h1.1.const_mul (10 * s)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with f hf
      exact kernel_zero hs hf
    · rw [integral_const_mul, h1.2]
      field_simp
  rw [e, abs_div, abs_of_pos (four_pos (α := ℝ)), div_le_iff₀ four_pos]
  linarith

/-- **Ultraviolet end.** -/
theorem waveOne_zero : ∃ C : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1, |waveOne s + 1 / (4 * s)| ≤ C / √s := by
  refine ⟨5 / 2, fun s hs => (waveOne_add_le hs.1).trans ?_⟩
  rw [le_div_iff₀ (sqrt_pos.mpr hs.1)]
  linarith [sqrt_le_one.mpr hs.2]

/-- **Infrared end**: the logarithm of the photon mass in `d₁`. -/
theorem waveOne_top : ∃ C : ℝ, ∀ s : ℝ, 1 ≤ s → |waveOne s - 1 / (2 * s)| ≤ C / (s * √s) := by
  refine ⟨9, fun s h1 => ?_⟩
  have hs : 0 < s := one_pos.trans_le h1
  have hq : √s ^ 2 = s := sq_sqrt hs.le
  obtain ⟨l1, l2⟩ := waveLead_integral hs
  have e : waveOne s - 1 / (2 * s) = (∫ f in Ioi 0, (waveKernel s f - waveLead s f)) / 4 := by
    rw [integral_sub (waveKernel_integrable hs) l1, l2, waveOne_eq s hs]
    field_simp
    ring
  have a : |∫ f in Ioi 0, (waveKernel s f - waveLead s f)| ≤ 6 / s ^ 2 * (6 * √s) := by
    rw [← norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((waveMajor_integrable hs).const_mul (6 / s ^ 2)) ?_).trans
      ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with f hf
      exact kernel_top hs hf
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (waveMajor_integral_le h1) (by positivity)
  rw [e, abs_div, abs_of_pos (four_pos (α := ℝ)), div_le_iff₀ four_pos]
  refine a.trans_eq ?_
  have hq0 : √s ≠ 0 := by positivity
  field_simp
  rw [hq]
  ring

/-- **The mass shift has no infrared logarithm.** -/
theorem massOne_bound : ∃ C : ℝ, (∀ s ∈ Ioc (0 : ℝ) 1, |massOne s + 3 / (4 * s)| ≤ C / √s) ∧
    ∀ s : ℝ, 1 ≤ s → |massOne s| ≤ C / (s * √s) := by
  refine ⟨5, fun s hs => ?_, fun s h1 => ?_⟩
  · obtain ⟨h0, h1⟩ := hs
    have hr := QuenchedLoop.Electron.massRest_bound h0
    have hq : √s ^ 2 = s := sq_sqrt h0.le
    have hs : 0 < √s := sqrt_pos.mpr h0
    have hm : QuenchedLoop.Electron.logMajor (1 / 2) s = (√s)⁻¹ := by
      rw [QuenchedLoop.Electron.logMajor, min_eq_left (h1.trans ((one_le_inv₀ h0).mpr h1)),
        ← sqrt_eq_rpow]
      nth_rewrite 1 [← hq]
      field_simp
    have a : 0 ≤ 3 / (4 * s) * (1 - exp (-s)) ∧ 3 / (4 * s) * (1 - exp (-s)) ≤ 1 := by
      have e1 : exp (-s) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      refine ⟨mul_nonneg (by positivity) (by linarith), ?_⟩
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith [add_one_le_exp (-s)]
    have b : 1 ≤ (√s)⁻¹ := (one_le_inv₀ hs).mpr (sqrt_le_one.mpr h1)
    have e : massOne s + 3 / (4 * s) =
        -QuenchedLoop.Electron.massRest s + 3 / (4 * s) * (1 - exp (-s)) := by
      rw [QuenchedLoop.Electron.massRest, QuenchedLoop.Electron.massLead]
      ring
    rw [hm, abs_le] at hr
    rw [e, div_eq_mul_inv 5, abs_le]
    constructor <;> linarith [hr.1, hr.2, a.1, a.2]
  · have h0 : 0 < s := one_pos.trans_le h1
    have hr := QuenchedLoop.Electron.massRest_bound h0
    have hq : √s ^ 2 = s := sq_sqrt h0.le
    have hs : 0 < √s := sqrt_pos.mpr h0
    have b1 : 1 ≤ √s := one_le_sqrt.mpr h1
    have hm : QuenchedLoop.Electron.logMajor (1 / 2) s = (s * √s)⁻¹ := by
      rw [QuenchedLoop.Electron.logMajor, min_eq_right ((inv_le_one_of_one_le₀ h1).trans h1),
        ← sqrt_eq_rpow, sqrt_inv, mul_inv]
    have a : 0 ≤ QuenchedLoop.Electron.massLead s ∧
        QuenchedLoop.Electron.massLead s ≤ (s * √s)⁻¹ := by
      have e1 : (1 + s) * exp (-s) ≤ 1 := by
        rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos s)]
        linarith [add_one_le_exp s]
      have e0 := exp_pos (-s)
      have e2 : √s * exp (-s) ≤ 1 := by
        refine (mul_le_mul_of_nonneg_right ?_ e0.le).trans e1
        nlinarith
      refine ⟨by unfold QuenchedLoop.Electron.massLead; positivity, ?_⟩
      rw [QuenchedLoop.Electron.massLead, ← one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have e : massOne s = -QuenchedLoop.Electron.massRest s - QuenchedLoop.Electron.massLead s := by
      rw [QuenchedLoop.Electron.massRest]
      ring
    rw [hm, abs_le] at hr
    rw [e, div_eq_mul_inv 5, abs_le]
    constructor <;> linarith [hr.1, hr.2, a.1, a.2]

/-! ### The counterterm at level `0` -/

/-- **`d₁ = d₂` of the electron at level `0`** is the integral of `waveOne` with the weight of the
regulated photon. -/
theorem waveOne_level {X : Params} {D : Ct} (h : Physical X) (hd : lower X D) :
    D.d₁ (.inl 0) 0 = D.d₂ (.inl 0) 0 ∧ X.e ^ 2 * D.d₂ (.inl 0) 0 = X.e ^ 2 / (4 * π ^ 2) *
      ∫ s in Ioi 0, photonW (X.mγ / X.m) (X.Λ / X.m) s * waveOne s := by
  obtain ⟨h1, h2, -⟩ := SetThree.zero_levels h hd rfl rfl rfl
  refine ⟨h1, ?_⟩
  have e : SetThree.oneW (SetThree.plainWeight X) (ctF₁ 4) =
      ((-4 * ∫ s in Ioi 0, photonW (X.mγ / X.m) (X.Λ / X.m) s * waveOne s : ℝ) : ℂ) := by
    rw [SetThree.oneW, ← integral_const_mul, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have h3 : ctF₁ 4 s = ((-zFix 4 s : ℝ) : ℂ) := by
      simpa using ctF₁_eq (d := 4) four_pos hs
    simp only [h3, SetThree.plainWeight, ctReg, photonW, waveOne]
    push_cast
    ring_nf
  have h4 : SetThree.kineticPart X D 0 = X.e ^ 2 * D.d₂ (.inl 0) 0 := by
    rw [SetThree.kineticPart]
  rw [e, h4] at h2
  have h5 : X.e ^ 2 * D.d₂ (.inl 0) 0 = -(SetThree.loopUnit X *
      (-4 * ∫ s in Ioi 0, photonW (X.mγ / X.m) (X.Λ / X.m) s * waveOne s)) := by
    exact_mod_cast h2
  rw [h5, SetThree.loopUnit]
  have := pi_ne_zero
  field_simp
  ring

end QED.FourLoop.OpenPhoton

end
