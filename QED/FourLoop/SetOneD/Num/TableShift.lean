/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Statement
import QED.FourLoop.SetOneD.CopyMass
import QED.FourLoop.SetOneD.CopyLog
import QED.FourLoop.SetOneD.ElectronMassOne
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The integral of the first mass counterterm without its singular part is `3 / 8`

With the electron parameter `b = t r`, where `t` is the photon parameter, the counterterm without
its singular part is an integral over `r` of a rational function times a difference of two
exponentials in `t`, divided by `t` (`restShift_ratio`). The integral over `t` is Frullani's
integral, and what remains is an integral over `r` of a rational function times logarithms, with an
elementary primitive (`shift_log`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open QED.FourLoop.QuenchedLoop.Copies QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num

noncomputable section

/-- The rational weight in the ratio `r` of the two parameters. -/
def shiftWeight (r : ℝ) : ℝ := (2 + 4 * r) / (1 + r) ^ 3

/-- The integrand in the ratio `r` and the photon parameter `t`. -/
def shiftKernel (r t : ℝ) : ℝ :=
  shiftWeight r * ((Real.exp (-(r ^ 2 / (1 + r) * t)) - Real.exp (-(1 * t))) / t)

theorem kernel_scale {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    t * (massKernel t (t * r) - (2 * t + 4 * (t * r)) / (t + t * r) ^ 3 * Real.exp (-t)) =
      shiftKernel r t := by
  have e : (t * r) ^ 2 / (t + t * r) = r ^ 2 / (1 + r) * t := by
    field_simp
  rw [massKernel, shiftKernel, shiftWeight, e, one_mul]
  field_simp

theorem massKernel_integrable {t : ℝ} (ht : 0 < t) : IntegrableOn (massKernel t) (Ioi 0) := by
  refine (ratio_integral ht).1.mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    unfold massKernel
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with b (hb : 0 < b)
    have h0 : 0 ≤ (2 * t + 4 * b) / (t + b) ^ 3 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (massKernel_nonneg ht hb), massKernel]
    refine mul_le_of_le_one_right h0 (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ b ^ 2 / (t + b) := by positivity
    linarith

/-- **The counterterm without its singular part** as an integral over the ratio of the two
parameters. -/
theorem restShift_ratio {t : ℝ} (ht : 0 < t) :
    restShift t = 1 / 4 * ∫ r in Ioi (0 : ℝ), shiftKernel r t := by
  have h1 := ratio_integral ht
  have h2 := massKernel_integrable ht
  have h3 : ∫ b in Ioi (0 : ℝ),
      (massKernel t b - (2 * t + 4 * b) / (t + b) ^ 3 * Real.exp (-t)) =
        (∫ b in Ioi (0 : ℝ), massKernel t b) - 3 * Real.exp (-t) / t := by
    rw [integral_sub h2 (h1.1.mul_const _), integral_mul_const, h1.2]
    ring
  have h4 := integral_comp_mul_left_Ioi
    (fun b => massKernel t b - (2 * t + 4 * b) / (t + b) ^ 3 * Real.exp (-t)) 0 ht
  rw [mul_zero, smul_eq_mul, h3] at h4
  have h5 : ∫ r in Ioi (0 : ℝ), shiftKernel r t = t * ∫ r in Ioi (0 : ℝ),
      (massKernel t (t * r) - (2 * t + 4 * (t * r)) / (t + t * r) ^ 3 * Real.exp (-t)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr => (kernel_scale ht hr).symm
  rw [restShift_eq, massRest_eq ht, h5, h4]
  field_simp

/-! ### The integral over the photon parameter -/

theorem shiftKernel_integral {r : ℝ} (hr : 0 < r) :
    IntegrableOn (shiftKernel r) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), shiftKernel r t =
      shiftWeight r * (Real.log (1 + r) - 2 * Real.log r) ∧
    ∫ t in Ioi (0 : ℝ), ‖shiftKernel r t‖ =
      shiftWeight r * |Real.log (1 + r) - 2 * Real.log r| := by
  have ha : 0 < r ^ 2 / (1 + r) := by positivity
  have hw : 0 ≤ shiftWeight r := by unfold shiftWeight; positivity
  obtain ⟨h1, h2, h3⟩ := frullani ha one_pos
  have e : Real.log (1 / (r ^ 2 / (1 + r))) = Real.log (1 + r) - 2 * Real.log r := by
    rw [one_div_div, Real.log_div (by positivity) (by positivity), Real.log_pow]
    norm_num
  rw [e] at h2 h3
  refine ⟨h1.const_mul _, ?_, ?_⟩
  · simp only [shiftKernel]
    rw [integral_const_mul, h2]
  · simp only [shiftKernel, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    rw [integral_const_mul, h3]

/-! ### The integral over the ratio -/

/-- A bound of the logarithm by square roots. -/
theorem log_root {r : ℝ} (hr : 0 < r) : |Real.log r| ≤ 2 * ((1 + r) / √r) := by
  have hq : 0 < √r := Real.sqrt_pos.2 hr
  have e : Real.log r = 2 * Real.log √r := by
    rw [Real.log_sqrt hr.le]
    ring
  have h1 : Real.log √r ≤ √r := (Real.log_le_sub_one_of_pos hq).trans (by linarith)
  have h2 : -Real.log √r ≤ (√r)⁻¹ := by
    rw [← Real.log_inv]
    exact (Real.log_le_sub_one_of_pos (inv_pos.2 hq)).trans (by linarith)
  have e2 : (1 + r) / √r = (√r)⁻¹ + √r := by
    field_simp
    rw [Real.sq_sqrt hr.le]
  have h3 : 0 < (√r)⁻¹ := inv_pos.2 hq
  rw [e, e2, abs_mul, abs_two]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (by norm_num)

theorem root_weight_integrable : IntegrableOn (fun r : ℝ => 1 / (√r * (1 + r))) (Ioi 0) := by
  refine integrableOn_Ioi_deriv_of_nonneg (g := fun r => 2 * Real.arctan √r) (l := Real.pi)
    (by fun_prop) (fun r (hr : 0 < r) => ?_) (fun r (hr : 0 < r) => by positivity) ?_
  · have h1 := ((Real.hasDerivAt_sqrt hr.ne').arctan).const_mul 2
    refine h1.congr_deriv ?_
    rw [Real.sq_sqrt hr.le]
    have := (Real.sqrt_pos.2 hr).ne'
    field_simp
  · have h1 := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      Real.tendsto_sqrt_atTop
    have h2 := h1.const_mul 2
    rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h2

theorem shift_log_integrable : IntegrableOn
    (fun r => shiftWeight r * (Real.log (1 + r) - 2 * Real.log r)) (Ioi 0) := by
  refine (root_weight_integrable.const_mul 24).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    unfold shiftWeight
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have hq : 0 < √r := Real.sqrt_pos.2 hr
    have hw : shiftWeight r ≤ 4 / (1 + r) ^ 2 := by
      rw [shiftWeight, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (1 + r)]
    have hw0 : 0 ≤ shiftWeight r := by unfold shiftWeight; positivity
    have h1 := log_root hr
    have h2 : |Real.log (1 + r)| ≤ 2 * ((1 + r) / √r) := by
      have h3 : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
      have h4 : Real.log (1 + r) = 2 * Real.log √(1 + r) := by
        rw [Real.log_sqrt (by linarith)]
        ring
      have h5 : Real.log √(1 + r) ≤ √(1 + r) :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith))).trans (by linarith)
      have h6 : √(1 + r) ≤ (1 + r) / √r := by
        rw [le_div_iff₀ hq, ← Real.sqrt_mul (by linarith)]
        exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
      rw [abs_of_nonneg h3, h4]
      linarith
    have h3 : |Real.log (1 + r) - 2 * Real.log r| ≤ 6 * ((1 + r) / √r) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_two]
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
    refine (mul_le_mul hw h3 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    field_simp
    norm_num

/-- The rational factor in the primitive. -/
def shiftPrim (r : ℝ) : ℝ := r * (3 * r + 2) / (1 + r) ^ 2

/-- A primitive of the rational weight times the logarithms. -/
def shiftLogPrim (r : ℝ) : ℝ :=
  shiftPrim r * (Real.log (1 + r) - 2 * Real.log r) + 3 * Real.log (1 + r) - 2 / (1 + r) +
    1 / (2 * (1 + r) ^ 2)

theorem shiftLogPrim_deriv {r : ℝ} (hr : 0 < r) : HasDerivAt shiftLogPrim
    (shiftWeight r * (Real.log (1 + r) - 2 * Real.log r)) r := by
  have hu : (1 + r) ≠ 0 := by positivity
  have k : HasDerivAt (fun r : ℝ => 1 + r) 1 r := (hasDerivAt_id' r).const_add 1
  have l1 := k.log hu
  have l2 := (Real.hasDerivAt_log hr.ne').const_mul 2
  have p : HasDerivAt shiftPrim (shiftWeight r) r := by
    have h1 := ((hasDerivAt_id' r).mul (((hasDerivAt_id' r).const_mul 3).add_const 2)).div
      (k.pow 2) (pow_ne_zero 2 hu)
    refine h1.congr_deriv ?_
    simp only [shiftWeight, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]
    field_simp
    ring
  have h := (((p.mul (l1.sub l2)).add (l1.const_mul 3)).sub ((hasDerivAt_const r (2 : ℝ)).div k
    hu)).add ((hasDerivAt_const r (1 : ℝ)).div ((k.pow 2).const_mul 2)
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hu)))
  refine h.congr_deriv ?_
  simp only [shiftWeight, shiftPrim, Pi.pow_apply, Pi.sub_apply, Nat.cast_ofNat]
  have := hr.ne'
  field_simp
  ring

theorem shiftLogPrim_zero : Tendsto shiftLogPrim (𝓝[>] 0) (𝓝 (-(3 / 2))) := by
  have h1 : Tendsto (fun r : ℝ => r * Real.log r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
  have c {f : ℝ → ℝ} (hf : ContinuousAt f 0) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    hf.tendsto.mono_left nhdsWithin_le_nhds
  have h2 := c (f := fun r => (3 * r + 2) / (1 + r) ^ 2)
    (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
  have h3 := c (f := fun r => shiftPrim r * Real.log (1 + r) + 3 * Real.log (1 + r) -
      2 / (1 + r) + 1 / (2 * (1 + r) ^ 2)) (by
    have hl : ContinuousAt (fun r : ℝ => Real.log (1 + r)) 0 :=
      ContinuousAt.log (by fun_prop) (by norm_num)
    have hp : ContinuousAt shiftPrim 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    exact (((hp.mul hl).add (hl.const_mul 3)).sub (ContinuousAt.div (by fun_prop) (by fun_prop)
      (by norm_num))).add (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)))
  have h := h3.sub ((h2.mul h1).const_mul 2)
  have e : (shiftPrim 0 * Real.log (1 + 0) + 3 * Real.log (1 + 0) - 2 / (1 + 0) +
      1 / (2 * (1 + 0) ^ 2) : ℝ) - 2 * ((3 * 0 + 2) / (1 + 0) ^ 2 * 0) = -(3 / 2) := by
    norm_num
  rw [e] at h
  refine h.congr fun r => ?_
  rw [shiftLogPrim, shiftPrim]
  ring

theorem shiftLogPrim_top : Tendsto shiftLogPrim atTop (𝓝 0) := by
  have i : Tendsto (fun r : ℝ => (1 + r)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  have q : Tendsto (fun r : ℝ => (√r)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  -- the logarithm of the quotient
  have l : Tendsto (fun r : ℝ => Real.log (1 + r⁻¹)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add 1
    have h1 := h.log (by norm_num)
    simpa using h1
  -- the logarithm times the inverse
  have m : Tendsto (fun r : ℝ => (1 + r)⁻¹ * Real.log r) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using q.const_mul 2)
    filter_upwards [eventually_gt_atTop 0] with r hr
    have h1 := log_root hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ (1 + r)⁻¹ * (2 * ((1 + r) / √r)) := by gcongr
      _ = _ := by field_simp
  have m' : Tendsto (fun r : ℝ => (1 + r)⁻¹ * Real.log (1 + r)) atTop (𝓝 0) := by
    have h := m.add (i.mul l)
    rw [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [← mul_add, ← Real.log_mul hr.ne' (by positivity)]
    congr 2
    field_simp
    ring
  have h := ((((m'.sub (m.const_mul 2)).mul (i.sub_const 4)).add (l.const_mul 6)).sub
    (i.const_mul 2)).add ((i.pow 2).const_mul (1 / 2))
  have e : (((0 : ℝ) - 2 * 0) * (0 - 4) + 6 * 0 - 2 * 0) + 1 / 2 * 0 ^ 2 = 0 := by norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have e1 : Real.log (1 + r⁻¹) = Real.log (1 + r) - Real.log r := by
    rw [← Real.log_div (by positivity) hr.ne']
    congr 1
    field_simp
    ring
  rw [e1, shiftLogPrim, shiftPrim]
  field_simp
  ring

/-- **The integral over the ratio.** -/
theorem shift_log : ∫ r in Ioi (0 : ℝ),
    shiftWeight r * (Real.log (1 + r) - 2 * Real.log r) = 3 / 2 := by
  have e : shiftLogPrim 0 = -(3 / 2) := by
    norm_num [shiftLogPrim, shiftPrim]
  have hc : ContinuousWithinAt shiftLogPrim (Ici 0) 0 := by
    refine continuousWithinAt_Ioi_iff_Ici.1 ?_
    rw [ContinuousWithinAt, e]
    exact shiftLogPrim_zero
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc (fun r hr => shiftLogPrim_deriv hr)
    shift_log_integrable shiftLogPrim_top, e]
  norm_num

/-- **The integral of the first mass counterterm without its singular part is `3 / 8`.** -/
theorem shiftValue : ShiftValue := by
  have hm : AEStronglyMeasurable (Function.uncurry shiftKernel)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi 0))) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold Function.uncurry shiftKernel shiftWeight
    fun_prop
  have hi : Integrable (Function.uncurry shiftKernel)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact (shiftKernel_integral hr).1
    · refine shift_log_integrable.abs.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      have hw : 0 ≤ shiftWeight r := by unfold shiftWeight; positivity
      rw [abs_mul, abs_of_nonneg hw]
      exact (shiftKernel_integral hr).2.2.symm
  rw [ShiftValue, shiftInt, setIntegral_congr_fun measurableSet_Ioi fun t ht => restShift_ratio ht,
    integral_const_mul, ← integral_integral_swap hi,
    setIntegral_congr_fun measurableSet_Ioi fun r hr => (shiftKernel_integral hr).2.1, shift_log]
  norm_num

end

end QED.FourLoop.QuenchedLoop.Num
end
