/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Chain.ChainBSpec
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Laplace weight of the one-loop vacuum polarization

In units of the electron mass the subtracted one-loop bubble at the momentum squared `x`, divided
by `x`, is the Laplace transform of a function of a parameter `t > 0`.

* `vpWeight` is this function for the electron, `vpWeightReg M₁ M₂` the one for the electron with
  its two Pauli-Villars copies.
* `vpWeight_le`: `vpWeight t ≤ exp (-2 t) log (1 + 1 / (2 t))`.
* `abs_vpWeight_sub_le`: the change of `vpWeight` between two points.
* `abs_vpWeightReg_le`: a bound of `vpWeightReg M₁ M₂` which does not depend on `M₁, M₂ ≥ 1`. The
  coefficients of the two copies are large when the masses are close; this is compensated by the
  difference of the two weights.
* `tendsto_vpWeightReg`: the limit of large masses of the copies.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.TwoLoop.UnitVPLink QED.TwoLoop.VPUnit QED.Chain.ChainB

namespace QED.FourLoop.SetThree

/-- The Laplace weight of the subtracted one-loop bubble of the electron, divided by the momentum
squared: `∫₀¹ ρ(v) exp (-4 t / (1 - v²)) dv`. -/
noncomputable def vpWeight (t : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, rho v * exp (-(4 / (1 - v ^ 2) * t))

/-- The part of the two Pauli-Villars copies. -/
noncomputable def vpWeightTail (M₁ M₂ t : ℝ) : ℝ :=
  pvC1 M₁ M₂ * vpWeight (M₁ ^ 2 * t) + pvC2 M₁ M₂ * vpWeight (M₂ ^ 2 * t)

/-- The Laplace weight of the bubble of the electron with its two Pauli-Villars copies. -/
noncomputable def vpWeightReg (M₁ M₂ t : ℝ) : ℝ := vpWeight t + vpWeightTail M₁ M₂ t

/-- The majorant of the weights. -/
noncomputable def vpEnv (t : ℝ) : ℝ := exp (-2 * t) * (2 * log (1 + 1 / (2 * t)) + 4)

variable {t v x y : ℝ}

theorem rho_nonneg (hv : v ∈ Icc (0 : ℝ) 1) : 0 ≤ rho v := by
  have h : v ^ 2 ≤ 1 := pow_le_one₀ hv.1 hv.2
  exact div_nonneg (mul_nonneg (sq_nonneg v) (by linarith)) (by linarith)

theorem rho_le (hv : v ∈ Ico (0 : ℝ) 1) : rho v ≤ 1 / (1 - v ^ 2) := by
  have h : v ^ 2 < 1 := pow_lt_one₀ hv.1 hv.2 two_ne_zero
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  nlinarith [sq_nonneg v]

/-- The exponential factor of a pair, with half of the decay kept. -/
private theorem exp_pair (hv : v ∈ Ico (0 : ℝ) 1) (ht : 0 < t) :
    exp (-(4 / (1 - v ^ 2) * t)) ≤ exp (-2 * t) * exp (-(2 * t / (1 - v ^ 2))) := by
  have h : v ^ 2 < 1 := pow_lt_one₀ hv.1 hv.2 two_ne_zero
  have hw : 0 < 1 - v ^ 2 := by linarith
  rw [← exp_add, exp_le_exp]
  have e : 4 / (1 - v ^ 2) * t = 2 * t / (1 - v ^ 2) + 2 * t / (1 - v ^ 2) := by ring
  have b : 2 * t ≤ 2 * t / (1 - v ^ 2) :=
    (le_div_iff₀ hw).2 (mul_le_of_le_one_right (by positivity) (by nlinarith [sq_nonneg v]))
  rw [e]; linarith

private theorem gap (hv : v ∈ Ico (0 : ℝ) 1) : 1 - v ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]

/-- The integrand of the weight is nonnegative and bounded by a rational function. -/
theorem vpWeight_integrand (ht : 0 < t) (hv : v ∈ Icc (0 : ℝ) 1) :
    0 ≤ rho v * exp (-(4 / (1 - v ^ 2) * t)) ∧
      rho v * exp (-(4 / (1 - v ^ 2) * t)) ≤ exp (-2 * t) * (1 - v + 2 * t)⁻¹ := by
  refine ⟨mul_nonneg (rho_nonneg hv) (exp_pos _).le, ?_⟩
  rcases hv.2.lt_or_eq with h1 | rfl
  · have hI : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1, h1⟩
    have h : v ^ 2 < 1 := pow_lt_one₀ hv.1 h1 two_ne_zero
    have hw : 0 < 1 - v ^ 2 := by linarith
    have hg := gap hI
    have hd : 0 < 1 - v + 2 * t := by linarith
    have b : exp (-(2 * t / (1 - v ^ 2))) ≤ (1 + 2 * t / (1 - v ^ 2))⁻¹ := by
      rw [exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [add_one_le_exp (2 * t / (1 - v ^ 2))])
    calc _ ≤ 1 / (1 - v ^ 2) * (exp (-2 * t) * (1 + 2 * t / (1 - v ^ 2))⁻¹) :=
          mul_le_mul (rho_le hI) ((exp_pair hI ht).trans
            (mul_le_mul_of_nonneg_left b (exp_pos _).le)) (exp_pos _).le (by positivity)
      _ = exp (-2 * t) * (1 - v ^ 2 + 2 * t)⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ hd (by linarith)) (exp_pos _).le
  · simp only [rho, one_pow, sub_self, div_zero, zero_mul, zero_add]
    positivity

theorem measurable_vpWeight_integrand :
    Measurable (Function.uncurry fun t v : ℝ => rho v * exp (-(4 / (1 - v ^ 2) * t))) := by
  unfold rho Function.uncurry; fun_prop

private theorem continuousOn_gap (ht : 0 < t) (n : ℕ) (c : ℝ) :
    ContinuousOn (fun v : ℝ => c * ((1 - v + 2 * t) ^ n)⁻¹) (Icc 0 1) :=
  continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun v hv =>
    pow_ne_zero _ (by linarith [hv.2] : (0 : ℝ) < 1 - v + 2 * t).ne')

theorem intervalIntegrable_vpWeight (ht : 0 < t) :
    IntervalIntegrable (fun v => rho v * exp (-(4 / (1 - v ^ 2) * t))) volume 0 1 := by
  have hm : Measurable fun v : ℝ => rho v * exp (-(4 / (1 - v ^ 2) * t)) :=
    measurable_vpWeight_integrand.comp (measurable_const.prodMk measurable_id)
  have hc := (continuousOn_gap ht 1 (exp (-2 * t))).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  refine hc.mono_fun hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun v hv => ?_)
  rw [uIoc_of_le zero_le_one] at hv
  obtain ⟨b0, b1⟩ := vpWeight_integrand ht (Ioc_subset_Icc_self hv)
  simp only [pow_one]
  rw [Real.norm_of_nonneg b0, Real.norm_of_nonneg (b0.trans b1)]
  exact b1

theorem measurable_vpWeight : Measurable vpWeight :=
  (stronglyMeasurable_intervalIntegral measurable_vpWeight_integrand).measurable

theorem vpWeight_nonneg (ht : 0 < t) : 0 ≤ vpWeight t :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hv => (vpWeight_integrand ht hv).1

private theorem integral_gap (ht : 0 < t) :
    ∫ v in (0 : ℝ)..1, (1 - v + 2 * t)⁻¹ = log (1 + 1 / (2 * t)) := by
  have d : ∀ v ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun v => -log (1 - v + 2 * t)) (1 - v + 2 * t)⁻¹ v := by
    intro v hv
    rw [uIcc_of_le zero_le_one] at hv
    have hp : 1 - v + 2 * t ≠ 0 := (by linarith [hv.2] : (0 : ℝ) < 1 - v + 2 * t).ne'
    have h := (((hasDerivAt_id v).const_sub 1).add_const (2 * t)).log hp |>.neg
    refine h.congr_deriv ?_
    simp [neg_div]
  have hc : IntervalIntegrable (fun v : ℝ => (1 - v + 2 * t)⁻¹) volume 0 1 := by
    simpa using (continuousOn_gap ht 1 1).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d hc]
  have e : 1 + 1 / (2 * t) = (1 + 2 * t) / (2 * t) := by field_simp; ring
  rw [e, log_div (by positivity) (by positivity)]
  norm_num
  ring

/-- **The weight of the electron**: a logarithm at zero and exponential decay. -/
theorem vpWeight_le (ht : 0 < t) : vpWeight t ≤ exp (-2 * t) * log (1 + 1 / (2 * t)) := by
  rw [← integral_gap ht, ← intervalIntegral.integral_const_mul]
  have hc := (continuousOn_gap ht 1 (exp (-2 * t))).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  simp only [pow_one] at hc
  exact intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_vpWeight ht) hc
    fun v hv => (vpWeight_integrand ht hv).2

private theorem integral_gap_sq (ht : 0 < t) :
    ∫ v in (0 : ℝ)..1, ((1 - v + 2 * t) ^ 2)⁻¹ ≤ (2 * t)⁻¹ := by
  have d : ∀ v ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun v => (1 - v + 2 * t)⁻¹) ((1 - v + 2 * t) ^ 2)⁻¹ v := by
    intro v hv
    rw [uIcc_of_le zero_le_one] at hv
    have hp : 1 - v + 2 * t ≠ 0 := (by linarith [hv.2] : (0 : ℝ) < 1 - v + 2 * t).ne'
    have h := (((hasDerivAt_id v).const_sub 1).add_const (2 * t)).inv hp
    refine h.congr_deriv ?_
    simp [one_div]
  have hc : IntervalIntegrable (fun v : ℝ => ((1 - v + 2 * t) ^ 2)⁻¹) volume 0 1 := by
    simpa using (continuousOn_gap ht 2 1).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d hc]
  have : 0 ≤ (1 + 2 * t)⁻¹ := by positivity
  norm_num at this ⊢
  linarith

/-- **The change of the weight between two points** `x ≤ y`. -/
theorem abs_vpWeight_sub_le (hx : 0 < x) (hy : x ≤ y) :
    |vpWeight y - vpWeight x| ≤ 4 * ((y - x) / x) * exp (-2 * x) := by
  have hy0 : 0 < y := hx.trans_le hy
  have key : ∀ v ∈ Icc (0 : ℝ) 1, ‖rho v * exp (-(4 / (1 - v ^ 2) * y)) -
      rho v * exp (-(4 / (1 - v ^ 2) * x))‖ ≤
        8 * (y - x) * exp (-2 * x) * ((1 - v + 2 * x) ^ 2)⁻¹ := by
    intro v hv
    have hd : 0 < 1 - v + 2 * x := by linarith [hv.2]
    rcases hv.2.lt_or_eq with h1 | rfl
    · have hI : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1, h1⟩
      have h : v ^ 2 < 1 := pow_lt_one₀ hv.1 h1 two_ne_zero
      have hw : 0 < 1 - v ^ 2 := by linarith
      have hg := gap hI
      set c := 4 / (1 - v ^ 2) with hc
      have c0 : 0 < c := by positivity
      have hyx : 0 ≤ y - x := sub_nonneg.2 hy
      have e : exp (-(c * y)) = exp (-(c * x)) * exp (-(c * (y - x))) := by
        rw [← exp_add]; congr 1; ring
      have b1 : 1 - exp (-(c * (y - x))) ≤ c * (y - x) := by
        linarith [add_one_le_exp (-(c * (y - x)))]
      have b0 : exp (-(c * (y - x))) ≤ 1 := exp_le_one_iff.2 (by nlinarith [mul_nonneg c0.le hyx])
      have r0 := rho_nonneg hv
      have b2 : exp (-(2 * x / (1 - v ^ 2))) ≤ 2 * ((1 + 2 * x / (1 - v ^ 2)) ^ 2)⁻¹ := by
        have z0 : 0 ≤ 2 * x / (1 - v ^ 2) := by positivity
        have q := quadratic_le_exp_of_nonneg z0
        rw [exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by positivity)]
        nlinarith
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg r0, e,
        show exp (-(c * x)) * exp (-(c * (y - x))) - exp (-(c * x)) =
          -(exp (-(c * x)) * (1 - exp (-(c * (y - x))))) by ring, norm_neg,
        Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (sub_nonneg.2 b0))]
      calc _ ≤ 1 / (1 - v ^ 2) * ((exp (-2 * x) * (2 * ((1 + 2 * x / (1 - v ^ 2)) ^ 2)⁻¹)) *
              (c * (y - x))) := by
            refine mul_le_mul (rho_le hI) (mul_le_mul ((exp_pair hI hx).trans
              (mul_le_mul_of_nonneg_left b2 (exp_pos _).le)) b1 (sub_nonneg.2 b0) (by positivity))
              (mul_nonneg (exp_pos _).le (sub_nonneg.2 b0)) (by positivity)
        _ = 8 * (y - x) * exp (-2 * x) * ((1 - v ^ 2 + 2 * x) ^ 2)⁻¹ := by
            rw [hc]; field_simp; ring
        _ ≤ _ := by gcongr
    · have : rho 1 = 0 := by simp [rho]
      rw [this, zero_mul, zero_mul, sub_zero, norm_zero]
      have := sub_nonneg.2 hy
      positivity
  rw [vpWeight, vpWeight, ← intervalIntegral.integral_sub (intervalIntegrable_vpWeight hy0)
    (intervalIntegrable_vpWeight hx), ← Real.norm_eq_abs]
  have hc : IntervalIntegrable (fun v : ℝ => 8 * (y - x) * exp (-2 * x) *
      ((1 - v + 2 * x) ^ 2)⁻¹) volume 0 1 :=
    (continuousOn_gap hx 2 _).intervalIntegrable_of_Icc zero_le_one
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun v hv => key v (Ioc_subset_Icc_self hv)) hc).trans ?_
  rw [intervalIntegral.integral_const_mul]
  have hyx := sub_nonneg.2 hy
  refine (mul_le_mul_of_nonneg_left (integral_gap_sq hx) (by positivity)).trans_eq ?_
  field_simp
  ring

/-- The part of the copies is unchanged when the two copies are exchanged. -/
theorem vpWeightTail_comm (M₁ M₂ t : ℝ) : vpWeightTail M₁ M₂ t = vpWeightTail M₂ M₁ t := by
  unfold vpWeightTail pvC1 pvC2; ring

private theorem tail_le {M₁ M₂ : ℝ} (h₁ : 1 ≤ M₁) (h : M₁ ^ 2 < M₂ ^ 2) (ht : 0 < t) :
    |vpWeightTail M₁ M₂ t| ≤ vpWeight (M₁ ^ 2 * t) + 4 * exp (-2 * (M₁ ^ 2 * t)) := by
  have x1 : 1 ≤ M₁ ^ 2 := one_le_pow₀ h₁
  set x := M₁ ^ 2 with hx
  set y := M₂ ^ 2 with hy
  have hyx : 0 < y - x := sub_pos.2 h
  have x0 : 0 < x := by linarith
  have e : vpWeightTail M₁ M₂ t = -vpWeight (x * t) +
      (x - 1) / (y - x) * (vpWeight (y * t) - vpWeight (x * t)) := by
    have : (y - 1) / (x - y) = -1 - (x - 1) / (y - x) := by
      rw [← neg_sub y x, div_neg]; field_simp; ring
    unfold vpWeightTail pvC1 pvC2
    rw [← hx, ← hy, this]; ring
  have d := abs_vpWeight_sub_le (mul_pos x0 ht) (mul_le_mul_of_nonneg_right h.le ht.le)
  have g0 := vpWeight_nonneg (mul_pos x0 ht)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_of_nonneg g0, abs_mul, abs_of_nonneg (div_nonneg (by linarith) hyx.le)]
  refine add_le_add_right ((mul_le_mul_of_nonneg_left d
    (div_nonneg (by linarith) hyx.le)).trans ?_) _
  have e2 : (x - 1) / (y - x) * (4 * ((y * t - x * t) / (x * t)) * exp (-2 * (x * t))) =
      (x - 1) / x * (4 * exp (-2 * (x * t))) := by field_simp
  rw [e2]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one x0).2 (by linarith))

/-- **The part of the copies** is bounded by the values at the smaller mass. -/
theorem abs_vpWeightTail_le {M₁ M₂ : ℝ} (h₁ : 1 ≤ M₁) (h₂ : 1 ≤ M₂) (ht : 0 < t) :
    |vpWeightTail M₁ M₂ t| ≤ exp (-2 * (min (M₁ ^ 2) (M₂ ^ 2) * t)) *
      (log (1 + 1 / (2 * (min (M₁ ^ 2) (M₂ ^ 2) * t))) + 4) := by
  have b : ∀ x : ℝ, 1 ≤ x → vpWeight (x * t) + 4 * exp (-2 * (x * t)) ≤
      exp (-2 * (x * t)) * (log (1 + 1 / (2 * (x * t))) + 4) := fun x hx => by
    have := vpWeight_le (mul_pos (by linarith : 0 < x) ht)
    linarith
  have x1 : 1 ≤ M₁ ^ 2 := one_le_pow₀ h₁
  have x2 : 1 ≤ M₂ ^ 2 := one_le_pow₀ h₂
  rcases lt_trichotomy (M₁ ^ 2) (M₂ ^ 2) with h | h | h
  · rw [min_eq_left h.le]
    exact (tail_le h₁ h ht).trans (b _ x1)
  · have e : vpWeightTail M₁ M₂ t = 0 := by unfold vpWeightTail pvC1 pvC2; simp [h]
    rw [e, abs_zero, h, min_self]
    have : 0 ≤ log (1 + 1 / (2 * (M₂ ^ 2 * t))) := log_nonneg (by
      have : 0 ≤ 1 / (2 * (M₂ ^ 2 * t)) := by positivity
      linarith)
    positivity
  · rw [min_eq_right h.le, vpWeightTail_comm]
    exact (tail_le h₂ h ht).trans (b _ x2)

theorem log_env_nonneg (ht : 0 < t) : 0 ≤ log (1 + 1 / (2 * t)) :=
  log_nonneg (by have : 0 ≤ 1 / (2 * t) := by positivity
                 linarith)

/-- **The regulated weight has a majorant that does not depend on the masses of the copies.** -/
theorem abs_vpWeightReg_le {M₁ M₂ : ℝ} (h₁ : 1 ≤ M₁) (h₂ : 1 ≤ M₂) (ht : 0 < t) :
    |vpWeightReg M₁ M₂ t| ≤ vpEnv t := by
  have x : 1 ≤ min (M₁ ^ 2) (M₂ ^ 2) := le_min (one_le_pow₀ h₁) (one_le_pow₀ h₂)
  set m := min (M₁ ^ 2) (M₂ ^ 2) with hm
  have ht' : t ≤ m * t := le_mul_of_one_le_left ht.le x
  have l0 := log_env_nonneg (ht.trans_le ht')
  have l1 : log (1 + 1 / (2 * (m * t))) ≤ log (1 + 1 / (2 * t)) := by
    refine log_le_log (by positivity) ?_
    gcongr
  have a := abs_vpWeightTail_le h₁ h₂ ht
  have b := vpWeight_le ht
  have c : exp (-2 * (m * t)) * (log (1 + 1 / (2 * (m * t))) + 4) ≤
      exp (-2 * t) * (log (1 + 1 / (2 * t)) + 4) :=
    mul_le_mul (exp_le_exp.2 (by linarith)) (by linarith) (by linarith) (exp_pos _).le
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (vpWeight_nonneg ht), vpEnv]
  linarith

theorem vpEnv_nonneg (ht : 0 < t) : 0 ≤ vpEnv t :=
  mul_nonneg (exp_pos _).le (by linarith [log_env_nonneg ht])

/-- The majorant grows at most like a logarithm. -/
theorem vpEnv_le_log (ht : 0 < t) : vpEnv t ≤ 6 * (1 + |log t|) := by
  have a0 := abs_nonneg (log t)
  have h : log (1 + 1 / (2 * t)) ≤ 1 + |log t| := by
    rcases le_total 1 t with h1 | h1
    · have : 1 / (2 * t) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have := log_le_sub_one_of_pos (show 0 < 1 + 1 / (2 * t) by positivity)
      linarith
    · have h2 : 1 + 1 / (2 * t) ≤ 2 / t := by
        rw [show 1 + 1 / (2 * t) = (2 * t + 1) / (2 * t) by field_simp,
          div_le_div_iff₀ (by positivity) ht]
        nlinarith
      have h3 := log_le_log (by positivity) h2
      rw [log_div two_ne_zero ht.ne'] at h3
      have := log_le_sub_one_of_pos (two_pos (α := ℝ))
      linarith [neg_le_abs (log t)]
  have e : exp (-2 * t) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have l0 := log_env_nonneg ht
  refine (mul_le_of_le_one_left (by linarith) e).trans ?_
  linarith

theorem measurable_vpWeightReg (M₁ M₂ : ℝ) : Measurable (vpWeightReg M₁ M₂) :=
  measurable_vpWeight.add
    (((measurable_vpWeight.comp (measurable_const.mul measurable_id)).const_mul _).add
      ((measurable_vpWeight.comp (measurable_const.mul measurable_id)).const_mul _))

theorem continuousAt_vpWeight (ht : 0 < t) : ContinuousAt vpWeight t := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun s => 4 * (|s - t| / (t / 2))) (𝓝 t) (𝓝 0) := by
    have : ContinuousAt (fun s : ℝ => 4 * (|s - t| / (t / 2))) t := by fun_prop
    simpa [ContinuousAt] using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [lt_mem_nhds (half_lt_self ht)] with s hs
  have hs0 : 0 < s := (half_pos ht).trans hs
  have key : ∀ x y : ℝ, t / 2 ≤ x → x ≤ y →
      |vpWeight y - vpWeight x| ≤ 4 * ((y - x) / (t / 2)) := fun x y hx hy => by
    have x0 : 0 < x := (half_pos ht).trans_le hx
    have hyx := sub_nonneg.2 hy
    refine (abs_vpWeight_sub_le x0 hy).trans ((mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.2 (by linarith))).trans ?_)
    gcongr
  rw [Real.norm_eq_abs]
  rcases le_total s t with h | h
  · rw [abs_sub_comm, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.2 h)]
    exact key s t hs.le h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact key t s (half_le_self ht.le) h

theorem continuousAt_vpWeightReg {M₁ M₂ : ℝ} (h₁ : 1 ≤ M₁) (h₂ : 1 ≤ M₂) (ht : 0 < t) :
    ContinuousAt (vpWeightReg M₁ M₂) t := by
  have key : ∀ M : ℝ, 1 ≤ M → ContinuousAt (fun s => vpWeight (M ^ 2 * s)) t := fun M hM => by
    have hM : 0 < M := by linarith
    exact ContinuousAt.comp (f := fun s => M ^ 2 * s)
      (continuousAt_vpWeight (by positivity)) (by fun_prop)
  exact (continuousAt_vpWeight ht).add (((key M₁ h₁).const_mul _).add ((key M₂ h₂).const_mul _))

/-- **The limit of large masses of the copies**, at every `t > 0`. -/
theorem tendsto_vpWeightReg (ht : 0 < t) :
    Tendsto (fun M : ℝ × ℝ => vpWeightReg M.1 M.2 t) (atTop ×ˢ atTop) (𝓝 (vpWeight t)) := by
  have hm : Tendsto (fun M : ℝ × ℝ => min (M.1 ^ 2) (M.2 ^ 2) * t) (atTop ×ˢ atTop) atTop := by
    refine Tendsto.atTop_mul_const ht (tendsto_atTop.2 fun b => ?_)
    have p := tendsto_pow_atTop (α := ℝ) two_ne_zero
    filter_upwards [((p.comp tendsto_fst).eventually_ge_atTop b),
      ((p.comp tendsto_snd).eventually_ge_atTop b)] with M a c using le_min a c
  have h : Tendsto (fun x : ℝ => exp (-2 * x) * (log (1 + 1 / (2 * x)) + 4)) atTop (𝓝 0) := by
    have a : Tendsto (fun x : ℝ => exp (-2 * x)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have b : Tendsto (fun x : ℝ => 1 + 1 / (2 * x)) atTop (𝓝 (1 + 0)) :=
      (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)).const_add 1
    have c := (b.log (by norm_num)).add_const 4
    simpa using a.mul c
  have h2 := squeeze_zero_norm' (a := fun M : ℝ × ℝ => exp (-2 * (min (M.1 ^ 2) (M.2 ^ 2) * t)) *
    (log (1 + 1 / (2 * (min (M.1 ^ 2) (M.2 ^ 2) * t))) + 4))
    (f := fun M : ℝ × ℝ => vpWeightTail M.1 M.2 t) ?_ (h.comp hm)
  · simpa [vpWeightReg] using h2.const_add (vpWeight t)
  · filter_upwards [(eventually_ge_atTop (1 : ℝ)).prod_mk (eventually_ge_atTop (1 : ℝ))] with M hM
    exact abs_vpWeightTail_le hM.1 hM.2 ht

end QED.FourLoop.SetThree
