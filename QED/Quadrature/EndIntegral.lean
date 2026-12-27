/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TwoLoop.VacuumPolarizationUnitLimit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integral with the weight `rho` as a function of the upper limit

`meanK g T` is the integral of `rho u * g (4 / (1 - u²))` from `0` to `v`, divided by `v`, where
`T = 4 / (1 - v²) > 4`. It solves a linear differential equation of first order with the
inhomogeneity `g`, and for `T → ∞` it tends to the integral from `0` to `1`.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open QED.TwoLoop.VPUnit (rho)

namespace QED.Quadrature

/-- The integral up to `v`, divided by `v`, with `v = √(1 - 4 / T)`. -/
noncomputable def meanK (g : ℝ → ℝ) (T : ℝ) : ℝ :=
  (√(1 - 4 / T))⁻¹ * ∫ u in (0 : ℝ)..√(1 - 4 / T), rho u * g (4 / (1 - u ^ 2))

variable {g : ℝ → ℝ}

/-- `meanK` in terms of the upper limit `v`. -/
theorem mul_meanK {v : ℝ} (hv : 0 < v) (hv1 : v < 1) :
    v * meanK g (4 / (1 - v ^ 2)) = ∫ u in (0 : ℝ)..v, rho u * g (4 / (1 - u ^ 2)) := by
  have h0 : 0 < 1 - v ^ 2 := by nlinarith
  have h1 : √(1 - 4 / (4 / (1 - v ^ 2))) = v := by
    rw [div_div_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), sub_sub_cancel, Real.sqrt_sq hv.le]
  rw [meanK, h1, mul_inv_cancel_left₀ hv.ne']

theorem sqrt_mem {T : ℝ} (hT : 4 < T) : 0 < √(1 - 4 / T) ∧ √(1 - 4 / T) < 1 ∧
    √(1 - 4 / T) ^ 2 = 1 - 4 / T := by
  have h0 : 0 < T := by linarith
  have h1 : 4 / T < 1 := (div_lt_one h0).2 hT
  have h2 : 0 < 4 / T := by positivity
  refine ⟨Real.sqrt_pos.2 (by linarith), ?_, Real.sq_sqrt (by linarith)⟩
  rw [Real.sqrt_lt' one_pos]
  linarith

/-- The integrand is continuous below `1`. -/
theorem continuousAt_rho_mul (hg : ContinuousOn g (Ioi 0)) {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    ContinuousAt (fun u => rho u * g (4 / (1 - u ^ 2))) u := by
  have h0 : 0 < 1 - u ^ 2 := by nlinarith
  have h1 : ContinuousAt (fun u : ℝ => 4 / (1 - u ^ 2)) u :=
    continuousAt_const.div (by fun_prop) h0.ne'
  have h2 : ContinuousAt g (4 / (1 - u ^ 2)) := hg.continuousAt (Ioi_mem_nhds (by positivity))
  refine ContinuousAt.mul ?_ (ContinuousAt.comp (f := fun u : ℝ => 4 / (1 - u ^ 2)) h2 h1)
  unfold rho
  exact ContinuousAt.div (by fun_prop) (by fun_prop) h0.ne'

/-- **The equation for the integral.** -/
theorem hasDerivAt_meanK (hg : ContinuousOn g (Ioi 0)) {T : ℝ} (hT : 4 < T) :
    HasDerivAt (meanK g) ((T + 2) / (3 * T ^ 2) * g T - 2 / (T * (T - 4)) * meanK g T) T := by
  obtain ⟨h1, h2, h3⟩ := sqrt_mem hT
  have hT0 : 0 < T := by linarith
  have hT4 : T - 4 ≠ 0 := by linarith
  set v := √(1 - 4 / T) with hv
  have h4 : 4 / (1 - v ^ 2) = T := by rw [h3]; field_simp; ring
  have e1 : HasDerivAt (fun T : ℝ => 1 - 4 / T) (4 / T ^ 2) T := by
    refine (((hasDerivAt_id T).inv hT0.ne').const_mul 4 |>.const_sub 1).congr_deriv ?_
      |>.congr_of_eventuallyEq ?_
    · simp only [id]; ring
    · exact Eventually.of_forall fun t => by simp [div_eq_mul_inv]
  have e2 : HasDerivAt (fun T : ℝ => √(1 - 4 / T)) (4 / T ^ 2 / (2 * v)) T :=
    e1.sqrt (by rw [← h3]; positivity)
  have hc : ∀ u ∈ uIcc 0 v, ContinuousAt (fun u => rho u * g (4 / (1 - u ^ 2))) u := by
    intro u hu
    rw [uIcc_of_le h1.le] at hu
    exact continuousAt_rho_mul hg hu.1 (hu.2.trans_lt h2)
  have e3 : HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, rho u * g (4 / (1 - u ^ 2)))
      (rho v * g (4 / (1 - v ^ 2))) v := by
    refine intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable fun u hu => (hc u hu).continuousWithinAt) ?_
        (hc v right_mem_uIcc)
    have h5 : ContinuousOn (fun u => rho u * g (4 / (1 - u ^ 2))) (Ioo 0 1) := fun u hu =>
      (continuousAt_rho_mul hg hu.1.le hu.2).continuousWithinAt
    exact h5.stronglyMeasurableAtFilter isOpen_Ioo v ⟨h1, h2⟩
  have e4 := (e2.inv h1.ne').mul (e3.comp T e2)
  refine e4.congr_deriv ?_
  have h6 : meanK g T = v⁻¹ * ∫ u in (0 : ℝ)..v, rho u * g (4 / (1 - u ^ 2)) := rfl
  simp only [Function.comp_apply, Pi.inv_apply]
  rw [← hv, h4, h6]
  set I := ∫ u in (0 : ℝ)..v, rho u * g (4 / (1 - u ^ 2))
  have h7 : rho v = (T - 4) * (T + 2) / (6 * T) := by
    rw [rho, h3]
    field_simp
    ring
  have h8 : (v ^ 2)⁻¹ = T / (T - 4) := by rw [h3]; field_simp
  have h9 : 4 / T ^ 2 / (2 * v) = 2 / T ^ 2 * v⁻¹ := by field_simp; ring
  have h10 : -(4 / T ^ 2 / (2 * v)) / v ^ 2 * I + v⁻¹ * (rho v * g T * (4 / T ^ 2 / (2 * v))) =
      (v ^ 2)⁻¹ * (-(2 / T ^ 2) * (v⁻¹ * I) + rho v * g T * (2 / T ^ 2)) := by
    rw [h9]; field_simp
  rw [h10, h8, h7]
  field_simp
  ring

/-- **The limit of the integral.** -/
theorem tendsto_meanK (hi : IntegrableOn (fun v => rho v * g (4 / (1 - v ^ 2))) (Ioo 0 1)) :
    Tendsto (meanK g) atTop (𝓝 (∫ v in Ioo (0 : ℝ) 1, rho v * g (4 / (1 - v ^ 2)))) := by
  have h1 : Tendsto (fun T : ℝ => √(1 - 4 / T)) atTop (𝓝 1) := by
    have h : Tendsto (fun T : ℝ => 1 - 4 / T) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    have h' := (Real.continuous_sqrt.tendsto _).comp h
    rwa [sub_zero, Real.sqrt_one] at h'
  have hi' : IntegrableOn (fun v => rho v * g (4 / (1 - v ^ 2))) (Icc 0 1) :=
    (integrableOn_Icc_iff_integrableOn_Ioo).2 hi
  have h2 : ContinuousOn (fun x => ∫ u in (0 : ℝ)..x, rho u * g (4 / (1 - u ^ 2))) (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0 : ℝ)) (b := 1)
      (f := fun v => rho v * g (4 / (1 - v ^ 2))) (by rwa [uIcc_of_le zero_le_one])
    rwa [uIcc_of_le zero_le_one] at this
  have h3 : Tendsto (fun T : ℝ => √(1 - 4 / T)) atTop (𝓝[Icc 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩
    filter_upwards [eventually_gt_atTop 4] with T hT
    exact ⟨(sqrt_mem hT).1.le, (sqrt_mem hT).2.1.le⟩
  have h4 := (h1.inv₀ one_ne_zero).mul ((h2 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp h3)
  rw [inv_one, one_mul, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at h4
  exact h4

end QED.Quadrature
end
