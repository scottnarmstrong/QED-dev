/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadCoeff
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Set (d), master I₁₂: elementary Taylor factors

The regularized ratio integrals use a geometric denominator, an
exponential divided difference, and linear changes of regulator.
-/

public section

open Complex Filter
open scoped Topology

namespace QED.ThreeLoopD

theorem analyticAt_i12HSBadGeom (c : ℂ) :
    AnalyticAt ℂ (fun e => (1 - c * e)⁻¹) 0 :=
  AnalyticAt.inv (by fun_prop) (by simp)

theorem i12HSBadCoeff_geom (c : ℂ) (n : ℕ) :
    i12HSBadCoeff (fun e => (1 - c * e)⁻¹) n = c ^ n := by
  let m := n + 1
  apply i12HSBadCoeff_eq_of_expansion
    (g := fun e => c ^ m * (1 - c * e)⁻¹) (m := m) (by
      exact analyticAt_const.mul (analyticAt_i12HSBadGeom c)) (Nat.lt_succ_self _)
  have hc : ContinuousAt (fun e : ℂ => 1 - c * e) 0 := by fun_prop
  have hn : ∀ᶠ e : ℂ in 𝓝 0, 1 - c * e ≠ 0 :=
    hc.eventually_ne (by simp)
  filter_upwards [hn] with e he
  have h := geom_sum_mul_neg (c * e) m
  simp only [mul_pow] at h
  rw [← mul_assoc, mul_comm (e ^ m) (c ^ m), mul_assoc]
  apply mul_right_cancel₀ he
  rw [inv_mul_cancel₀ he, add_mul, ← mul_assoc (c ^ m) (e ^ m), mul_assoc,
    inv_mul_cancel₀ he, mul_one, h]
  ring

theorem analyticAt_i12HSBadExpSlope (c : ℂ) :
    AnalyticAt ℂ (dslope (fun e : ℂ => exp (c * e)) 0) 0 := by
  obtain ⟨p, hp⟩ : AnalyticAt ℂ (fun e : ℂ => exp (c * e)) 0 := by fun_prop
  exact ⟨_, hp.has_fpower_series_dslope_fslope⟩

theorem i12HSBadCoeff_expSlope (c : ℂ) (n : ℕ) :
    i12HSBadCoeff (dslope (fun e : ℂ => exp (c * e)) 0) n =
      c ^ (n + 1) / ((n + 1).factorial : ℂ) := by
  have he : (fun e : ℂ => e * dslope (fun z : ℂ => exp (c * z)) 0 e) =
      fun e => exp (c * e) - 1 := by
    funext e
    by_cases h : e = 0
    · simp [h]
    · rw [dslope_of_ne _ h, slope_def_field, sub_zero, mul_zero, exp_zero]
      field_simp
  rw [← i12HSBadCoeff_id_mul (analyticAt_i12HSBadExpSlope c), he,
    i12HSBadCoeff_sub (by fun_prop) analyticAt_const, i12HSBadCoeff_exp, i12HSBadCoeff_const]
  simp

/-- Linear scaling of the regulator scales the coefficient of order `n` by `c ^ n`. -/
theorem i12HSBadCoeff_rescale {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) (n : ℕ) :
    i12HSBadCoeff (fun e => f (c * e)) n = c ^ n * i12HSBadCoeff f n := by
  let m := n + 1
  obtain ⟨R, hR, hEq⟩ := hf.exists_eventuallyEq_sum_add_pow_mul m
  have hR' : AnalyticAt ℂ (fun e => c ^ m * R (c * e)) 0 :=
    analyticAt_const.mul (hR.comp_of_eq (by fun_prop) (by simp))
  apply i12HSBadCoeff_eq_of_expansion (a := fun i => c ^ i * i12HSBadCoeff f i)
    hR' (Nat.lt_succ_self n)
  have hc : Tendsto (fun e : ℂ => c * e) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun e : ℂ => c * e) 0 := by fun_prop
    simpa only [mul_zero] using hc.tendsto
  filter_upwards [hc.eventually hEq] with e he
  rw [he]
  simp only [smul_eq_mul, mul_pow, i12HSBadCoeff]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    ring
  · change c ^ m * e ^ m * R (c * e) = e ^ m * (c ^ m * R (c * e))
    ring

end QED.ThreeLoopD
