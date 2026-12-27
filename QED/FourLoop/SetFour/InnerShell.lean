/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblEuclid
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import QED.DimReg.OneLoopBridgeNum
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.Positivity

/-!
# An integral over a shell in four dimensions

The function `shellWeight g L = |L|⁻² (1 + ||L|² + g|)^(-3/2)` of `L ∈ ℝ⁴` is large near the sphere
`|L|² = -g`. Its integral is bounded uniformly in the real number `g` (`shell_bound`): in the
variable `u = |L|²` the measure is a multiple of `u du`.
-/

@[expose] public section

open MeasureTheory Set
open QED.TotalProof.Lbl (sqE)

namespace QED.FourLoop.InnerLight

/-- `|L|⁻² (1 + ||L|² + g|)^(-3/2)`. -/
noncomputable def shellWeight (g : ℝ) (L : Fin 4 → ℝ) : ℝ :=
  (sqE L)⁻¹ * (1 + |sqE L + g|) ^ (-(3 / 2 : ℝ))

theorem shell_nonneg (g : ℝ) (L : Fin 4 → ℝ) : 0 ≤ shellWeight g L :=
  mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)

private theorem integrable_line (g : ℝ) :
    Integrable fun t : ℝ => (1 + |t + g|) ^ (-(3 / 2 : ℝ)) := by
  have h : Integrable fun t : ℝ => (1 + ‖t‖) ^ (-(3 / 2 : ℝ)) :=
    integrable_one_add_norm (by simp; norm_num)
  exact h.comp_add_right g

/-- **The integral over the shell is bounded uniformly.** -/
theorem shell_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℝ, Integrable (shellWeight g) ∧ ∫ L, shellWeight g L ≤ C := by
  set c : ℝ := Real.pi ^ (((4 : ℕ) : ℝ) / 2) / Real.Gamma ((4 : ℕ) / 2) with hc
  have hc0 : 0 < c := div_pos (by positivity) (Real.Gamma_pos_of_pos (by norm_num))
  refine ⟨c * ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ)), by positivity, fun g => ?_⟩
  have e : ∫ L, shellWeight g L = c * ∫ t in Ioi (0 : ℝ), (1 + |t + g|) ^ (-(3 / 2 : ℝ)) := by
    refine (QED.DimReg.OneLoopBridgeNum.integral_radial (D := 4) (by norm_num)
      (fun u : ℝ => u⁻¹ * (1 + |u + g|) ^ (-(3 / 2 : ℝ)))).trans ?_
    rw [smul_eq_mul]
    refine congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_)
    simp only [smul_eq_mul]
    rw [show ((4 : ℕ) : ℝ) / 2 - 1 = 1 by norm_num, Real.rpow_one, ← mul_assoc,
      mul_inv_cancel₀ ht.ne', one_mul]
  have hpos : 0 < ∫ t in Ioi (0 : ℝ), (1 + |t + g|) ^ (-(3 / 2 : ℝ)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun t => by positivity)
      (integrable_line g).integrableOn]
    have : Function.support (fun t : ℝ => (1 + |t + g|) ^ (-(3 / 2 : ℝ))) = univ :=
      eq_univ_of_forall fun t => (by positivity : (0 : ℝ) < (1 + |t + g|) ^ (-(3 / 2 : ℝ))).ne'
    rw [this, univ_inter]
    simp
  constructor
  · by_contra h
    have h0 := integral_undef h
    rw [e] at h0
    exact (mul_pos hc0 hpos).ne' h0
  · rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    refine (setIntegral_le_integral (integrable_line g) (.of_forall fun t => by positivity)).trans
      (le_of_eq ?_)
    exact integral_add_right_eq_self (fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ))) g

end QED.FourLoop.InnerLight

end
