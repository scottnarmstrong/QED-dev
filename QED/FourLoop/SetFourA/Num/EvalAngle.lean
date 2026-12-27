/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.EvalRay
public import QED.FourLoop.SetFourA.Num.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The function `dilogAngle` by the Bernoulli series

Two formulas for `dilogAngle v θ` with `0 < θ < π`, one for each branch of the evaluation, and the
symmetry for the angles between `π` and `2 π`.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Eval

noncomputable section

theorem dilogAngle_eq (v θ : ℝ) : dilogAngle v θ = ∫ s in (0 : ℝ)..v, rayIntegrand θ s := rfl

/-- The symmetry which reduces the angles above `π` to the angles below. -/
theorem dilogAngle_two_pi_sub (v θ : ℝ) :
    dilogAngle v (2 * Real.pi - θ) = -dilogAngle v θ := by
  unfold dilogAngle
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ => ?_
  change -Real.log s * Real.sin (2 * Real.pi - θ) / (1 - 2 * s * Real.cos (2 * Real.pi - θ) + s ^ 2)
    = -(-Real.log s * Real.sin θ / (1 - 2 * s * Real.cos θ + s ^ 2))
  rw [Real.sin_two_pi_sub, Real.cos_two_pi_sub]
  ring

theorem dilogAngle_pi (v : ℝ) : dilogAngle v Real.pi = 0 := by
  unfold dilogAngle
  simp

/-- **The direct form**, with `L = -log (1 - z) = a + i b`. The number `a` may be negative. -/
theorem dilogAngle_direct {v θ a b : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (hv0 : 0 < v)
    (hv1 : v ≤ 1)
    (ha : a = -Real.log ((1 - v * Real.cos θ) ^ 2 + (v * Real.sin θ) ^ 2) / 2)
    (hb : b = Real.arctan (v * Real.sin θ / (1 - v * Real.cos θ))) (hab : a ^ 2 + b ^ 2 ≤ 13 / 4) :
    dilogAngle v θ = b + -Real.log v * b - a * b / 2 + bernoulliIm a b := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hy : 0 < v * Real.sin θ := mul_pos hv0 hsin
  have hcos : Real.cos θ < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.neg_one_le_cos θ, Real.cos_le_one θ]
  have hx : 0 < 1 - v * Real.cos θ := by nlinarith
  set x := 1 - v * Real.cos θ
  set y := v * Real.sin θ
  have hN : 0 < x ^ 2 + y ^ 2 := by positivity
  have hea : Real.exp (-a) = √(x ^ 2 + y ^ 2) := by
    rw [ha, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN]
    congr 1
    ring
  have hroot : √(1 + (y / x) ^ 2) = √(x ^ 2 + y ^ 2) / x := by
    rw [show 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 by field_simp, Real.sqrt_div hN.le,
      Real.sqrt_sq hx.le]
  have hr : 0 < √(x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hN
  have hb0 : 0 < b := by
    rw [hb, ← Real.arctan_zero]
    exact Real.arctan_strictMono (div_pos hy hx)
  have hb1 : b < Real.pi := by
    rw [hb]
    linarith [Real.arctan_lt_pi_div_two (y / x), Real.pi_pos]
  have hc : x = Real.exp (-a) * Real.cos b := by
    rw [hea, hb, Real.cos_arctan, hroot]
    field_simp
  have hs : y = Real.exp (-a) * Real.sin b := by
    rw [hea, hb, Real.sin_arctan, hroot]
    field_simp
  rw [dilogAngle_eq, ray_direct h0 h1 hv0 hv1 hb0 hb1 hc hs hab]
  ring

/-- **The reflected form**, with `L = -log z = l + i θ`. -/
theorem dilogAngle_reflected {v θ a l : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi)
    (hv0 : Real.exp (-5) ≤ v) (hv1 : v ≤ 1) (hl : l = -Real.log v)
    (ha : a = -Real.log ((1 - v * Real.cos θ) ^ 2 + (v * Real.sin θ) ^ 2) / 2) :
    dilogAngle v θ = θ + a * θ - l * θ / 2 + bernoulliIm l θ := by
  rw [dilogAngle_eq, ray_reflected h0 h1 hv0 hv1, ha, hl]
  ring

end

end QED.FourLoop.SetFourA.Num.Eval
end
