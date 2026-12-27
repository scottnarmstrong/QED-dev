/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenPhotonChord

/-!
# Group IV(c): five places of the inner photon for a large parameter

* `step_power`: the power of the photon parameter `s ≥ 1` which one soft denominator leaves, at the
  cost of the power `1 / 8` of the denominator.
-/

@[expose] public section

open Complex MeasureTheory Set
open QED.TotalProof.Lbl (electronDen)

namespace QED.FourLoop.OpenPhoton

/-- **One soft denominator** at the parameter `s ≥ 1`. -/
theorem step_power : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 ≤ s → ∀ δ ∈ Ioc (0 : ℝ) 1,
    (s ^ 2)⁻¹ * ((step s)⁻¹ * (step s + δ)⁻¹) ≤
      C * δ ^ (-(1 / 8) : ℝ) * s ^ (-(17 / 16) : ℝ) := by
  refine ⟨4, by norm_num, fun s hs δ hδ => ?_⟩
  have h0 := step_pos hs
  have hs0 : 0 < s := by linarith
  have hd := hδ.1
  -- the sum of two numbers is at least their weighted geometric mean
  have h1 : step s ^ (7 / 8 : ℝ) * δ ^ (1 / 8 : ℝ) ≤ step s + δ := by
    calc _ ≤ (step s + δ) ^ (7 / 8 : ℝ) * (step s + δ) ^ (1 / 8 : ℝ) := by
          gcongr <;> linarith
      _ = step s + δ := by
          rw [← Real.rpow_add (by linarith)]; norm_num
  have h2 : (step s + δ)⁻¹ ≤ step s ^ (-(7 / 8) : ℝ) * δ ^ (-(1 / 8) : ℝ) := by
    rw [Real.rpow_neg h0.le, Real.rpow_neg hd.le, ← mul_inv]
    exact inv_anti₀ (by positivity) h1
  have h3 : (step s)⁻¹ * step s ^ (-(7 / 8) : ℝ) = step s ^ (-(15 / 8) : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h0]; norm_num
  have h4 : step s ^ (-(15 / 8) : ℝ) ≤ 4 * s ^ (15 / 16 : ℝ) := by
    have e : step s = (4 * s) ^ (-(1 / 2) : ℝ) := by
      rw [step, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num), one_div]
    rw [e, ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) hs0.le]
    norm_num
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (4 : ℝ) ^ (15 / 16 : ℝ) ≤ 4 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := Real.rpow_one 4
  have h5 : (s ^ 2)⁻¹ * s ^ (15 / 16 : ℝ) = s ^ (-(17 / 16) : ℝ) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_neg hs0.le, ← Real.rpow_add hs0]; norm_num
  calc _ ≤ (s ^ 2)⁻¹ * ((step s)⁻¹ * (step s ^ (-(7 / 8) : ℝ) * δ ^ (-(1 / 8) : ℝ))) := by gcongr
    _ = (s ^ 2)⁻¹ * (((step s)⁻¹ * step s ^ (-(7 / 8) : ℝ)) * δ ^ (-(1 / 8) : ℝ)) := by ring
    _ ≤ (s ^ 2)⁻¹ * ((4 * s ^ (15 / 16 : ℝ)) * δ ^ (-(1 / 8) : ℝ)) := by rw [h3]; gcongr
    _ = 4 * δ ^ (-(1 / 8) : ℝ) * ((s ^ 2)⁻¹ * s ^ (15 / 16 : ℝ)) := by ring
    _ = _ := by rw [h5]

end QED.FourLoop.OpenPhoton

end
