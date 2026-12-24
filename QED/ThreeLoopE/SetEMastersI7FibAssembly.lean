/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7FibSteps
import QED.Polylog.MovingWordIntegral

/-!
# The three integrations of the I7 fiber

Each integrand is a sum of simple poles times words, or of a double pole in the innermost case.
Integrability of the total is known, so the integral is the sum of the regularized values.
-/

public section

open MeasureTheory Set Real QED.Polylog

namespace QED.ThreeLoopE

variable {s a z : ℝ}

/-- **The innermost integral.** -/
theorem i7Fib_integral_sigma (hs : 0 < s) (ha : 0 < a) (hz : 0 < z)
    (hi : IntegrableOn (i7FibDensity s a z) (Ioi 0)) :
    ∫ g in Ioi (0 : ℝ), i7FibDensity s a z g = i7FibW₂ s a z := by
  obtain ⟨hr, h⟩ := i7Fib_integral_density hs ha hz hi
  have p1 := i7FibU₁_pos hs ha hz
  have p2 := i7FibU₂_pos hs ha hz
  have p3 := i7FibU₃_pos hs ha hz
  have p4 := i7FibU₄_pos hs ha hz
  rw [h, i7FibW₂, mword_integral _ ?_ hr fun t ht => i7Fib_rest_eq_words hs ha hz ht]
  simp only [i7FibTerms, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, one_pos, p1, p2, p1.le, p2.le, p3.le, p4.le, le_refl, true_or]

/-- **The second integral.** -/
theorem i7Fib_integral_V (hs : 0 < s) (ha : 0 < a)
    (hi : IntegrableOn (fun z => i7FibJac s a z * i7FibW₂ s a z) (Ioi 0)) :
    ∫ z in Ioi (0 : ℝ), i7FibJac s a z * i7FibW₂ s a z = i7FibW₃ s a := by
  have hR (k : ℕ) : 0 ≤ i7FibRV s a k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact (i7FibRV_pos hs ha k).le
  refine MwordSum.integral hR (i7FibPolesV s a) ?_ hi fun z hz => i7Fib_integrand_V hs ha hz
  simp [i7FibPolesV, hR]

/-- **The third integral.** -/
theorem i7Fib_integral_A (hs : 0 < s) (hi : IntegrableOn (i7FibW₃ s) (Ioi 0)) :
    ∫ a in Ioi (0 : ℝ), i7FibW₃ s a = i7FibW₄ s := by
  have hR (k : ℕ) : 0 ≤ i7FibRA s k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact (i7FibRA_pos hs k).le
  rw [MwordSum.integral hR [((s + 1) / s, (0 : ℝ), i7FibOutA)] (by simp) hi
    fun a ha => i7Fib_integrand_A hs ha]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, i7FibW₄,
    i7FibValueA]
  rfl

end QED.ThreeLoopE
