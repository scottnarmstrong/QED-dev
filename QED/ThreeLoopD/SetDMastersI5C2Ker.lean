/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C1Ker

/-!
# Set (d), master `I₅`: the second Taylor coefficient of the kernel as an integral

With `N_ε = N₀ (1 + (1 - 2 log 2) ε + (2 log² 2 - 2 log 2 + 2 - π²/6) ε² + …)`, `N₀ = 2/π`,
and the Taylor coefficients `i5KerIC t k` of the angular integral (integrals of the pointwise
coefficients, `QED.ThreeLoopD.i13Jet_i5KerI`),

  `K₂(t) = (2 log² 2 - 2 log 2 + 2 - π²/6) K₀(t) + (1 - 2 log 2) (2/π) i5KerIC t 1`
    `+ (2/π) i5KerIC t 2`

(`QED.ThreeLoopD.i5KerC_two_eq`), and the pointwise second coefficient is, with `L = log (1 - z²)`
and `Tₖ = i5TriC t w k` (`QED.ThreeLoopD.i5KerFC_two`),

  `w⁻¹ √(1 - z²) (T₂ - L T₁ + L²/2 T₀)`, `w = t - 2i√t z`.

Nothing here depends on the bubble factor.

## Main results

* `QED.ThreeLoopD.i5KerC_two_eq`, `QED.ThreeLoopD.i5KerFC_two`, `QED.ThreeLoopD.i5TriFC_two`.
-/

@[expose] public section

open MeasureTheory Set Complex

namespace QED.ThreeLoopD

/-- **The second Taylor coefficient of the kernel**. -/
theorem i5KerC_two_eq {t : ℝ} (ht : 0 < t) :
    i5KerC t 2 =
      (2 * (Real.log 2 : ℂ) ^ 2 - 2 * (Real.log 2 : ℂ) + 2 - (Real.pi : ℂ) ^ 2 / 6) * i5Ker 0 t +
        (1 - 2 * (Real.log 2 : ℂ)) * (2 / (Real.pi : ℂ) * i5KerIC t 1) +
        2 / (Real.pi : ℂ) * i5KerIC t 2 := by
  rw [i5KerC_eq ht, i5Ker_zero_eq_KerIC ht]
  simp only [i13Cauchy, Finset.sum_range_succ, Finset.sum_range_zero, i8NC_zero, i8NC_one,
    i8NC_two]
  ring

/-- The second coefficient of the triangle integrand: `U⁻¹ X⁻¹ (2 log U - log X)² / 2`. -/
theorem i5TriFC_two (t : ℝ) (w : ℂ) (q : ℝ × ℝ) :
    i5TriFC t w q 2 = ((1 + q.1 + q.2 : ℝ) : ℂ)⁻¹ * (i5X t w q)⁻¹ * (i5TriL t w q ^ 2 / 2) := by
  simp [i5TriFC]

/-- The second coefficient of the integrand:
`w⁻¹ √(1 - z²) (T₂ - log (1 - z²) T₁ + log² (1 - z²)/2 T₀)`. -/
theorem i5KerFC_two (t z : ℝ) :
    i5KerFC t z 2 = (i5W t z)⁻¹ * (((√(1 - z ^ 2) : ℝ) : ℂ) * (i5TriC t (i5W t z) 2 -
      ((Real.log (1 - z ^ 2) : ℝ) : ℂ) * i5TriC t (i5W t z) 1 +
      ((Real.log (1 - z ^ 2) : ℝ) : ℂ) ^ 2 / 2 * i5Tri 0 t (i5W t z))) := by
  simp only [i5KerFC, i13Cauchy, i5WtC, Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  rw [i5TriC_zero]
  norm_num [Nat.factorial]
  left
  ring

end QED.ThreeLoopD
