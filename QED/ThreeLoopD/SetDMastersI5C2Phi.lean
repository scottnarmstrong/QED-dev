/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2AtOne
public import QED.ThreeLoopD.SetDMastersI5C2AtZero
public import QED.ThreeLoopD.SetDMastersI5C2Shuffle

/-!
# The harmonic polylogarithm primitive in the radial coordinate

The chain rule gives the radial derivative. Its difference from the actual
second radial coefficient is precisely the difference between the second
kernel coefficient and the HPL expression.
-/

public section

open Set Real QED.Polylog

namespace QED.ThreeLoopD

/-- Derivative of the HPL primitive after the radial substitution. -/
theorem hasDerivAt_i5Phi2Xi {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => i5Phi2 (i13Xi u)) (i5G2x (i13Xi t)) t := by
  have hx : i13Xi t ∈ Ioo (0 : ℝ) 1 := ⟨i13Xi_pos ht.le, i13Xi_lt_one ht⟩
  have h := (hasDerivAt_i5Phi2 hx).comp t (hasDerivAt_i13Xi ht)
  rw [i5Phi2D_mul_eq_linear hx, ← i5G2x_eq_linear hx] at h
  exact h

/-- The radial primitive is continuous up to the endpoint `t = 0`. -/
theorem continuousOn_i5Phi2Xi : ContinuousOn (fun t => i5Phi2 (i13Xi t)) (Ici 0) :=
  continuousOn_i5Phi2.comp continuous_i13Xi.continuousOn fun _ ht =>
    ⟨i13Xi_pos ht, i13Xi_le_one ht⟩

/-- The difference between the constants at the two ends of the radial primitive. -/
theorem i5Phi2Xi_endpoint_difference :
    (143 + π ^ 2 / 6 + 2 * zeta3) - i5Phi2 (i13Xi 0) =
      -29 / 40 * π ^ 4 + 25 / 6 * π ^ 2 * zeta3 + 4 * π ^ 2 * log 2 -
        37 / 6 * π ^ 2 - 36 * zeta3 - 49 / 2 * zeta5 + 143 := by
  rw [i13Xi_zero, i5Phi2_one]
  ring

/-- The derivative agrees with the radial coefficient up to the second kernel term. -/
theorem i5C2_radial_sub_hpl {t : ℝ} (ht : 0 < t) :
    i5C2Radial t - i5G2x (i13Xi t) = t * (i5KerC t 2).re - i5K2x (i13Xi t) := by
  rw [i5C2_radial_eq_lower_closed ht, i8_log_eq ht, i13Be2r_eq]
  unfold i5G2x i13Be1r
  ring

end QED.ThreeLoopD
