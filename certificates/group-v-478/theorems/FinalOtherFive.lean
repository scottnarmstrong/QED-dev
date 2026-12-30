/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.CloseGenerated
public import QED.FourLoop.GroupV.OtherFive.Assembly.OtherFiveCoefficient
public import QED.FourLoop.GroupV.OtherFive.TargetFromLists
public import QED.Build478.PathSeamChecks

/-!
# The coefficient of the 478 diagrams of the sets 1, 2, 4, 5 and 6

The two lists of relations reduce the target to 283 final integrals, the matrix gives their
differential equations, and the certified row gives their weighted sum. The centre of the theorem is
a decimal with 64 places. The row is computed at an exact fraction, and the distance of the two is
paid from the margin of the row.
-/

public section

namespace QED.FourLoop.GroupV.OtherFive.Assembly.FinalTheorem

/-- The centre for the 478 diagrams, a decimal with 64 places. -/
@[expose] def otherFiveNumber : ℚ :=
  -15549449642044675553391681324165762951294268235891631744640396548 / 10 ^ 64

/-- A bound of the weighted sum around one centre gives a bound around another one, if the margin
pays for the distance. -/
theorem scalarBound_recentre {G : ℝ → Fin 857 → ℝ} {c : ℕ → ℕ → ℚ} {v w ε δ : ℚ}
    (h : ScalarBound G c v ε) (move : |v - w| + ε ≤ δ) : ScalarBound G c w δ := by
  have hm : ((|v - w| + ε : ℚ) : ℝ) ≤ (δ : ℝ) := Rat.cast_le.mpr move
  have ht := abs_sub_le (total G c) (((196608 : ℚ) : ℝ) * v) (((196608 : ℚ) : ℝ) * w)
  have hd : |((196608 : ℚ) : ℝ) * v - ((196608 : ℚ) : ℝ) * w| = 196608 * |(v : ℝ) - w| := by
    rw [← mul_sub, abs_mul]
    norm_num
  rw [hd] at ht
  unfold ScalarBound at h ⊢
  push_cast at h hm ht ⊢
  linarith

/-- The certified row bounds the weighted sum around the decimal centre. -/
theorem scalar_near_decimal :
    ScalarBound Basis.model.value finalWeights otherFiveNumber (8 / 10 ^ 51) :=
  scalarBound_recentre scalar (by unfold otherFiveNumber; decide +kernel)

/-- **The coefficient of the 478 diagrams of the sets 1, 2, 4, 5 and 6.** The five sets together
have a coefficient, and each coefficient differs from the decimal number by at most
`8 / 10 ^ 51`. -/
theorem otherFive_coefficient_near_478 :
    (∃ a : ℝ, IsOtherFiveSetsCoefficient a) ∧
      ∀ a : ℝ, IsOtherFiveSetsCoefficient a →
        |a - (-1.5549449642044675553391681324165762951294268235891631744640396548)| ≤
          8 / 10 ^ 51 := by
  have h := exists_and_near_otherFiveSets
    (scalarValueData laurentChecks Path.FormC.PathSeam.pathChecks scalar_near_decimal)
  have hv : (otherFiveNumber : ℝ) =
      -1.5549449642044675553391681324165762951294268235891631744640396548 := by
    unfold otherFiveNumber
    norm_num
  simpa only [hv, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using h

end QED.FourLoop.GroupV.OtherFive.Assembly.FinalTheorem
