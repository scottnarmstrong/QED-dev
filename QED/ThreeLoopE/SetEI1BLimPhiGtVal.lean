/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BLimPhiGt
public import QED.ThreeLoopE.SetEI1BRayId
import Mathlib.Tactic.LinearCombination

/-!
# Side B, chart `gt`: the limit `w → ∞`, without a condition

`i1BGt_limPhi` is `I1BGtLimPhi`: the limit of the density at fixed `s` is the polynomial in `log w`
with the coefficients `i1CorrPhiGt k s`.
-/

public section

open Real QED.Polylog

namespace QED.ThreeLoopE

/-- The limit of a table in the form of the identity theorem, with `Z = 2 Y`. -/
theorem i1BGtTop_eq (T : List I1TabTerm) (s Y : ℝ) :
    i1BGtTop T s Y = rayTab (fun _ => false) i1BGtTau id 0 (-1 / 2) false T s (2 * Y) := by
  have hr : i1BGtRho = fun i => i1WB2GGt (i1BGtTau i) := by
    funext i
    match i with
    | 0 | _ + 1 => simp [i1BGtRho, i1BGtTau, i1WB2GGt]
  have hY : ((-1 / 2 : ℚ) : ℝ) * (2 * Y) = -1 * Y + 0 := by push_cast; ring
  unfold i1BGtTop rayTab
  rw [hr]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  simp only [rayGLim, hY, Bool.false_eq_true, ite_false, id_eq, Rat.cast_zero, zero_mul]

/-- The limit form of row 6 is the profile at `w = ∞`. -/
theorem i1BGt_phiId : I1BGtPhiId := by
  intro s _ Y
  have h := i1BGtPhi_id s (2 * Y)
  rw [i1BGtTop_eq, h]
  simp only [cutPoly_eval, Finset.sum_range_succ, Finset.sum_range_zero, i1CorrPhiGt]
  ring

/-- **The limit `w → ∞`** at fixed `s`, chart `gt`. -/
theorem i1BGt_limPhi : I1BGtLimPhi := i1BGt_limPhi_of i1BGt_phiId

end QED.ThreeLoopE

end
