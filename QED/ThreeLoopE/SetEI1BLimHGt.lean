/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BRayGt
public import QED.ThreeLoopE.SetEI1BRayId
import Mathlib.Tactic.FieldSimp

/-!
# Side B, chart `gt`: the limit at the origin

`i1BGt_limH` is `I1BGtLimH`: the limit of the density for `s = v w`, `w → 0`, is the polynomial in
`log w` with the coefficients `i1CorrHGt k v`.
-/

public section

open Real QED.Polylog

namespace QED.ThreeLoopE

namespace I1BGtOrigin

theorem big_eq : big = i1BGtBig := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | n + 8 => simp [big, i1BGtBig]

theorem rho_eq : rho = fun i => i1WB2GGt (i1BGtTauH i) := by
  funext i
  match i with
  | 0 | 1 | 2 | _ + 3 => rfl

/-- The limit of a table in the form of the identity theorem. -/
theorem table_eq (T : List I1TabTerm) (v Y : ℝ) :
    table T v Y = rayTab i1BGtBig i1BGtTauH id 1 (-1) true T v (-Y) := by
  unfold table rayTab
  rw [big_eq, rho_eq]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  simp [rayGLim]

end I1BGtOrigin

open I1BGtOrigin in
/-- **The limit at the origin**, chart `gt`. -/
theorem i1BGt_limH : I1BGtLimH := by
  refine i1BGtLimH_of_eq fun v hv Y => ?_
  have h := i1BGtH_id v (-Y)
  have h0 : v + 1 ≠ 0 := by positivity
  simp only [i1BGtRay, table_eq, cutPoly_eval, Finset.sum_range_succ, Finset.sum_range_zero,
    i1CorrHGt]
  have h2 : 2 * v + 2 ≠ 0 := by positivity
  field_simp
  linear_combination 2 * h

end QED.ThreeLoopE
