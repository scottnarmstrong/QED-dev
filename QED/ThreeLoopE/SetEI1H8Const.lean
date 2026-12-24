/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H8ValueGt
public import QED.ThreeLoopE.SetEI1H8ValueLt
import QED.ThreeLoopE.SetEI1WB2EqGt
import QED.ThreeLoopE.SetEI1WB2EqLt
import Mathlib.Tactic.Ring

/-!
# The constants of `H8.ValueGt` and `H8.ValueLt`

`constGt`, `constLt`: the sums over the results of the units of the `u` step are the tables
`i1WB2Gt` and `i1WB2Lt`. These are `WB2Gt.eq` and `WB2Lt.eq` in the form of `H8.outVal`.
-/

public section

open QED.Polylog

namespace QED.ThreeLoopE.H8

/-- **The constants, chart `gt`.** -/
theorem constGt : ConstGt := by
  intro s hs g hg K L h1 h2
  rw [← WB2Gt.eq hs hg h1 h2, show kWord K s = fun v => mwordK K 0 (v.map Nat.pred) s from rfl,
    show kWord L g = fun v => mwordK L 0 (v.map Nat.pred) g from rfl]
  simp only [outVal, unitsGt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    i1WB2Const, WB2Gt.coef1, WB2Gt.val1, preGt1, WB2Gt.coef3, WB2Gt.val3, preGt3, WB2Gt.coef4,
    WB2Gt.val4, preGt4, WB2Gt.coef5, WB2Gt.val5, preGt5, WB2Gt.coef7, WB2Gt.val7, preGt7, uGt1,
    uGt3, uGt3z, uGt3t, uGt4, uGt4z, uGt4t, uGt5, uGt5z, uGt5t, uGt7, uGt7z]
  ring

/-- **The constants, chart `lt`.** -/
theorem constLt : ConstLt := by
  intro s hs g hg K L h1 h2
  rw [← WB2Lt.eq hs hg h1 h2, show kWord K s = fun v => mwordK K 0 (v.map Nat.pred) s from rfl,
    show kWord L g = fun v => mwordK L 0 (v.map Nat.pred) g from rfl]
  simp only [outVal, unitsLt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    i1WB2Const, WB2Lt.coef1, WB2Lt.val1, preLt1, WB2Lt.coef2, WB2Lt.val2, preLt2, WB2Lt.coef3,
    WB2Lt.val3, preLt3, WB2Lt.coef4, WB2Lt.val4, preLt4, WB2Lt.coef5, WB2Lt.val5, preLt5, uLt1,
    uLt1z, uLt2, uLt2z, uLt3, uLt3z, uLt3t, uLt4, uLt4z, uLt4t, uLt5, uLt5z, uLt5t]
  ring

end QED.ThreeLoopE.H8

end
