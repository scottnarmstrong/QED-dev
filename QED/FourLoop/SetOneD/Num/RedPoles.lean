/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedMatrix
public import QED.FourLoop.SetOneD.Num.Rel.Poles

/-!
# The poles of the masters of the reduction

`masterPoles`: the hypothesis `MasterPoles` for the reduction of the words of group I(d).
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.Red

open Rel

theorem hasOrder_master {a : ℕ} (ha : a < 38) : HasOrder (masterKeys.getD a 0)
    (decide (36 ≤ a)) (if a < 36 then scale.getD a 0 else 3) := by
  interval_cases a
  · exact order0
  · exact order1
  · exact order2
  · exact order3
  · exact order4
  · exact order5
  · exact order6
  · exact order7
  · exact order8
  · exact order9
  · exact order10
  · exact order11
  · exact order12
  · exact order13
  · exact order14
  · exact order15
  · exact order16
  · exact order17
  · exact order18
  · exact order19
  · exact order20
  · exact order21
  · exact order22
  · exact order23
  · exact order24
  · exact order25
  · exact order26
  · exact order27
  · exact order28
  · exact order29
  · exact order30
  · exact order31
  · exact order32
  · exact order33
  · exact order34
  · exact order35
  · exact order36
  · exact order37

/-- **The orders of the poles of the masters.** -/
theorem masterPoles (ρ : ℝ → ℝ) (z : ℝ) : (reduction ρ z).MasterPoles :=
  fun a => hasOrder_master a.2

end QED.FourLoop.QuenchedLoop.Num.Red
