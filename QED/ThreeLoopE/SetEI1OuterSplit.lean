/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Final
import QED.Polylog.FinitePartSwap

/-!
# The outer split of a finite part (`I1H3`)

If `F` and `G` have iterated finite parts `a` and `b` and only the sum `F + G` is integrable, the
integral of the sum is `a + b`: both numbers are iterated finite parts of `F + G`, and iterated
finite parts are unique.
-/

public section

open MeasureTheory QED.Polylog

namespace QED.ThreeLoopE

/-- **H3**, the outer split. -/
theorem i1H3 : I1H3 := fun F G _ _ hF hG hi =>
  (hasIterFP_of_integrable (F := fun x y => F x y + G x y) hi).unique (hF.add hG)

end QED.ThreeLoopE
