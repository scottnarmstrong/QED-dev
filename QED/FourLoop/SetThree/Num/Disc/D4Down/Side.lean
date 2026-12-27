/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D4Down.Path

/-!
# The segments of the path from `4` down
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem side4Down : ∀ l ∈ path4Down, l.side = true := by decide +kernel

end QED.FourLoop.SetThree.Num.Final
