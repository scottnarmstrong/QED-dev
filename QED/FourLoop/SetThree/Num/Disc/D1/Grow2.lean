/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D1.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# The growth on the segment 2 of the path around `T = 1`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem grow1s2 : (path1s2.side &&
    growTest base1 sysRows 50 1000 path1s2) = true := by decide +kernel

end QED.FourLoop.SetThree.Num.Final
