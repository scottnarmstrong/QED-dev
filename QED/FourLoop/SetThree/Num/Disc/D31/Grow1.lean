/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D31.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# The growth on the segment 1 of the path around `T = 31/16`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem grow31s1 : (path31s1.side &&
    growTest base31 sysRows 50 1000 path31s1) = true := by decide +kernel

end QED.FourLoop.SetThree.Num.Final
