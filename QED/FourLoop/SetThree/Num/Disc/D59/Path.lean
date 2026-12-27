/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.Weights

/-!
# The path in the disc around `T = 59/8`

Generated file: the panel, the segments and the growth on their pieces.
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The disc and the weights. -/
def base59 : Panel :=
  ⟨⟨59, 0⟩, ⟨13, 0⟩, 8, 0, 0, [], wtUp⟩

/-- Segment 1 of the path. -/
def path59s1 : Leg :=
  ⟨⟨0, 0⟩, ⟨1, 0⟩, 1, 8,
    [408, 365, 332, 310, 293, 278, 264, 252]⟩

/-- The path. -/
def path59 : List Leg := [path59s1]

end QED.FourLoop.SetThree.Num.Final
