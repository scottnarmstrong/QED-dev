/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.Weights

/-!
# The path in the disc around `T = 31/16`

Generated file: the panel, the segments and the growth on their pieces.
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The disc and the weights. -/
def base31 : Panel :=
  ⟨⟨31, 0⟩, ⟨5, 0⟩, 16, 0, 0, [], wtDown⟩

/-- Segment 1 of the path. -/
def path31s1 : Leg :=
  ⟨⟨0, 0⟩, ⟨-1, 0⟩, 1, 8,
    [95, 95, 97, 101, 105, 110, 115, 120]⟩

/-- The path. -/
def path31 : List Leg := [path31s1]

end QED.FourLoop.SetThree.Num.Final
