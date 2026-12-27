/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.Weights

/-!
# The path in the disc around `T = 63/2`

Generated file: the panel, the segments and the growth on their pieces.
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The disc and the weights. -/
def base63 : Panel :=
  ⟨⟨63, 0⟩, ⟨17, 0⟩, 2, 0, 0, [], wtUp⟩

/-- Segment 1 of the path. -/
def path63s1 : Leg :=
  ⟨⟨0, 0⟩, ⟨1, 0⟩, 1, 12,
    [411, 362, 326, 297, 274, 254, 239, 229, 220, 211, 203, 208]⟩

/-- The path. -/
def path63 : List Leg := [path63s1]

end QED.FourLoop.SetThree.Num.Final
