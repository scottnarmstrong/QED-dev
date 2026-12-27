/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.Weights
public import QED.FourLoop.SetThree.Num.CentreColumns

/-!
# The path in the disc around `T = 4`

Generated file: the panel, the segments and the growth on their pieces.
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The disc and the weights. -/
def base4 : Panel := centre wtUp

/-- Segment 1 of the path. -/
def path4s1 : Leg :=
  ⟨⟨3, 0⟩, ⟨1, 0⟩, 8, 8,
    [124, 112, 103, 95, 89, 84, 79, 75]⟩

/-- Segment 2 of the path. -/
def path4s2 : Leg :=
  ⟨⟨3, 0⟩, ⟨1, 0⟩, 4, 8,
    [145, 133, 123, 114, 110, 108, 106, 103]⟩

/-- The path. -/
def path4 : List Leg := [path4s1, path4s2]

end QED.FourLoop.SetThree.Num.Final
