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
def base4Down : Panel := centre wtDown

/-- Segment 1 of the path. -/
def path4Downs1 : Leg :=
  ⟨⟨-3, 0⟩, ⟨-1, 0⟩, 8, 8,
    [156, 139, 126, 117, 109, 103, 97, 93]⟩

/-- Segment 2 of the path. -/
def path4Downs2 : Leg :=
  ⟨⟨-3, 0⟩, ⟨-1, 0⟩, 4, 8,
    [185, 171, 161, 154, 148, 144, 141, 139]⟩

/-- The path. -/
def path4Down : List Leg := [path4Downs1, path4Downs2]

end QED.FourLoop.SetThree.Num.Final
