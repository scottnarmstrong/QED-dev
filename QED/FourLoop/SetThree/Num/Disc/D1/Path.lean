/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.Weights

/-!
# The path in the disc around `T = 1`

Generated file: the panel, the segments and the growth on their pieces.
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The disc and the weights. -/
def base1 : Panel :=
  ⟨⟨8, 0⟩, ⟨5, 0⟩, 8, 0, 0, [], wtDown⟩

/-- Segment 1 of the path. -/
def path1s1 : Leg :=
  ⟨⟨16, 8⟩, ⟨-4, 8⟩, 20, 8,
    [124, 127, 132, 143, 141, 139, 141, 145]⟩

/-- Segment 2 of the path. -/
def path1s2 : Leg :=
  ⟨⟨0, 16⟩, ⟨-12, 0⟩, 20, 8,
    [185, 214, 222, 226, 241, 259, 295, 306]⟩

/-- Segment 3 of the path. -/
def path1s3 : Leg :=
  ⟨⟨-16, 8⟩, ⟨-4, -8⟩, 20, 8,
    [272, 300, 334, 376, 444, 471, 509, 554]⟩

/-- The path. -/
def path1 : List Leg := [path1s1, path1s2, path1s3]

end QED.FourLoop.SetThree.Num.Final
