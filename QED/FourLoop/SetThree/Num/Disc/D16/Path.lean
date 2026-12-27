/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.Weights

/-!
# The path in the disc around `T = 16`

Generated file: the panel, the segments and the growth on their pieces.
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The disc and the weights. -/
def base16 : Panel :=
  ⟨⟨16, 0⟩, ⟨7, 0⟩, 1, 0, 0, [], wtUp⟩

/-- Segment 1 of the path. -/
def path16s1 : Leg :=
  ⟨⟨-16, 8⟩, ⟨4, 8⟩, 20, 8,
    [596, 603, 609, 630, 588, 549, 514, 493]⟩

/-- Segment 2 of the path. -/
def path16s2 : Leg :=
  ⟨⟨0, 16⟩, ⟨12, 0⟩, 20, 8,
    [601, 620, 571, 512, 485, 482, 466, 407]⟩

/-- Segment 3 of the path. -/
def path16s3 : Leg :=
  ⟨⟨16, 8⟩, ⟨4, -8⟩, 20, 8,
    [308, 304, 312, 320, 328, 303, 281, 261]⟩

/-- The path. -/
def path16 : List Leg := [path16s1, path16s2, path16s3]

end QED.FourLoop.SetThree.Num.Final
