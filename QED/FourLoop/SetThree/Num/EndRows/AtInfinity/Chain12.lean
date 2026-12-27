/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.EndRowCheck

/-!
# The rows at infinity: the chain 12
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.AtInfinity
open QED.Quadrature.EndRow

/-- The coefficients of the power 0 of the logarithm. -/
def row12_0 : List QED.Quadrature.ComplexPanel.Stair :=
  [[(34, ⟨1, 3816444793⟩)], [], [], [], [(75, ⟨1, 30888050295943506952192⟩)], [(75, ⟨1,
  4891117506269500407808⟩)], [], [], [], [], [], [], [(88, ⟨1, 308701959275864091837595648⟩)],
  [(91, ⟨1, 2430045354758295284938178560⟩)], [], [], [], [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
  [(32, ⟨1, 3644875208⟩)]]

/-- The coefficients of the power 1 of the logarithm. -/
def row12_1 : List QED.Quadrature.ComplexPanel.Stair :=
  [[(30, ⟨1, 1036001432⟩)], [], [], [], [(72, ⟨1, 1061267284002087108608⟩)], [(72, ⟨1,
  3877751858439680688128⟩)], [], [], [], [], [], [], [(85, ⟨1, 2662982773209173082505216⟩)],
  [(88, ⟨1, 25590875397357596152168448⟩)], [], [], [], [], [], [], [], [], [], [], [], [], [],
  [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
  []]

/-- The chain 12. -/
def chain12 : Chain :=
  ⟨12, 22166154415964160, 1, 14, [116, 149, 165, 156, 167, 168, 162, 164, 164, 164, 150, 154,
  181, 186, 157, 161, 160, 165, 163, 159, 159, 159, 160, 168, 159, 160, 161, 161, 160, 161, 150,
  157, 157, 162, 165, 162, 160, 155, 157, 154, 150, 147, 151, 145, 136, 142, 145, 146, 139, 139,
  116], [row12_0, row12_1]⟩

end QED.FourLoop.SetThree.Num.AtInfinity
end
