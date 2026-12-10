/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactP1Combined0
public import QED.ThreeLoopE.SetEMastersI4OuterExactP1Prune

/-!
# Set (e), master I₄: combined endpoint 1, group 2
-/

@[expose] public section

namespace QED.ThreeLoopE

/-- Scalar expression for this group of endpoint 1. -/
def i4ExactP1Grouped00At01 : I4ExactFiniteValue :=
  i4ExactFiniteListSum [
  .mul (.rational ⟨[-1, -4, -4], [0, 2, 2]⟩) (.piSquared),
  ]

theorem i4_exact_p1_grouped_00_at_01 :
    i4ExactP1CheckGroup (i4ExactOuterRoot .zero) (.constant 1)
      (((i4ExactP1Prune i4ExactP1Combined0).drop 8).take 8)
      i4ExactP1Grouped00At01 = true := by
  decide +kernel

end QED.ThreeLoopE

end
