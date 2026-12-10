/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactP1Combined0
public import QED.ThreeLoopE.SetEMastersI4OuterExactP1Prune

/-!
# Set (e), master I₄: combined endpoint 1, group 3
-/

@[expose] public section

namespace QED.ThreeLoopE

/-- Scalar expression for this group of endpoint 1. -/
def i4ExactP1Grouped00At02 : I4ExactFiniteValue :=
  i4ExactFiniteListSum [
  .mul (.mul (.rational ⟨[1, 4, 4], [0, 3]⟩) (.piSquared)) (.logarithm ⟨[1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-7, -28, -28], [0, 6]⟩) (.piSquared)) (.logarithm ⟨[1, 1], [1, 2]⟩),
  .mul (.rational ⟨[-3, -12, -12], [0, 1]⟩) (.zetaThree),
  .mul (.mul (.rational ⟨[-3, -12, -12], [0, 1]⟩) (.dilogarithm ⟨[0, 1], [1, 2]⟩)) (.logarithm
      ⟨[0, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-5, -20, -20], [0, 1]⟩) (.dilogarithm ⟨[0, -1], [1, 1]⟩)) (.logarithm
      ⟨[0, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-5, -20, -20], [0, 1]⟩) (.dilogarithm ⟨[0, -1], [1, 1]⟩)) (.logarithm
      ⟨[1, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[2, 8, 8], [0, 1]⟩) (.dilogarithm ⟨[0, -1], [1]⟩)) (.logarithm ⟨[0, 1],
      [1, 2]⟩),
  .mul (.mul (.rational ⟨[3, 12, 12], [0, 1]⟩) (.dilogarithm ⟨[1, 1], [1, 2]⟩)) (.logarithm ⟨[1,
      1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-5, -20, -20], [0, 1]⟩) (.dilogarithm ⟨[1, 2], [1, 1]⟩)) (.logarithm
      ⟨[0, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-5, -20, -20], [0, 1]⟩) (.dilogarithm ⟨[1, 2], [1, 1]⟩)) (.logarithm
      ⟨[1, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-1, -4, -4], [0, 1]⟩) (.pow (.logarithm ⟨[0, 1], [1, 2]⟩) 2))
      (.logarithm ⟨[1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[13, 52, 52], [0, 2]⟩) (.pow (.logarithm ⟨[0, 1], [1, 2]⟩) 2))
      (.logarithm ⟨[1, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[17, 68, 68], [0, 1]⟩) (.logarithm ⟨[0, 1], [1, 2]⟩)) (.pow (.logarithm
      ⟨[1, 1], [1, 2]⟩) 2),
  .mul (.rational ⟨[1, 4, 4], [0, 3]⟩) (.pow (.logarithm ⟨[1], [1, 2]⟩) 3),
  .mul (.mul (.rational ⟨[-1, -4, -4], [0, 1]⟩) (.pow (.logarithm ⟨[1], [1, 2]⟩) 2)) (.logarithm
      ⟨[1, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[1, 4, 4], [0, 1]⟩) (.logarithm ⟨[1], [1, 2]⟩)) (.pow (.logarithm ⟨[1,
      1], [1, 2]⟩) 2),
  .mul (.rational ⟨[32, 128, 128], [0, 3]⟩) (.pow (.logarithm ⟨[1, 1], [1, 2]⟩) 3),
  .mul (.rational ⟨[3, 12, 12], [0, 1]⟩) (.trilogarithm ⟨[0, 1], [1, 2]⟩),
  .mul (.rational ⟨[5, 20, 20], [0, 1]⟩) (.trilogarithm ⟨[0, -1], [1, 1]⟩),
  .mul (.rational ⟨[-2, -8, -8], [0, 1]⟩) (.trilogarithm ⟨[0, -1], [1]⟩),
  ]

theorem i4_exact_p1_grouped_00_at_02 :
    i4ExactP1CheckGroup (i4ExactOuterRoot .zero) (.constant 1)
      (((i4ExactP1Prune i4ExactP1Combined0).drop 16).take 8)
      i4ExactP1Grouped00At02 = true := by
  decide +kernel

end QED.ThreeLoopE

end
