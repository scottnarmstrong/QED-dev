/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactP1Combined0
public import QED.ThreeLoopE.SetEMastersI4OuterExactP1Prune

/-!
# Set (e), master I₄: combined endpoint 1, group 03B0
-/

@[expose] public section

namespace QED.ThreeLoopE

/-- Scalar expression for this group of endpoint 1. -/
def i4ExactP1Grouped00At03B0 : I4ExactFiniteValue :=
  i4ExactFiniteListSum [
  .mul (.mul (.rational ⟨[1, 4, 4], [0, 2]⟩) (.piSquared)) (.logarithm ⟨[0, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-3, -12, -12], [0, 1]⟩) (.dilogarithm ⟨[1, 2], [0, 1]⟩)) (.logarithm
      ⟨[0, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-3, -12, -12], [0, 1]⟩) (.dilogarithm ⟨[1, 2], [0, 1]⟩)) (.logarithm
      ⟨[1, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-3, -12, -12], [0, 1]⟩) (.dilogarithm ⟨[0, 1], [1, 1]⟩)) (.logarithm
      ⟨[0, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[3, 12, 12], [0, 1]⟩) (.dilogarithm ⟨[0, 1], [1, 1]⟩)) (.logarithm ⟨[1,
      1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-6, -24, -24], [0, 1]⟩) (.dilogarithm ⟨[0, -1], [1, 1]⟩)) (.logarithm
      ⟨[0, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-3, -12, -12], [0, 1]⟩) (.dilogarithm ⟨[0, -1], [1, 1]⟩)) (.logarithm
      ⟨[1, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[3, 12, 12], [0, 1]⟩) (.dilogarithm ⟨[0, -1], [1]⟩)) (.logarithm ⟨[0,
      1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[3, 12, 12], [0, 1]⟩) (.dilogarithm ⟨[0, -1], [1]⟩)) (.logarithm ⟨[1,
      1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[3, 12, 12], [0, 1]⟩) (.dilogarithm ⟨[0, 0, 1], [1, 2, 1]⟩)) (.logarithm
      ⟨[0, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-3, -12, -12], [0, 1]⟩) (.dilogarithm ⟨[0, 0, 1], [1, 2, 1]⟩))
      (.logarithm ⟨[1, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-6, -24, -24], [0, 1]⟩) (.dilogarithm ⟨[-1, -1], [0, 1]⟩)) (.logarithm
      ⟨[1, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[3, 12, 12], [0, 1]⟩) (.dilogarithm ⟨[1, 1], [1, 2]⟩)) (.logarithm ⟨[1,
      1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-3, -12, -12], [0, 1]⟩) (.dilogarithm ⟨[1], [1, 1]⟩)) (.logarithm ⟨[1,
      1], [1, 2]⟩),
  .mul (.rational ⟨[1, 4, 4], [0, 2]⟩) (.pow (.logarithm ⟨[0, 1], [1, 2]⟩) 3),
  .mul (.mul (.rational ⟨[-3, -12, -12], [0, 1]⟩) (.pow (.logarithm ⟨[0, 1], [1, 2]⟩) 2))
      (.logarithm ⟨[1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[6, 24, 24], [0, 1]⟩) (.pow (.logarithm ⟨[0, 1], [1, 2]⟩) 2))
      (.logarithm ⟨[1, 1], [1, 2]⟩),
  .mul (.mul (.mul (.rational ⟨[-3, -12, -12], [0, 1]⟩) (.logarithm ⟨[0, 1], [1, 2]⟩))
      (.logarithm ⟨[1], [1, 2]⟩)) (.logarithm ⟨[1, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[33, 132, 132], [0, 2]⟩) (.logarithm ⟨[0, 1], [1, 2]⟩)) (.pow
      (.logarithm ⟨[1, 1], [1, 2]⟩) 2),
  .mul (.rational ⟨[2, 8, 8], [0, 1]⟩) (.pow (.logarithm ⟨[1, 1], [1, 2]⟩) 3),
  .mul (.rational ⟨[3, 12, 12], [0, 1]⟩) (.trilogarithm ⟨[0, 1], [1, 1]⟩),
  .mul (.rational ⟨[3, 12, 12], [0, 1]⟩) (.trilogarithm ⟨[0, -1], [1, 1]⟩),
  .mul (.rational ⟨[-3, -12, -12], [0, 1]⟩) (.trilogarithm ⟨[0, 0, 1], [1, 2, 1]⟩),
  .mul (.rational ⟨[6, 24, 24], [0, 1]⟩) (.trilogarithm ⟨[-1, -1], [0, 1]⟩),
  .mul (.rational ⟨[3, 12, 12], [0, 1]⟩) (.trilogarithm ⟨[1, 1], [1, 2]⟩),
  .mul (.rational ⟨[-3, -12, -12], [0, 1]⟩) (.trilogarithm ⟨[1], [1, 1]⟩),
  ]

theorem i4_exact_p1_grouped_00_at_03B0 :
    i4ExactP1CheckGroup (i4ExactOuterRoot .zero) (.constant 1)
      (((i4ExactP1Prune i4ExactP1Combined0).drop 28).take 2)
      i4ExactP1Grouped00At03B0 = true := by
  decide +kernel

end QED.ThreeLoopE

end
