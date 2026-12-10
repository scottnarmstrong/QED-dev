/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactP1Chunks

/-!
# Set (e), master I₄: weighted groups of endpoint 1
-/

@[expose] public section

namespace QED.ThreeLoopE
/-- Scalar finite terms of group 1 at endpoint 1. -/
def i4ExactP1Endpoint00Group00 : I4ExactFiniteValue :=
  i4ExactFiniteListSum [
  .mul (.rational ⟨[-1, -4, -4], [1, 1]⟩) (.piSquared),
  .mul (.rational ⟨[-6, -24, -24], [1, 1]⟩) (.dilogarithm ⟨[0, -1], [1, 1]⟩),
  .mul (.mul (.rational ⟨[2, 8, 8], [1, 1]⟩) (.dilogarithm ⟨[-1, -1], [0, 1]⟩)) (.logarithm ⟨[0,
      1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[2, 8, 8], [1, 1]⟩) (.dilogarithm ⟨[-1, -1], [0, 1]⟩)) (.logarithm ⟨[1,
      1], [1, 2]⟩),
  .mul (.rational ⟨[-4, -16, -16], [1, 1]⟩) (.pow (.logarithm ⟨[0, 1], [1, 2]⟩) 3),
  .mul (.mul (.rational ⟨[-5, -20, -20], [1, 1]⟩) (.pow (.logarithm ⟨[0, 1], [1, 2]⟩) 2))
      (.logarithm ⟨[1, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-3, -12, -12], [1, 1]⟩) (.logarithm ⟨[0, 1], [1, 2]⟩)) (.pow
      (.logarithm ⟨[1, 1], [1, 2]⟩) 2),
  .mul (.rational ⟨[-4, -16, -16], [1, 1]⟩) (.trilogarithm ⟨[0, 1], [1, 2]⟩),
  .mul (.rational ⟨[-1, -4, -4], [1, 1]⟩) (.trilogarithm ⟨[1, 1], [1, 2]⟩),
  ]

theorem i4_exact_p1_endpoint_00_group_00 :
    i4ExactP1CheckGroup (i4ExactOuterRoot .zero) (.constant 1)
      ((List.drop 0 (i4ExactP1Terms .low)).take 8)
      i4ExactP1Endpoint00Group00 = true := by
  decide +kernel

/-- Scalar finite terms of group 2 at endpoint 1. -/
def i4ExactP1Endpoint00Group01 : I4ExactFiniteValue :=
  i4ExactFiniteListSum [
  .mul (.mul (.rational ⟨[-2, -8, -8], [3, 3]⟩) (.piSquared)) (.logarithm ⟨[0, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-1, -4, -4], [3, 3]⟩) (.piSquared)) (.logarithm ⟨[1, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-2, -8, -8], [1, 1]⟩) (.dilogarithm ⟨[0, -1], [1, 1]⟩)) (.logarithm
      ⟨[0, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-2, -8, -8], [1, 1]⟩) (.dilogarithm ⟨[0, -1], [1, 1]⟩)) (.logarithm
      ⟨[1, 1], [1, 2]⟩),
  .mul (.rational ⟨[4, 16, 16], [1, 1]⟩) (.pow (.logarithm ⟨[0, 1], [1, 2]⟩) 3),
  ]

theorem i4_exact_p1_endpoint_00_group_01 :
    i4ExactP1CheckGroup (i4ExactOuterRoot .zero) (.constant 1)
      ((List.drop 8 (i4ExactP1Terms .low)).take 8)
      i4ExactP1Endpoint00Group01 = true := by
  decide +kernel

/-- Scalar finite terms of group 3 at endpoint 1. -/
def i4ExactP1Endpoint00Group02 : I4ExactFiniteValue :=
  i4ExactFiniteListSum [
  .mul (.rational ⟨[-3, -12, -12], [1, 1]⟩) (.zetaThree),
  .mul (.mul (.rational ⟨[-1, -4, -4], [1, 1]⟩) (.dilogarithm ⟨[0, 1], [1, 2]⟩)) (.logarithm ⟨[0,
      1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[1, 4, 4], [1, 1]⟩) (.dilogarithm ⟨[0, 1], [1, 1]⟩)) (.logarithm ⟨[0,
      1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-1, -4, -4], [1, 1]⟩) (.dilogarithm ⟨[0, 1], [1, 1]⟩)) (.logarithm ⟨[1,
      1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-1, -4, -4], [1, 1]⟩) (.dilogarithm ⟨[0, -1], [1]⟩)) (.logarithm ⟨[0,
      1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[1, 4, 4], [1, 1]⟩) (.dilogarithm ⟨[0, 0, -1], [1, 2]⟩)) (.logarithm
      ⟨[0, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-1, -4, -4], [1, 1]⟩) (.dilogarithm ⟨[1, 1], [1, 2]⟩)) (.logarithm ⟨[1,
      1], [1, 2]⟩),
  .mul (.rational ⟨[-1, -4, -4], [3, 3]⟩) (.pow (.logarithm ⟨[0, 1], [1, 2]⟩) 3),
  .mul (.mul (.rational ⟨[3, 12, 12], [2, 2]⟩) (.pow (.logarithm ⟨[0, 1], [1, 2]⟩) 2))
      (.logarithm ⟨[1, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[3, 12, 12], [2, 2]⟩) (.logarithm ⟨[0, 1], [1, 2]⟩)) (.pow (.logarithm
      ⟨[1, 1], [1, 2]⟩) 2),
  .mul (.rational ⟨[-1, -4, -4], [2, 2]⟩) (.pow (.logarithm ⟨[1, 1], [1, 2]⟩) 3),
  .mul (.rational ⟨[2, 8, 8], [1, 1]⟩) (.trilogarithm ⟨[0, 1], [1, 2]⟩),
  .mul (.rational ⟨[-1, -4, -4], [1, 1]⟩) (.trilogarithm ⟨[0, 1], [1, 1]⟩),
  .mul (.rational ⟨[1, 4, 4], [1, 1]⟩) (.trilogarithm ⟨[0, -1], [1]⟩),
  .mul (.rational ⟨[-1, -4, -4], [1, 1]⟩) (.trilogarithm ⟨[0, 0, -1], [1, 2]⟩),
  .mul (.rational ⟨[4, 16, 16], [1, 1]⟩) (.trilogarithm ⟨[1, 1], [1, 2]⟩),
  ]

theorem i4_exact_p1_endpoint_00_group_02 :
    i4ExactP1CheckGroup (i4ExactOuterRoot .zero) (.constant 1)
      ((List.drop 16 (i4ExactP1Terms .low)).take 8)
      i4ExactP1Endpoint00Group02 = true := by
  decide +kernel

/-- Scalar finite terms of group 4 at endpoint 1. -/
def i4ExactP1Endpoint00Group03 : I4ExactFiniteValue :=
  i4ExactFiniteListSum [
  .mul (.mul (.rational ⟨[-1, -4, -4], [6, 6]⟩) (.piSquared)) (.logarithm ⟨[0, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[1, 4, 4], [2, 2]⟩) (.piSquared)) (.logarithm ⟨[1, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-1, -4, -4], [1, 1]⟩) (.dilogarithm ⟨[1, 2], [0, 1]⟩)) (.logarithm ⟨[0,
      1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-1, -4, -4], [1, 1]⟩) (.dilogarithm ⟨[1, 2], [0, 1]⟩)) (.logarithm ⟨[1,
      1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-3, -12, -12], [1, 1]⟩) (.dilogarithm ⟨[0, -1], [1, 1]⟩)) (.logarithm
      ⟨[0, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[1, 4, 4], [1, 1]⟩) (.dilogarithm ⟨[0, -1], [1]⟩)) (.logarithm ⟨[0, 1],
      [1, 2]⟩),
  .mul (.mul (.rational ⟨[1, 4, 4], [1, 1]⟩) (.dilogarithm ⟨[0, -1], [1]⟩)) (.logarithm ⟨[1, 1],
      [1, 2]⟩),
  .mul (.mul (.rational ⟨[-1, -4, -4], [1, 1]⟩) (.dilogarithm ⟨[-1, -1], [0, 1]⟩)) (.logarithm
      ⟨[0, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-1, -4, -4], [1, 1]⟩) (.dilogarithm ⟨[-1, -1], [0, 1]⟩)) (.logarithm
      ⟨[1, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-3, -12, -12], [1, 1]⟩) (.dilogarithm ⟨[1, 2], [1, 1]⟩)) (.logarithm
      ⟨[1, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[-1, -4, -4], [1, 1]⟩) (.dilogarithm ⟨[1], [1, 1]⟩)) (.logarithm ⟨[1,
      1], [1, 2]⟩),
  .mul (.rational ⟨[7, 28, 28], [3, 3]⟩) (.pow (.logarithm ⟨[0, 1], [1, 2]⟩) 3),
  .mul (.mul (.rational ⟨[-1, -4, -4], [1, 1]⟩) (.pow (.logarithm ⟨[0, 1], [1, 2]⟩) 2))
      (.logarithm ⟨[1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[3, 12, 12], [1, 1]⟩) (.pow (.logarithm ⟨[0, 1], [1, 2]⟩) 2))
      (.logarithm ⟨[1, 1], [1, 2]⟩),
  .mul (.mul (.mul (.rational ⟨[-1, -4, -4], [1, 1]⟩) (.logarithm ⟨[0, 1], [1, 2]⟩)) (.logarithm
      ⟨[1], [1, 2]⟩)) (.logarithm ⟨[1, 1], [1, 2]⟩),
  .mul (.mul (.rational ⟨[1, 4, 4], [1, 1]⟩) (.logarithm ⟨[0, 1], [1, 2]⟩)) (.pow (.logarithm
      ⟨[1, 1], [1, 2]⟩) 2),
  .mul (.rational ⟨[1, 4, 4], [6, 6]⟩) (.pow (.logarithm ⟨[1, 1], [1, 2]⟩) 3),
  .mul (.rational ⟨[3, 12, 12], [1, 1]⟩) (.trilogarithm ⟨[0, -1], [1, 1]⟩),
  .mul (.rational ⟨[1, 4, 4], [1, 1]⟩) (.trilogarithm ⟨[-1, -1], [0, 1]⟩),
  .mul (.rational ⟨[-1, -4, -4], [1, 1]⟩) (.trilogarithm ⟨[1], [1, 1]⟩),
  ]

theorem i4_exact_p1_endpoint_00_group_03 :
    i4ExactP1CheckGroup (i4ExactOuterRoot .zero) (.constant 1)
      ((List.drop 24 (i4ExactP1Terms .low)).take 8)
      i4ExactP1Endpoint00Group03 = true := by
  decide +kernel

end QED.ThreeLoopE

end
