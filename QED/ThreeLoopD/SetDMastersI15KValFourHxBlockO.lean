/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI15KValFourHxBlocks
import all QED.ThreeLoopD.SetDMastersI15KValFourHxReplay
import all QED.ThreeLoopD.SetDMastersI15KValFourHxAlgebra
import all QED.ThreeLoopD.SetDMastersI15KValFourHxCoefficients
import all QED.ThreeLoopD.SetDMastersI15KValFourHxHarmonic
import all QED.ThreeLoopD.SetDMastersI15KValFourHxValues

/-!
# Weight-four rational blocks with first signed letter one

The four blocks use the two-letter prefixes. The checker reduces each
deletion transport polynomial and verifies its sorted coefficient list.
-/

public section

namespace QED.ThreeLoopD

private def i15Hx4MomentDataMoving4OZ : I15Hx4Polynomial :=
  [(4, ⟨[], 0, []⟩),
   (-1/6, ⟨[.piSq], 0, []⟩),
   (-6, ⟨[.zetaThree], 0, []⟩),
   (4, ⟨[], 0, [.zero]⟩),
   (4, ⟨[], 0, [.zero, .zero]⟩),
   (4, ⟨[], 0, [.one, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .zero]⟩),
   (6, ⟨[], 0, [.zero, .zero, .zero]⟩),
   (4, ⟨[], 0, [.zero, .one, .zero]⟩),
   (-8, ⟨[], 0, [.zero, .negOne, .zero]⟩),
   (-4, ⟨[], 1, []⟩),
   (1/6, ⟨[.piSq], 1, []⟩),
   (6, ⟨[.zetaThree], 1, []⟩),
   (4, ⟨[], 1, [.zero]⟩),
   (8, ⟨[], 1, [.zero, .zero]⟩),
   (4, ⟨[], 1, [.one, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .zero]⟩),
   (-6, ⟨[], 1, [.zero, .zero, .zero]⟩),
   (-4, ⟨[], 1, [.zero, .one, .zero]⟩),
   (8, ⟨[], 1, [.zero, .negOne, .zero]⟩)]

private theorem i15Hx4MomentDataMoving4OZ_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (-2) 2 [.one, .zero]) = i15Hx4MomentDataMoving4OZ := by
  decide +kernel

private theorem i15Hx4MomentDataMoving4OZ_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 2 [.one, .zero]) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving4OZ := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataMoving4OZ_cert

private def i15Hx4MomentDataMoving4OO : I15Hx4Polynomial :=
  [(4, ⟨[], 0, []⟩),
   (-1/6, ⟨[.piSq], 0, []⟩),
   (4, ⟨[], 0, [.zero]⟩),
   (4, ⟨[], 0, [.zero, .zero]⟩),
   (4, ⟨[], 0, [.one, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .zero]⟩),
   (-4, ⟨[], 1, []⟩),
   (1/6, ⟨[.piSq], 1, []⟩),
   (4, ⟨[], 1, [.zero]⟩),
   (8, ⟨[], 1, [.zero, .zero]⟩),
   (4, ⟨[], 1, [.one, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .zero]⟩)]

private theorem i15Hx4MomentDataMoving4OO_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (-2) 2 [.one, .one]) = i15Hx4MomentDataMoving4OO := by
  decide +kernel

private theorem i15Hx4MomentDataMoving4OO_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 2 [.one, .one]) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving4OO := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataMoving4OO_cert

private def i15Hx4MomentDataMoving4OP : I15Hx4Polynomial :=
  [(4, ⟨[], 0, []⟩),
   (-1/6, ⟨[.piSq], 0, []⟩),
   (-4, ⟨[.zetaThree], 0, []⟩),
   (4, ⟨[], 0, [.zero]⟩),
   (-1/6, ⟨[.piSq], 0, [.zero]⟩),
   (4, ⟨[], 0, [.zero, .zero]⟩),
   (4, ⟨[], 0, [.one, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .zero]⟩),
   (7, ⟨[], 0, [.zero, .zero, .zero]⟩),
   (6, ⟨[], 0, [.one, .zero, .zero]⟩),
   (-12, ⟨[], 0, [.negOne, .zero, .zero]⟩),
   (6, ⟨[], 0, [.zero, .one, .zero]⟩),
   (4, ⟨[], 0, [.one, .one, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .one, .zero]⟩),
   (-12, ⟨[], 0, [.zero, .negOne, .zero]⟩),
   (-8, ⟨[], 0, [.one, .negOne, .zero]⟩),
   (16, ⟨[], 0, [.negOne, .negOne, .zero]⟩),
   (-4, ⟨[], 1, []⟩),
   (1/6, ⟨[.piSq], 1, []⟩),
   (4, ⟨[], 1, [.zero]⟩),
   (8, ⟨[], 1, [.zero, .zero]⟩),
   (4, ⟨[], 1, [.one, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .zero]⟩)]

private theorem i15Hx4MomentDataMoving4OP_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (-2) 2 [.one, .pos]) = i15Hx4MomentDataMoving4OP := by
  decide +kernel

private theorem i15Hx4MomentDataMoving4OP_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 2 [.one, .pos]) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving4OP := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataMoving4OP_cert

private def i15Hx4MomentDataMoving4ON : I15Hx4Polynomial :=
  [(4, ⟨[], 0, []⟩),
   (-1/6, ⟨[.piSq], 0, []⟩),
   (4, ⟨[], 0, [.zero]⟩),
   (4, ⟨[], 0, [.zero, .zero]⟩),
   (4, ⟨[], 0, [.one, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .zero]⟩),
   (-4, ⟨[], 1, []⟩),
   (1/6, ⟨[.piSq], 1, []⟩),
   (-4, ⟨[.zetaThree], 1, []⟩),
   (4, ⟨[], 1, [.zero]⟩),
   (-1/6, ⟨[.piSq], 1, [.zero]⟩),
   (8, ⟨[], 1, [.zero, .zero]⟩),
   (4, ⟨[], 1, [.one, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .zero]⟩),
   (7, ⟨[], 1, [.zero, .zero, .zero]⟩),
   (6, ⟨[], 1, [.one, .zero, .zero]⟩),
   (-12, ⟨[], 1, [.negOne, .zero, .zero]⟩),
   (6, ⟨[], 1, [.zero, .one, .zero]⟩),
   (4, ⟨[], 1, [.one, .one, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .one, .zero]⟩),
   (-12, ⟨[], 1, [.zero, .negOne, .zero]⟩),
   (-8, ⟨[], 1, [.one, .negOne, .zero]⟩),
   (16, ⟨[], 1, [.negOne, .negOne, .zero]⟩)]

private theorem i15Hx4MomentDataMoving4ON_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (-2) 2 [.one, .neg]) = i15Hx4MomentDataMoving4ON := by
  decide +kernel

private theorem i15Hx4MomentDataMoving4ON_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 2 [.one, .neg]) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving4ON := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataMoving4ON_cert

/-- The coefficient block for signed prefix o at total length 4. -/
def i15Hx4MomentDataMoving4O : I15Hx4Polynomial :=
  [(-8, ⟨[], 0, []⟩),
   (1/3, ⟨[.piSq], 0, []⟩),
   (2, ⟨[.zetaThree], 0, []⟩),
   (-8, ⟨[], 0, [.zero]⟩),
   (1/3, ⟨[.piSq], 0, [.zero]⟩),
   (-8, ⟨[], 0, [.zero, .zero]⟩),
   (-8, ⟨[], 0, [.one, .zero]⟩),
   (16, ⟨[], 0, [.negOne, .zero]⟩),
   (-8, ⟨[], 0, [.zero, .zero, .zero]⟩),
   (-12, ⟨[], 0, [.one, .zero, .zero]⟩),
   (24, ⟨[], 0, [.negOne, .zero, .zero]⟩),
   (-8, ⟨[], 0, [.zero, .one, .zero]⟩),
   (-8, ⟨[], 0, [.one, .one, .zero]⟩),
   (16, ⟨[], 0, [.negOne, .one, .zero]⟩),
   (16, ⟨[], 0, [.zero, .negOne, .zero]⟩),
   (16, ⟨[], 0, [.one, .negOne, .zero]⟩),
   (-32, ⟨[], 0, [.negOne, .negOne, .zero]⟩),
   (8, ⟨[], 1, []⟩),
   (-1/3, ⟨[.piSq], 1, []⟩),
   (14, ⟨[.zetaThree], 1, []⟩),
   (-8, ⟨[], 1, [.zero]⟩),
   (1/3, ⟨[.piSq], 1, [.zero]⟩),
   (-16, ⟨[], 1, [.zero, .zero]⟩),
   (-8, ⟨[], 1, [.one, .zero]⟩),
   (16, ⟨[], 1, [.negOne, .zero]⟩),
   (-20, ⟨[], 1, [.zero, .zero, .zero]⟩),
   (-12, ⟨[], 1, [.one, .zero, .zero]⟩),
   (24, ⟨[], 1, [.negOne, .zero, .zero]⟩),
   (-16, ⟨[], 1, [.zero, .one, .zero]⟩),
   (-8, ⟨[], 1, [.one, .one, .zero]⟩),
   (16, ⟨[], 1, [.negOne, .one, .zero]⟩),
   (32, ⟨[], 1, [.zero, .negOne, .zero]⟩),
   (16, ⟨[], 1, [.one, .negOne, .zero]⟩),
   (-32, ⟨[], 1, [.negOne, .negOne, .zero]⟩)]

private theorem i15Hx4MomentDataMoving4O_cert :
    i15Hx4PolySort (i15Hx4JoinBlocks (-2)
    i15Hx4MomentDataMoving4OZ
    i15Hx4MomentDataMoving4OO
    i15Hx4MomentDataMoving4OP
    i15Hx4MomentDataMoving4ON) = i15Hx4MomentDataMoving4O := by
  decide +kernel

/-- The checked block has the evaluation of its signed moment. -/
theorem i15Hx4MomentDataMoving4O_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 3 [.one]) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving4O := by
  exact i15Hx4MomentPoly_blocks u (-2) 2 [.one]
    (i15Hx4MomentDataMoving4OZ_value u)
    (i15Hx4MomentDataMoving4OO_value u)
    (i15Hx4MomentDataMoving4OP_value u)
    (i15Hx4MomentDataMoving4ON_value u)
    i15Hx4MomentDataMoving4O_cert


end QED.ThreeLoopD
