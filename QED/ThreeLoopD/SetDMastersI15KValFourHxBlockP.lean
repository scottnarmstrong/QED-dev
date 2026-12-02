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
# Weight-four rational blocks with first signed letter pos

The four blocks use the two-letter prefixes. The checker reduces each
deletion transport polynomial and verifies its sorted coefficient list.
-/

public section

namespace QED.ThreeLoopD

private def i15Hx4MomentDataMoving4PZ : I15Hx4Polynomial :=
  [(4, ⟨[], 0, []⟩),
   (-1/6, ⟨[.piSq], 0, []⟩),
   (-1/20, ⟨[.piSq, .piSq], 0, []⟩),
   (-6, ⟨[.zetaThree], 0, []⟩),
   (4, ⟨[], 0, [.zero]⟩),
   (2, ⟨[.zetaThree], 0, [.zero]⟩),
   (2, ⟨[.zetaThree], 0, [.one]⟩),
   (4, ⟨[], 0, [.zero, .zero]⟩),
   (1/2, ⟨[.piSq], 0, [.zero, .zero]⟩),
   (4, ⟨[], 0, [.one, .zero]⟩),
   (-1/6, ⟨[.piSq], 0, [.one, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .zero]⟩),
   (-2/3, ⟨[.piSq], 0, [.one, .one]⟩),
   (-2/3, ⟨[.piSq], 0, [.zero, .negOne]⟩),
   (6, ⟨[], 0, [.zero, .zero, .zero]⟩),
   (4, ⟨[], 0, [.zero, .one, .zero]⟩),
   (-8, ⟨[], 0, [.zero, .negOne, .zero]⟩),
   (7, ⟨[], 0, [.zero, .zero, .zero, .zero]⟩),
   (1, ⟨[], 0, [.one, .zero, .zero, .zero]⟩),
   (-2, ⟨[], 0, [.zero, .one, .zero, .zero]⟩),
   (-2, ⟨[], 0, [.one, .one, .zero, .zero]⟩),
   (8, ⟨[], 0, [.zero, .negOne, .zero, .zero]⟩),
   (-2, ⟨[], 0, [.one, .zero, .one, .zero]⟩),
   (-4, ⟨[], 0, [.zero, .one, .one, .zero]⟩),
   (-4, ⟨[], 0, [.one, .one, .one, .zero]⟩),
   (8, ⟨[], 0, [.zero, .negOne, .one, .zero]⟩),
   (4, ⟨[], 0, [.zero, .zero, .negOne, .zero]⟩),
   (8, ⟨[], 0, [.zero, .one, .negOne, .zero]⟩),
   (-24, ⟨[], 0, [.zero, .negOne, .negOne, .zero]⟩),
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

private theorem i15Hx4MomentDataMoving4PZ_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (-2) 2 [.pos, .zero]) = i15Hx4MomentDataMoving4PZ := by
  decide +kernel

private theorem i15Hx4MomentDataMoving4PZ_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 2 [.pos, .zero]) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving4PZ := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataMoving4PZ_cert

private def i15Hx4MomentDataMoving4PO : I15Hx4Polynomial :=
  [(4, ⟨[], 0, []⟩),
   (-1/6, ⟨[.piSq], 0, []⟩),
   (-1/20, ⟨[.piSq, .piSq], 0, []⟩),
   (4, ⟨[], 0, [.zero]⟩),
   (-6, ⟨[.zetaThree], 0, [.zero]⟩),
   (2, ⟨[.zetaThree], 0, [.one]⟩),
   (4, ⟨[], 0, [.zero, .zero]⟩),
   (-2/3, ⟨[.piSq], 0, [.zero, .zero]⟩),
   (4, ⟨[], 0, [.one, .zero]⟩),
   (-1/6, ⟨[.piSq], 0, [.one, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .zero]⟩),
   (-2/3, ⟨[.piSq], 0, [.zero, .one]⟩),
   (-2/3, ⟨[.piSq], 0, [.one, .one]⟩),
   (2/3, ⟨[.piSq], 0, [.zero, .negOne]⟩),
   (1, ⟨[], 0, [.one, .zero, .zero, .zero]⟩),
   (-2, ⟨[], 0, [.one, .one, .zero, .zero]⟩),
   (-8, ⟨[], 0, [.zero, .negOne, .zero, .zero]⟩),
   (2, ⟨[], 0, [.zero, .zero, .one, .zero]⟩),
   (-2, ⟨[], 0, [.one, .zero, .one, .zero]⟩),
   (-4, ⟨[], 0, [.one, .one, .one, .zero]⟩),
   (-8, ⟨[], 0, [.zero, .negOne, .one, .zero]⟩),
   (-12, ⟨[], 0, [.zero, .zero, .negOne, .zero]⟩),
   (-8, ⟨[], 0, [.zero, .one, .negOne, .zero]⟩),
   (24, ⟨[], 0, [.zero, .negOne, .negOne, .zero]⟩),
   (-4, ⟨[], 1, []⟩),
   (1/6, ⟨[.piSq], 1, []⟩),
   (4, ⟨[], 1, [.zero]⟩),
   (8, ⟨[], 1, [.zero, .zero]⟩),
   (4, ⟨[], 1, [.one, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .zero]⟩)]

private theorem i15Hx4MomentDataMoving4PO_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (-2) 2 [.pos, .one]) = i15Hx4MomentDataMoving4PO := by
  decide +kernel

private theorem i15Hx4MomentDataMoving4PO_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 2 [.pos, .one]) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving4PO := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataMoving4PO_cert

private def i15Hx4MomentDataMoving4PP : I15Hx4Polynomial :=
  [(4, ⟨[], 0, []⟩),
   (-1/6, ⟨[.piSq], 0, []⟩),
   (-4, ⟨[.zetaThree], 0, []⟩),
   (4, ⟨[], 0, [.zero]⟩),
   (-1/6, ⟨[.piSq], 0, [.zero]⟩),
   (1, ⟨[.zetaThree], 0, [.zero]⟩),
   (4, ⟨[.zetaThree], 0, [.one]⟩),
   (-10, ⟨[.zetaThree], 0, [.negOne]⟩),
   (4, ⟨[], 0, [.zero, .zero]⟩),
   (1/3, ⟨[.piSq], 0, [.zero, .zero]⟩),
   (4, ⟨[], 0, [.one, .zero]⟩),
   (1/3, ⟨[.piSq], 0, [.one, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .zero]⟩),
   (-1, ⟨[.piSq], 0, [.negOne, .zero]⟩),
   (1/3, ⟨[.piSq], 0, [.zero, .one]⟩),
   (-2/3, ⟨[.piSq], 0, [.negOne, .one]⟩),
   (-1, ⟨[.piSq], 0, [.zero, .negOne]⟩),
   (-2/3, ⟨[.piSq], 0, [.one, .negOne]⟩),
   (4/3, ⟨[.piSq], 0, [.negOne, .negOne]⟩),
   (7, ⟨[], 0, [.zero, .zero, .zero]⟩),
   (6, ⟨[], 0, [.one, .zero, .zero]⟩),
   (-12, ⟨[], 0, [.negOne, .zero, .zero]⟩),
   (6, ⟨[], 0, [.zero, .one, .zero]⟩),
   (4, ⟨[], 0, [.one, .one, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .one, .zero]⟩),
   (-12, ⟨[], 0, [.zero, .negOne, .zero]⟩),
   (-8, ⟨[], 0, [.one, .negOne, .zero]⟩),
   (16, ⟨[], 0, [.negOne, .negOne, .zero]⟩),
   (11, ⟨[], 0, [.zero, .zero, .zero, .zero]⟩),
   (8, ⟨[], 0, [.one, .zero, .zero, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .zero, .zero, .zero]⟩),
   (7, ⟨[], 0, [.zero, .one, .zero, .zero]⟩),
   (4, ⟨[], 0, [.one, .one, .zero, .zero]⟩),
   (-4, ⟨[], 0, [.negOne, .one, .zero, .zero]⟩),
   (-6, ⟨[], 0, [.zero, .negOne, .zero, .zero]⟩),
   (-4, ⟨[], 0, [.one, .negOne, .zero, .zero]⟩),
   (-4, ⟨[], 0, [.negOne, .negOne, .zero, .zero]⟩),
   (5, ⟨[], 0, [.zero, .zero, .one, .zero]⟩),
   (2, ⟨[], 0, [.one, .zero, .one, .zero]⟩),
   (2, ⟨[], 0, [.zero, .one, .one, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .negOne, .one, .zero]⟩),
   (-4, ⟨[], 0, [.zero, .zero, .negOne, .zero]⟩),
   (-12, ⟨[], 0, [.negOne, .zero, .negOne, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .one, .negOne, .zero]⟩),
   (-12, ⟨[], 0, [.zero, .negOne, .negOne, .zero]⟩),
   (-8, ⟨[], 0, [.one, .negOne, .negOne, .zero]⟩),
   (32, ⟨[], 0, [.negOne, .negOne, .negOne, .zero]⟩),
   (-4, ⟨[], 1, []⟩),
   (1/6, ⟨[.piSq], 1, []⟩),
   (4, ⟨[], 1, [.zero]⟩),
   (8, ⟨[], 1, [.zero, .zero]⟩),
   (4, ⟨[], 1, [.one, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .zero]⟩)]

private theorem i15Hx4MomentDataMoving4PP_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (-2) 2 [.pos, .pos]) = i15Hx4MomentDataMoving4PP := by
  decide +kernel

private theorem i15Hx4MomentDataMoving4PP_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 2 [.pos, .pos]) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving4PP := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataMoving4PP_cert

private def i15Hx4MomentDataMoving4PN : I15Hx4Polynomial :=
  [(4, ⟨[], 0, []⟩),
   (-1/6, ⟨[.piSq], 0, []⟩),
   (-1/20, ⟨[.piSq, .piSq], 0, []⟩),
   (4, ⟨[], 0, [.zero]⟩),
   (-6, ⟨[.zetaThree], 0, [.zero]⟩),
   (-6, ⟨[.zetaThree], 0, [.one]⟩),
   (18, ⟨[.zetaThree], 0, [.negOne]⟩),
   (4, ⟨[], 0, [.zero, .zero]⟩),
   (-2/3, ⟨[.piSq], 0, [.zero, .zero]⟩),
   (4, ⟨[], 0, [.one, .zero]⟩),
   (-2/3, ⟨[.piSq], 0, [.one, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .zero]⟩),
   (4/3, ⟨[.piSq], 0, [.negOne, .zero]⟩),
   (-2/3, ⟨[.piSq], 0, [.zero, .one]⟩),
   (-2/3, ⟨[.piSq], 0, [.one, .one]⟩),
   (2/3, ⟨[.piSq], 0, [.negOne, .one]⟩),
   (1, ⟨[.piSq], 0, [.zero, .negOne]⟩),
   (2/3, ⟨[.piSq], 0, [.one, .negOne]⟩),
   (-4/3, ⟨[.piSq], 0, [.negOne, .negOne]⟩),
   (-6, ⟨[], 0, [.negOne, .zero, .zero, .zero]⟩),
   (1, ⟨[], 0, [.zero, .one, .zero, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .one, .zero, .zero]⟩),
   (-12, ⟨[], 0, [.zero, .negOne, .zero, .zero]⟩),
   (-8, ⟨[], 0, [.one, .negOne, .zero, .zero]⟩),
   (28, ⟨[], 0, [.negOne, .negOne, .zero, .zero]⟩),
   (3, ⟨[], 0, [.zero, .zero, .one, .zero]⟩),
   (2, ⟨[], 0, [.one, .zero, .one, .zero]⟩),
   (-12, ⟨[], 0, [.negOne, .zero, .one, .zero]⟩),
   (2, ⟨[], 0, [.zero, .one, .one, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .one, .one, .zero]⟩),
   (-12, ⟨[], 0, [.zero, .negOne, .one, .zero]⟩),
   (-8, ⟨[], 0, [.one, .negOne, .one, .zero]⟩),
   (24, ⟨[], 0, [.negOne, .negOne, .one, .zero]⟩),
   (-14, ⟨[], 0, [.zero, .zero, .negOne, .zero]⟩),
   (-12, ⟨[], 0, [.one, .zero, .negOne, .zero]⟩),
   (36, ⟨[], 0, [.negOne, .zero, .negOne, .zero]⟩),
   (-12, ⟨[], 0, [.zero, .one, .negOne, .zero]⟩),
   (-8, ⟨[], 0, [.one, .one, .negOne, .zero]⟩),
   (24, ⟨[], 0, [.negOne, .one, .negOne, .zero]⟩),
   (36, ⟨[], 0, [.zero, .negOne, .negOne, .zero]⟩),
   (24, ⟨[], 0, [.one, .negOne, .negOne, .zero]⟩),
   (-64, ⟨[], 0, [.negOne, .negOne, .negOne, .zero]⟩),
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

private theorem i15Hx4MomentDataMoving4PN_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (-2) 2 [.pos, .neg]) = i15Hx4MomentDataMoving4PN := by
  decide +kernel

private theorem i15Hx4MomentDataMoving4PN_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 2 [.pos, .neg]) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving4PN := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataMoving4PN_cert

/-- The coefficient block for signed prefix p at total length 4. -/
def i15Hx4MomentDataMoving4P : I15Hx4Polynomial :=
  [(-8, ⟨[], 0, []⟩),
   (1/3, ⟨[.piSq], 0, []⟩),
   (2, ⟨[.zetaThree], 0, []⟩),
   (-8, ⟨[], 0, [.zero]⟩),
   (1/3, ⟨[.piSq], 0, [.zero]⟩),
   (6, ⟨[.zetaThree], 0, [.zero]⟩),
   (8, ⟨[.zetaThree], 0, [.one]⟩),
   (-16, ⟨[.zetaThree], 0, [.negOne]⟩),
   (-8, ⟨[], 0, [.zero, .zero]⟩),
   (1/2, ⟨[.piSq], 0, [.zero, .zero]⟩),
   (-8, ⟨[], 0, [.one, .zero]⟩),
   (1/3, ⟨[.piSq], 0, [.one, .zero]⟩),
   (16, ⟨[], 0, [.negOne, .zero]⟩),
   (-2/3, ⟨[.piSq], 0, [.negOne, .zero]⟩),
   (-8, ⟨[], 0, [.zero, .zero, .zero]⟩),
   (-12, ⟨[], 0, [.one, .zero, .zero]⟩),
   (24, ⟨[], 0, [.negOne, .zero, .zero]⟩),
   (-8, ⟨[], 0, [.zero, .one, .zero]⟩),
   (-8, ⟨[], 0, [.one, .one, .zero]⟩),
   (16, ⟨[], 0, [.negOne, .one, .zero]⟩),
   (16, ⟨[], 0, [.zero, .negOne, .zero]⟩),
   (16, ⟨[], 0, [.one, .negOne, .zero]⟩),
   (-32, ⟨[], 0, [.negOne, .negOne, .zero]⟩),
   (-15, ⟨[], 0, [.zero, .zero, .zero, .zero]⟩),
   (-14, ⟨[], 0, [.one, .zero, .zero, .zero]⟩),
   (28, ⟨[], 0, [.negOne, .zero, .zero, .zero]⟩),
   (-18, ⟨[], 0, [.zero, .one, .zero, .zero]⟩),
   (-12, ⟨[], 0, [.one, .one, .zero, .zero]⟩),
   (24, ⟨[], 0, [.negOne, .one, .zero, .zero]⟩),
   (36, ⟨[], 0, [.zero, .negOne, .zero, .zero]⟩),
   (24, ⟨[], 0, [.one, .negOne, .zero, .zero]⟩),
   (-48, ⟨[], 0, [.negOne, .negOne, .zero, .zero]⟩),
   (-14, ⟨[], 0, [.zero, .zero, .one, .zero]⟩),
   (-12, ⟨[], 0, [.one, .zero, .one, .zero]⟩),
   (24, ⟨[], 0, [.negOne, .zero, .one, .zero]⟩),
   (-12, ⟨[], 0, [.zero, .one, .one, .zero]⟩),
   (-8, ⟨[], 0, [.one, .one, .one, .zero]⟩),
   (16, ⟨[], 0, [.negOne, .one, .one, .zero]⟩),
   (24, ⟨[], 0, [.zero, .negOne, .one, .zero]⟩),
   (16, ⟨[], 0, [.one, .negOne, .one, .zero]⟩),
   (-32, ⟨[], 0, [.negOne, .negOne, .one, .zero]⟩),
   (28, ⟨[], 0, [.zero, .zero, .negOne, .zero]⟩),
   (24, ⟨[], 0, [.one, .zero, .negOne, .zero]⟩),
   (-48, ⟨[], 0, [.negOne, .zero, .negOne, .zero]⟩),
   (24, ⟨[], 0, [.zero, .one, .negOne, .zero]⟩),
   (16, ⟨[], 0, [.one, .one, .negOne, .zero]⟩),
   (-32, ⟨[], 0, [.negOne, .one, .negOne, .zero]⟩),
   (-48, ⟨[], 0, [.zero, .negOne, .negOne, .zero]⟩),
   (-32, ⟨[], 0, [.one, .negOne, .negOne, .zero]⟩),
   (64, ⟨[], 0, [.negOne, .negOne, .negOne, .zero]⟩),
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

private theorem i15Hx4MomentDataMoving4P_cert :
    i15Hx4PolySort (i15Hx4JoinBlocks (-2)
    i15Hx4MomentDataMoving4PZ
    i15Hx4MomentDataMoving4PO
    i15Hx4MomentDataMoving4PP
    i15Hx4MomentDataMoving4PN) = i15Hx4MomentDataMoving4P := by
  decide +kernel

/-- The checked block has the evaluation of its signed moment. -/
theorem i15Hx4MomentDataMoving4P_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 3 [.pos]) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving4P := by
  exact i15Hx4MomentPoly_blocks u (-2) 2 [.pos]
    (i15Hx4MomentDataMoving4PZ_value u)
    (i15Hx4MomentDataMoving4PO_value u)
    (i15Hx4MomentDataMoving4PP_value u)
    (i15Hx4MomentDataMoving4PN_value u)
    i15Hx4MomentDataMoving4P_cert


end QED.ThreeLoopD
