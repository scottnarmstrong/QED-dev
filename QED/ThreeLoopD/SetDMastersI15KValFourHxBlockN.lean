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
# Weight-four rational blocks with first signed letter neg

The four blocks use the two-letter prefixes. The checker reduces each
deletion transport polynomial and verifies its sorted coefficient list.
-/

public section

namespace QED.ThreeLoopD

private def i15Hx4MomentDataMoving4NZ : I15Hx4Polynomial :=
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
   (-1/20, ⟨[.piSq, .piSq], 1, []⟩),
   (6, ⟨[.zetaThree], 1, []⟩),
   (4, ⟨[], 1, [.zero]⟩),
   (-12, ⟨[.zetaThree], 1, [.zero]⟩),
   (2, ⟨[.zetaThree], 1, [.one]⟩),
   (8, ⟨[], 1, [.zero, .zero]⟩),
   (-2/3, ⟨[.piSq], 1, [.zero, .zero]⟩),
   (4, ⟨[], 1, [.one, .zero]⟩),
   (-1/6, ⟨[.piSq], 1, [.one, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .zero]⟩),
   (-2/3, ⟨[.piSq], 1, [.zero, .one]⟩),
   (-2/3, ⟨[.piSq], 1, [.one, .one]⟩),
   (2/3, ⟨[.piSq], 1, [.zero, .negOne]⟩),
   (-6, ⟨[], 1, [.zero, .zero, .zero]⟩),
   (-4, ⟨[], 1, [.zero, .one, .zero]⟩),
   (8, ⟨[], 1, [.zero, .negOne, .zero]⟩),
   (24, ⟨[], 1, [.zero, .zero, .zero, .zero]⟩),
   (1, ⟨[], 1, [.one, .zero, .zero, .zero]⟩),
   (8, ⟨[], 1, [.zero, .one, .zero, .zero]⟩),
   (-2, ⟨[], 1, [.one, .one, .zero, .zero]⟩),
   (-24, ⟨[], 1, [.zero, .negOne, .zero, .zero]⟩),
   (10, ⟨[], 1, [.zero, .zero, .one, .zero]⟩),
   (-2, ⟨[], 1, [.one, .zero, .one, .zero]⟩),
   (-4, ⟨[], 1, [.one, .one, .one, .zero]⟩),
   (-8, ⟨[], 1, [.zero, .negOne, .one, .zero]⟩),
   (-28, ⟨[], 1, [.zero, .zero, .negOne, .zero]⟩),
   (-8, ⟨[], 1, [.zero, .one, .negOne, .zero]⟩),
   (24, ⟨[], 1, [.zero, .negOne, .negOne, .zero]⟩)]

private theorem i15Hx4MomentDataMoving4NZ_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (-2) 2 [.neg, .zero]) = i15Hx4MomentDataMoving4NZ := by
  decide +kernel

private theorem i15Hx4MomentDataMoving4NZ_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 2 [.neg, .zero]) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving4NZ := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataMoving4NZ_cert

private def i15Hx4MomentDataMoving4NO : I15Hx4Polynomial :=
  [(4, ⟨[], 0, []⟩),
   (-1/6, ⟨[.piSq], 0, []⟩),
   (4, ⟨[], 0, [.zero]⟩),
   (4, ⟨[], 0, [.zero, .zero]⟩),
   (4, ⟨[], 0, [.one, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .zero]⟩),
   (-4, ⟨[], 1, []⟩),
   (1/6, ⟨[.piSq], 1, []⟩),
   (-1/20, ⟨[.piSq, .piSq], 1, []⟩),
   (4, ⟨[], 1, [.zero]⟩),
   (8, ⟨[.zetaThree], 1, [.zero]⟩),
   (2, ⟨[.zetaThree], 1, [.one]⟩),
   (8, ⟨[], 1, [.zero, .zero]⟩),
   (1/2, ⟨[.piSq], 1, [.zero, .zero]⟩),
   (4, ⟨[], 1, [.one, .zero]⟩),
   (-1/6, ⟨[.piSq], 1, [.one, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .zero]⟩),
   (-2/3, ⟨[.piSq], 1, [.one, .one]⟩),
   (-2/3, ⟨[.piSq], 1, [.zero, .negOne]⟩),
   (-17, ⟨[], 1, [.zero, .zero, .zero, .zero]⟩),
   (1, ⟨[], 1, [.one, .zero, .zero, .zero]⟩),
   (-10, ⟨[], 1, [.zero, .one, .zero, .zero]⟩),
   (-2, ⟨[], 1, [.one, .one, .zero, .zero]⟩),
   (24, ⟨[], 1, [.zero, .negOne, .zero, .zero]⟩),
   (-8, ⟨[], 1, [.zero, .zero, .one, .zero]⟩),
   (-2, ⟨[], 1, [.one, .zero, .one, .zero]⟩),
   (-4, ⟨[], 1, [.zero, .one, .one, .zero]⟩),
   (-4, ⟨[], 1, [.one, .one, .one, .zero]⟩),
   (8, ⟨[], 1, [.zero, .negOne, .one, .zero]⟩),
   (20, ⟨[], 1, [.zero, .zero, .negOne, .zero]⟩),
   (8, ⟨[], 1, [.zero, .one, .negOne, .zero]⟩),
   (-24, ⟨[], 1, [.zero, .negOne, .negOne, .zero]⟩)]

private theorem i15Hx4MomentDataMoving4NO_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (-2) 2 [.neg, .one]) = i15Hx4MomentDataMoving4NO := by
  decide +kernel

private theorem i15Hx4MomentDataMoving4NO_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 2 [.neg, .one]) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving4NO := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataMoving4NO_cert

private def i15Hx4MomentDataMoving4NP : I15Hx4Polynomial :=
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
   (-1/20, ⟨[.piSq, .piSq], 1, []⟩),
   (4, ⟨[], 1, [.zero]⟩),
   (-10, ⟨[.zetaThree], 1, [.zero]⟩),
   (-6, ⟨[.zetaThree], 1, [.one]⟩),
   (18, ⟨[.zetaThree], 1, [.negOne]⟩),
   (8, ⟨[], 1, [.zero, .zero]⟩),
   (-1, ⟨[.piSq], 1, [.zero, .zero]⟩),
   (4, ⟨[], 1, [.one, .zero]⟩),
   (-2/3, ⟨[.piSq], 1, [.one, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .zero]⟩),
   (4/3, ⟨[.piSq], 1, [.negOne, .zero]⟩),
   (-2/3, ⟨[.piSq], 1, [.zero, .one]⟩),
   (-2/3, ⟨[.piSq], 1, [.one, .one]⟩),
   (2/3, ⟨[.piSq], 1, [.negOne, .one]⟩),
   (1, ⟨[.piSq], 1, [.zero, .negOne]⟩),
   (2/3, ⟨[.piSq], 1, [.one, .negOne]⟩),
   (-4/3, ⟨[.piSq], 1, [.negOne, .negOne]⟩),
   (28, ⟨[], 1, [.zero, .zero, .zero, .zero]⟩),
   (18, ⟨[], 1, [.one, .zero, .zero, .zero]⟩),
   (-42, ⟨[], 1, [.negOne, .zero, .zero, .zero]⟩),
   (19, ⟨[], 1, [.zero, .one, .zero, .zero]⟩),
   (8, ⟨[], 1, [.one, .one, .zero, .zero]⟩),
   (-24, ⟨[], 1, [.negOne, .one, .zero, .zero]⟩),
   (-48, ⟨[], 1, [.zero, .negOne, .zero, .zero]⟩),
   (-24, ⟨[], 1, [.one, .negOne, .zero, .zero]⟩),
   (60, ⟨[], 1, [.negOne, .negOne, .zero, .zero]⟩),
   (15, ⟨[], 1, [.zero, .zero, .one, .zero]⟩),
   (6, ⟨[], 1, [.one, .zero, .one, .zero]⟩),
   (-20, ⟨[], 1, [.negOne, .zero, .one, .zero]⟩),
   (6, ⟨[], 1, [.zero, .one, .one, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .one, .one, .zero]⟩),
   (-20, ⟨[], 1, [.zero, .negOne, .one, .zero]⟩),
   (-8, ⟨[], 1, [.one, .negOne, .one, .zero]⟩),
   (24, ⟨[], 1, [.negOne, .negOne, .one, .zero]⟩),
   (-38, ⟨[], 1, [.zero, .zero, .negOne, .zero]⟩),
   (-20, ⟨[], 1, [.one, .zero, .negOne, .zero]⟩),
   (52, ⟨[], 1, [.negOne, .zero, .negOne, .zero]⟩),
   (-20, ⟨[], 1, [.zero, .one, .negOne, .zero]⟩),
   (-8, ⟨[], 1, [.one, .one, .negOne, .zero]⟩),
   (24, ⟨[], 1, [.negOne, .one, .negOne, .zero]⟩),
   (52, ⟨[], 1, [.zero, .negOne, .negOne, .zero]⟩),
   (24, ⟨[], 1, [.one, .negOne, .negOne, .zero]⟩),
   (-64, ⟨[], 1, [.negOne, .negOne, .negOne, .zero]⟩)]

private theorem i15Hx4MomentDataMoving4NP_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (-2) 2 [.neg, .pos]) = i15Hx4MomentDataMoving4NP := by
  decide +kernel

private theorem i15Hx4MomentDataMoving4NP_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 2 [.neg, .pos]) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving4NP := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataMoving4NP_cert

private def i15Hx4MomentDataMoving4NN : I15Hx4Polynomial :=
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
   (5, ⟨[.zetaThree], 1, [.zero]⟩),
   (4, ⟨[.zetaThree], 1, [.one]⟩),
   (-10, ⟨[.zetaThree], 1, [.negOne]⟩),
   (8, ⟨[], 1, [.zero, .zero]⟩),
   (2/3, ⟨[.piSq], 1, [.zero, .zero]⟩),
   (4, ⟨[], 1, [.one, .zero]⟩),
   (1/3, ⟨[.piSq], 1, [.one, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .zero]⟩),
   (-1, ⟨[.piSq], 1, [.negOne, .zero]⟩),
   (1/3, ⟨[.piSq], 1, [.zero, .one]⟩),
   (-2/3, ⟨[.piSq], 1, [.negOne, .one]⟩),
   (-1, ⟨[.piSq], 1, [.zero, .negOne]⟩),
   (-2/3, ⟨[.piSq], 1, [.one, .negOne]⟩),
   (4/3, ⟨[.piSq], 1, [.negOne, .negOne]⟩),
   (7, ⟨[], 1, [.zero, .zero, .zero]⟩),
   (6, ⟨[], 1, [.one, .zero, .zero]⟩),
   (-12, ⟨[], 1, [.negOne, .zero, .zero]⟩),
   (6, ⟨[], 1, [.zero, .one, .zero]⟩),
   (4, ⟨[], 1, [.one, .one, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .one, .zero]⟩),
   (-12, ⟨[], 1, [.zero, .negOne, .zero]⟩),
   (-8, ⟨[], 1, [.one, .negOne, .zero]⟩),
   (16, ⟨[], 1, [.negOne, .negOne, .zero]⟩),
   (-17, ⟨[], 1, [.zero, .zero, .zero, .zero]⟩),
   (-10, ⟨[], 1, [.one, .zero, .zero, .zero]⟩),
   (28, ⟨[], 1, [.negOne, .zero, .zero, .zero]⟩),
   (-11, ⟨[], 1, [.zero, .one, .zero, .zero]⟩),
   (-4, ⟨[], 1, [.one, .one, .zero, .zero]⟩),
   (12, ⟨[], 1, [.negOne, .one, .zero, .zero]⟩),
   (30, ⟨[], 1, [.zero, .negOne, .zero, .zero]⟩),
   (12, ⟨[], 1, [.one, .negOne, .zero, .zero]⟩),
   (-36, ⟨[], 1, [.negOne, .negOne, .zero, .zero]⟩),
   (-7, ⟨[], 1, [.zero, .zero, .one, .zero]⟩),
   (-2, ⟨[], 1, [.one, .zero, .one, .zero]⟩),
   (8, ⟨[], 1, [.negOne, .zero, .one, .zero]⟩),
   (-2, ⟨[], 1, [.zero, .one, .one, .zero]⟩),
   (8, ⟨[], 1, [.zero, .negOne, .one, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .negOne, .one, .zero]⟩),
   (20, ⟨[], 1, [.zero, .zero, .negOne, .zero]⟩),
   (8, ⟨[], 1, [.one, .zero, .negOne, .zero]⟩),
   (-28, ⟨[], 1, [.negOne, .zero, .negOne, .zero]⟩),
   (8, ⟨[], 1, [.zero, .one, .negOne, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .one, .negOne, .zero]⟩),
   (-28, ⟨[], 1, [.zero, .negOne, .negOne, .zero]⟩),
   (-8, ⟨[], 1, [.one, .negOne, .negOne, .zero]⟩),
   (32, ⟨[], 1, [.negOne, .negOne, .negOne, .zero]⟩)]

private theorem i15Hx4MomentDataMoving4NN_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (-2) 2 [.neg, .neg]) = i15Hx4MomentDataMoving4NN := by
  decide +kernel

private theorem i15Hx4MomentDataMoving4NN_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 2 [.neg, .neg]) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving4NN := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataMoving4NN_cert

/-- The coefficient block for signed prefix n at total length 4. -/
def i15Hx4MomentDataMoving4N : I15Hx4Polynomial :=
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
   (6, ⟨[.zetaThree], 1, [.zero]⟩),
   (8, ⟨[.zetaThree], 1, [.one]⟩),
   (-16, ⟨[.zetaThree], 1, [.negOne]⟩),
   (-16, ⟨[], 1, [.zero, .zero]⟩),
   (1/2, ⟨[.piSq], 1, [.zero, .zero]⟩),
   (-8, ⟨[], 1, [.one, .zero]⟩),
   (1/3, ⟨[.piSq], 1, [.one, .zero]⟩),
   (16, ⟨[], 1, [.negOne, .zero]⟩),
   (-2/3, ⟨[.piSq], 1, [.negOne, .zero]⟩),
   (-20, ⟨[], 1, [.zero, .zero, .zero]⟩),
   (-12, ⟨[], 1, [.one, .zero, .zero]⟩),
   (24, ⟨[], 1, [.negOne, .zero, .zero]⟩),
   (-16, ⟨[], 1, [.zero, .one, .zero]⟩),
   (-8, ⟨[], 1, [.one, .one, .zero]⟩),
   (16, ⟨[], 1, [.negOne, .one, .zero]⟩),
   (32, ⟨[], 1, [.zero, .negOne, .zero]⟩),
   (16, ⟨[], 1, [.one, .negOne, .zero]⟩),
   (-32, ⟨[], 1, [.negOne, .negOne, .zero]⟩),
   (-15, ⟨[], 1, [.zero, .zero, .zero, .zero]⟩),
   (-14, ⟨[], 1, [.one, .zero, .zero, .zero]⟩),
   (28, ⟨[], 1, [.negOne, .zero, .zero, .zero]⟩),
   (-18, ⟨[], 1, [.zero, .one, .zero, .zero]⟩),
   (-12, ⟨[], 1, [.one, .one, .zero, .zero]⟩),
   (24, ⟨[], 1, [.negOne, .one, .zero, .zero]⟩),
   (36, ⟨[], 1, [.zero, .negOne, .zero, .zero]⟩),
   (24, ⟨[], 1, [.one, .negOne, .zero, .zero]⟩),
   (-48, ⟨[], 1, [.negOne, .negOne, .zero, .zero]⟩),
   (-14, ⟨[], 1, [.zero, .zero, .one, .zero]⟩),
   (-12, ⟨[], 1, [.one, .zero, .one, .zero]⟩),
   (24, ⟨[], 1, [.negOne, .zero, .one, .zero]⟩),
   (-12, ⟨[], 1, [.zero, .one, .one, .zero]⟩),
   (-8, ⟨[], 1, [.one, .one, .one, .zero]⟩),
   (16, ⟨[], 1, [.negOne, .one, .one, .zero]⟩),
   (24, ⟨[], 1, [.zero, .negOne, .one, .zero]⟩),
   (16, ⟨[], 1, [.one, .negOne, .one, .zero]⟩),
   (-32, ⟨[], 1, [.negOne, .negOne, .one, .zero]⟩),
   (28, ⟨[], 1, [.zero, .zero, .negOne, .zero]⟩),
   (24, ⟨[], 1, [.one, .zero, .negOne, .zero]⟩),
   (-48, ⟨[], 1, [.negOne, .zero, .negOne, .zero]⟩),
   (24, ⟨[], 1, [.zero, .one, .negOne, .zero]⟩),
   (16, ⟨[], 1, [.one, .one, .negOne, .zero]⟩),
   (-32, ⟨[], 1, [.negOne, .one, .negOne, .zero]⟩),
   (-48, ⟨[], 1, [.zero, .negOne, .negOne, .zero]⟩),
   (-32, ⟨[], 1, [.one, .negOne, .negOne, .zero]⟩),
   (64, ⟨[], 1, [.negOne, .negOne, .negOne, .zero]⟩)]

private theorem i15Hx4MomentDataMoving4N_cert :
    i15Hx4PolySort (i15Hx4JoinBlocks (-2)
    i15Hx4MomentDataMoving4NZ
    i15Hx4MomentDataMoving4NO
    i15Hx4MomentDataMoving4NP
    i15Hx4MomentDataMoving4NN) = i15Hx4MomentDataMoving4N := by
  decide +kernel

/-- The checked block has the evaluation of its signed moment. -/
theorem i15Hx4MomentDataMoving4N_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 3 [.neg]) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving4N := by
  exact i15Hx4MomentPoly_blocks u (-2) 2 [.neg]
    (i15Hx4MomentDataMoving4NZ_value u)
    (i15Hx4MomentDataMoving4NO_value u)
    (i15Hx4MomentDataMoving4NP_value u)
    (i15Hx4MomentDataMoving4NN_value u)
    i15Hx4MomentDataMoving4N_cert


end QED.ThreeLoopD
