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
# Weight-four rational blocks with first signed letter zero

The four blocks use the two-letter prefixes. The checker reduces each
deletion transport polynomial and verifies its sorted coefficient list.
-/

public section

namespace QED.ThreeLoopD

private def i15Hx4MomentDataMoving4ZZ : I15Hx4Polynomial :=
  [(4, ⟨[], 0, []⟩),
   (-1/6, ⟨[.piSq], 0, []⟩),
   (1/40, ⟨[.piSq, .piSq], 0, []⟩),
   (-6, ⟨[.zetaThree], 0, []⟩),
   (4, ⟨[], 0, [.zero]⟩),
   (-2, ⟨[.zetaThree], 0, [.zero]⟩),
   (-8, ⟨[.zetaThree], 0, [.one]⟩),
   (4, ⟨[], 0, [.zero, .zero]⟩),
   (2/3, ⟨[.piSq], 0, [.zero, .zero]⟩),
   (4, ⟨[], 0, [.one, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .zero]⟩),
   (2/3, ⟨[.piSq], 0, [.zero, .one]⟩),
   (-4/3, ⟨[.piSq], 0, [.zero, .negOne]⟩),
   (6, ⟨[], 0, [.zero, .zero, .zero]⟩),
   (4, ⟨[], 0, [.zero, .one, .zero]⟩),
   (-8, ⟨[], 0, [.zero, .negOne, .zero]⟩),
   (8, ⟨[], 0, [.zero, .zero, .zero, .zero]⟩),
   (8, ⟨[], 0, [.one, .zero, .zero, .zero]⟩),
   (10, ⟨[], 0, [.zero, .one, .zero, .zero]⟩),
   (4, ⟨[], 0, [.one, .one, .zero, .zero]⟩),
   (-4, ⟨[], 0, [.zero, .negOne, .zero, .zero]⟩),
   (10, ⟨[], 0, [.zero, .zero, .one, .zero]⟩),
   (4, ⟨[], 0, [.one, .zero, .one, .zero]⟩),
   (8, ⟨[], 0, [.zero, .one, .one, .zero]⟩),
   (-8, ⟨[], 0, [.zero, .negOne, .one, .zero]⟩),
   (-8, ⟨[], 0, [.zero, .zero, .negOne, .zero]⟩),
   (-8, ⟨[], 0, [.one, .zero, .negOne, .zero]⟩),
   (-8, ⟨[], 0, [.zero, .one, .negOne, .zero]⟩),
   (-4, ⟨[], 1, []⟩),
   (1/6, ⟨[.piSq], 1, []⟩),
   (-1/40, ⟨[.piSq, .piSq], 1, []⟩),
   (6, ⟨[.zetaThree], 1, []⟩),
   (4, ⟨[], 1, [.zero]⟩),
   (2, ⟨[.zetaThree], 1, [.zero]⟩),
   (8, ⟨[.zetaThree], 1, [.one]⟩),
   (8, ⟨[], 1, [.zero, .zero]⟩),
   (-2/3, ⟨[.piSq], 1, [.zero, .zero]⟩),
   (4, ⟨[], 1, [.one, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .zero]⟩),
   (-2/3, ⟨[.piSq], 1, [.zero, .one]⟩),
   (4/3, ⟨[.piSq], 1, [.zero, .negOne]⟩),
   (-6, ⟨[], 1, [.zero, .zero, .zero]⟩),
   (-4, ⟨[], 1, [.zero, .one, .zero]⟩),
   (8, ⟨[], 1, [.zero, .negOne, .zero]⟩),
   (-8, ⟨[], 1, [.zero, .zero, .zero, .zero]⟩),
   (-8, ⟨[], 1, [.one, .zero, .zero, .zero]⟩),
   (-10, ⟨[], 1, [.zero, .one, .zero, .zero]⟩),
   (-4, ⟨[], 1, [.one, .one, .zero, .zero]⟩),
   (4, ⟨[], 1, [.zero, .negOne, .zero, .zero]⟩),
   (-10, ⟨[], 1, [.zero, .zero, .one, .zero]⟩),
   (-4, ⟨[], 1, [.one, .zero, .one, .zero]⟩),
   (-8, ⟨[], 1, [.zero, .one, .one, .zero]⟩),
   (8, ⟨[], 1, [.zero, .negOne, .one, .zero]⟩),
   (8, ⟨[], 1, [.zero, .zero, .negOne, .zero]⟩),
   (8, ⟨[], 1, [.one, .zero, .negOne, .zero]⟩),
   (8, ⟨[], 1, [.zero, .one, .negOne, .zero]⟩)]

private theorem i15Hx4MomentDataMoving4ZZ_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (-2) 2 [.zero, .zero]) = i15Hx4MomentDataMoving4ZZ := by
  decide +kernel

private theorem i15Hx4MomentDataMoving4ZZ_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 2 [.zero, .zero]) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving4ZZ := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataMoving4ZZ_cert

private def i15Hx4MomentDataMoving4ZO : I15Hx4Polynomial :=
  [(4, ⟨[], 0, []⟩),
   (-1/6, ⟨[.piSq], 0, []⟩),
   (-1/20, ⟨[.piSq, .piSq], 0, []⟩),
   (4, ⟨[], 0, [.zero]⟩),
   (-6, ⟨[.zetaThree], 0, [.zero]⟩),
   (-8, ⟨[.zetaThree], 0, [.one]⟩),
   (4, ⟨[], 0, [.zero, .zero]⟩),
   (-2/3, ⟨[.piSq], 0, [.zero, .zero]⟩),
   (4, ⟨[], 0, [.one, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .zero]⟩),
   (-2/3, ⟨[.piSq], 0, [.zero, .one]⟩),
   (4/3, ⟨[.piSq], 0, [.zero, .negOne]⟩),
   (8, ⟨[], 0, [.one, .zero, .zero, .zero]⟩),
   (-6, ⟨[], 0, [.zero, .one, .zero, .zero]⟩),
   (4, ⟨[], 0, [.one, .one, .zero, .zero]⟩),
   (4, ⟨[], 0, [.zero, .negOne, .zero, .zero]⟩),
   (-6, ⟨[], 0, [.zero, .zero, .one, .zero]⟩),
   (4, ⟨[], 0, [.one, .zero, .one, .zero]⟩),
   (-8, ⟨[], 0, [.zero, .one, .one, .zero]⟩),
   (8, ⟨[], 0, [.zero, .negOne, .one, .zero]⟩),
   (-8, ⟨[], 0, [.one, .zero, .negOne, .zero]⟩),
   (8, ⟨[], 0, [.zero, .one, .negOne, .zero]⟩),
   (-4, ⟨[], 1, []⟩),
   (1/6, ⟨[.piSq], 1, []⟩),
   (1/20, ⟨[.piSq, .piSq], 1, []⟩),
   (4, ⟨[], 1, [.zero]⟩),
   (6, ⟨[.zetaThree], 1, [.zero]⟩),
   (8, ⟨[.zetaThree], 1, [.one]⟩),
   (8, ⟨[], 1, [.zero, .zero]⟩),
   (2/3, ⟨[.piSq], 1, [.zero, .zero]⟩),
   (4, ⟨[], 1, [.one, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .zero]⟩),
   (2/3, ⟨[.piSq], 1, [.zero, .one]⟩),
   (-4/3, ⟨[.piSq], 1, [.zero, .negOne]⟩),
   (-8, ⟨[], 1, [.one, .zero, .zero, .zero]⟩),
   (6, ⟨[], 1, [.zero, .one, .zero, .zero]⟩),
   (-4, ⟨[], 1, [.one, .one, .zero, .zero]⟩),
   (-4, ⟨[], 1, [.zero, .negOne, .zero, .zero]⟩),
   (6, ⟨[], 1, [.zero, .zero, .one, .zero]⟩),
   (-4, ⟨[], 1, [.one, .zero, .one, .zero]⟩),
   (8, ⟨[], 1, [.zero, .one, .one, .zero]⟩),
   (-8, ⟨[], 1, [.zero, .negOne, .one, .zero]⟩),
   (8, ⟨[], 1, [.one, .zero, .negOne, .zero]⟩),
   (-8, ⟨[], 1, [.zero, .one, .negOne, .zero]⟩)]

private theorem i15Hx4MomentDataMoving4ZO_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (-2) 2 [.zero, .one]) = i15Hx4MomentDataMoving4ZO := by
  decide +kernel

private theorem i15Hx4MomentDataMoving4ZO_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 2 [.zero, .one]) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving4ZO := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataMoving4ZO_cert

private def i15Hx4MomentDataMoving4ZP : I15Hx4Polynomial :=
  [(4, ⟨[], 0, []⟩),
   (-1/6, ⟨[.piSq], 0, []⟩),
   (1/20, ⟨[.piSq, .piSq], 0, []⟩),
   (-4, ⟨[.zetaThree], 0, []⟩),
   (4, ⟨[], 0, [.zero]⟩),
   (-1/6, ⟨[.piSq], 0, [.zero]⟩),
   (-2, ⟨[.zetaThree], 0, [.zero]⟩),
   (-6, ⟨[.zetaThree], 0, [.one]⟩),
   (-4, ⟨[.zetaThree], 0, [.negOne]⟩),
   (4, ⟨[], 0, [.zero, .zero]⟩),
   (1/2, ⟨[.piSq], 0, [.zero, .zero]⟩),
   (4, ⟨[], 0, [.one, .zero]⟩),
   (1/2, ⟨[.piSq], 0, [.one, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .zero]⟩),
   (-4/3, ⟨[.piSq], 0, [.negOne, .zero]⟩),
   (1, ⟨[.piSq], 0, [.zero, .one]⟩),
   (2/3, ⟨[.piSq], 0, [.one, .one]⟩),
   (-4/3, ⟨[.piSq], 0, [.negOne, .one]⟩),
   (-2, ⟨[.piSq], 0, [.zero, .negOne]⟩),
   (-4/3, ⟨[.piSq], 0, [.one, .negOne]⟩),
   (8/3, ⟨[.piSq], 0, [.negOne, .negOne]⟩),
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
   (15, ⟨[], 0, [.one, .zero, .zero, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .zero, .zero, .zero]⟩),
   (19, ⟨[], 0, [.zero, .one, .zero, .zero]⟩),
   (16, ⟨[], 0, [.one, .one, .zero, .zero]⟩),
   (-16, ⟨[], 0, [.negOne, .one, .zero, .zero]⟩),
   (-18, ⟨[], 0, [.zero, .negOne, .zero, .zero]⟩),
   (-16, ⟨[], 0, [.one, .negOne, .zero, .zero]⟩),
   (8, ⟨[], 0, [.negOne, .negOne, .zero, .zero]⟩),
   (15, ⟨[], 0, [.zero, .zero, .one, .zero]⟩),
   (16, ⟨[], 0, [.one, .zero, .one, .zero]⟩),
   (-16, ⟨[], 0, [.negOne, .zero, .one, .zero]⟩),
   (16, ⟨[], 0, [.zero, .one, .one, .zero]⟩),
   (12, ⟨[], 0, [.one, .one, .one, .zero]⟩),
   (-16, ⟨[], 0, [.negOne, .one, .one, .zero]⟩),
   (-20, ⟨[], 0, [.zero, .negOne, .one, .zero]⟩),
   (-16, ⟨[], 0, [.one, .negOne, .one, .zero]⟩),
   (16, ⟨[], 0, [.negOne, .negOne, .one, .zero]⟩),
   (-16, ⟨[], 0, [.zero, .zero, .negOne, .zero]⟩),
   (-20, ⟨[], 0, [.one, .zero, .negOne, .zero]⟩),
   (8, ⟨[], 0, [.negOne, .zero, .negOne, .zero]⟩),
   (-20, ⟨[], 0, [.zero, .one, .negOne, .zero]⟩),
   (-16, ⟨[], 0, [.one, .one, .negOne, .zero]⟩),
   (16, ⟨[], 0, [.negOne, .one, .negOne, .zero]⟩),
   (16, ⟨[], 0, [.zero, .negOne, .negOne, .zero]⟩),
   (16, ⟨[], 0, [.one, .negOne, .negOne, .zero]⟩),
   (-4, ⟨[], 1, []⟩),
   (1/6, ⟨[.piSq], 1, []⟩),
   (-1/20, ⟨[.piSq, .piSq], 1, []⟩),
   (4, ⟨[], 1, [.zero]⟩),
   (2, ⟨[.zetaThree], 1, [.zero]⟩),
   (6, ⟨[.zetaThree], 1, [.one]⟩),
   (4, ⟨[.zetaThree], 1, [.negOne]⟩),
   (8, ⟨[], 1, [.zero, .zero]⟩),
   (-1/2, ⟨[.piSq], 1, [.zero, .zero]⟩),
   (4, ⟨[], 1, [.one, .zero]⟩),
   (-1/2, ⟨[.piSq], 1, [.one, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .zero]⟩),
   (4/3, ⟨[.piSq], 1, [.negOne, .zero]⟩),
   (-1, ⟨[.piSq], 1, [.zero, .one]⟩),
   (-2/3, ⟨[.piSq], 1, [.one, .one]⟩),
   (4/3, ⟨[.piSq], 1, [.negOne, .one]⟩),
   (2, ⟨[.piSq], 1, [.zero, .negOne]⟩),
   (4/3, ⟨[.piSq], 1, [.one, .negOne]⟩),
   (-8/3, ⟨[.piSq], 1, [.negOne, .negOne]⟩),
   (-11, ⟨[], 1, [.zero, .zero, .zero, .zero]⟩),
   (-15, ⟨[], 1, [.one, .zero, .zero, .zero]⟩),
   (8, ⟨[], 1, [.negOne, .zero, .zero, .zero]⟩),
   (-19, ⟨[], 1, [.zero, .one, .zero, .zero]⟩),
   (-16, ⟨[], 1, [.one, .one, .zero, .zero]⟩),
   (16, ⟨[], 1, [.negOne, .one, .zero, .zero]⟩),
   (18, ⟨[], 1, [.zero, .negOne, .zero, .zero]⟩),
   (16, ⟨[], 1, [.one, .negOne, .zero, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .negOne, .zero, .zero]⟩),
   (-15, ⟨[], 1, [.zero, .zero, .one, .zero]⟩),
   (-16, ⟨[], 1, [.one, .zero, .one, .zero]⟩),
   (16, ⟨[], 1, [.negOne, .zero, .one, .zero]⟩),
   (-16, ⟨[], 1, [.zero, .one, .one, .zero]⟩),
   (-12, ⟨[], 1, [.one, .one, .one, .zero]⟩),
   (16, ⟨[], 1, [.negOne, .one, .one, .zero]⟩),
   (20, ⟨[], 1, [.zero, .negOne, .one, .zero]⟩),
   (16, ⟨[], 1, [.one, .negOne, .one, .zero]⟩),
   (-16, ⟨[], 1, [.negOne, .negOne, .one, .zero]⟩),
   (16, ⟨[], 1, [.zero, .zero, .negOne, .zero]⟩),
   (20, ⟨[], 1, [.one, .zero, .negOne, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .zero, .negOne, .zero]⟩),
   (20, ⟨[], 1, [.zero, .one, .negOne, .zero]⟩),
   (16, ⟨[], 1, [.one, .one, .negOne, .zero]⟩),
   (-16, ⟨[], 1, [.negOne, .one, .negOne, .zero]⟩),
   (-16, ⟨[], 1, [.zero, .negOne, .negOne, .zero]⟩),
   (-16, ⟨[], 1, [.one, .negOne, .negOne, .zero]⟩)]

private theorem i15Hx4MomentDataMoving4ZP_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (-2) 2 [.zero, .pos]) = i15Hx4MomentDataMoving4ZP := by
  decide +kernel

private theorem i15Hx4MomentDataMoving4ZP_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 2 [.zero, .pos]) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving4ZP := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataMoving4ZP_cert

private def i15Hx4MomentDataMoving4ZN : I15Hx4Polynomial :=
  [(4, ⟨[], 0, []⟩),
   (-1/6, ⟨[.piSq], 0, []⟩),
   (-1/20, ⟨[.piSq, .piSq], 0, []⟩),
   (4, ⟨[], 0, [.zero]⟩),
   (-6, ⟨[.zetaThree], 0, [.zero]⟩),
   (-2, ⟨[.zetaThree], 0, [.one]⟩),
   (4, ⟨[.zetaThree], 0, [.negOne]⟩),
   (4, ⟨[], 0, [.zero, .zero]⟩),
   (-2/3, ⟨[.piSq], 0, [.zero, .zero]⟩),
   (4, ⟨[], 0, [.one, .zero]⟩),
   (-1/2, ⟨[.piSq], 0, [.one, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .zero]⟩),
   (4/3, ⟨[.piSq], 0, [.negOne, .zero]⟩),
   (-1, ⟨[.piSq], 0, [.zero, .one]⟩),
   (-2/3, ⟨[.piSq], 0, [.one, .one]⟩),
   (4/3, ⟨[.piSq], 0, [.negOne, .one]⟩),
   (2, ⟨[.piSq], 0, [.zero, .negOne]⟩),
   (4/3, ⟨[.piSq], 0, [.one, .negOne]⟩),
   (-8/3, ⟨[.piSq], 0, [.negOne, .negOne]⟩),
   (-7, ⟨[], 0, [.one, .zero, .zero, .zero]⟩),
   (8, ⟨[], 0, [.negOne, .zero, .zero, .zero]⟩),
   (-11, ⟨[], 0, [.zero, .one, .zero, .zero]⟩),
   (-12, ⟨[], 0, [.one, .one, .zero, .zero]⟩),
   (16, ⟨[], 0, [.negOne, .one, .zero, .zero]⟩),
   (6, ⟨[], 0, [.zero, .negOne, .zero, .zero]⟩),
   (16, ⟨[], 0, [.one, .negOne, .zero, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .negOne, .zero, .zero]⟩),
   (-7, ⟨[], 0, [.zero, .zero, .one, .zero]⟩),
   (-12, ⟨[], 0, [.one, .zero, .one, .zero]⟩),
   (16, ⟨[], 0, [.negOne, .zero, .one, .zero]⟩),
   (-12, ⟨[], 0, [.zero, .one, .one, .zero]⟩),
   (-12, ⟨[], 0, [.one, .one, .one, .zero]⟩),
   (16, ⟨[], 0, [.negOne, .one, .one, .zero]⟩),
   (12, ⟨[], 0, [.zero, .negOne, .one, .zero]⟩),
   (16, ⟨[], 0, [.one, .negOne, .one, .zero]⟩),
   (-16, ⟨[], 0, [.negOne, .negOne, .one, .zero]⟩),
   (12, ⟨[], 0, [.one, .zero, .negOne, .zero]⟩),
   (-8, ⟨[], 0, [.negOne, .zero, .negOne, .zero]⟩),
   (12, ⟨[], 0, [.zero, .one, .negOne, .zero]⟩),
   (16, ⟨[], 0, [.one, .one, .negOne, .zero]⟩),
   (-16, ⟨[], 0, [.negOne, .one, .negOne, .zero]⟩),
   (-16, ⟨[], 0, [.one, .negOne, .negOne, .zero]⟩),
   (-4, ⟨[], 1, []⟩),
   (1/6, ⟨[.piSq], 1, []⟩),
   (1/20, ⟨[.piSq, .piSq], 1, []⟩),
   (-4, ⟨[.zetaThree], 1, []⟩),
   (4, ⟨[], 1, [.zero]⟩),
   (-1/6, ⟨[.piSq], 1, [.zero]⟩),
   (6, ⟨[.zetaThree], 1, [.zero]⟩),
   (2, ⟨[.zetaThree], 1, [.one]⟩),
   (-4, ⟨[.zetaThree], 1, [.negOne]⟩),
   (8, ⟨[], 1, [.zero, .zero]⟩),
   (2/3, ⟨[.piSq], 1, [.zero, .zero]⟩),
   (4, ⟨[], 1, [.one, .zero]⟩),
   (1/2, ⟨[.piSq], 1, [.one, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .zero]⟩),
   (-4/3, ⟨[.piSq], 1, [.negOne, .zero]⟩),
   (1, ⟨[.piSq], 1, [.zero, .one]⟩),
   (2/3, ⟨[.piSq], 1, [.one, .one]⟩),
   (-4/3, ⟨[.piSq], 1, [.negOne, .one]⟩),
   (-2, ⟨[.piSq], 1, [.zero, .negOne]⟩),
   (-4/3, ⟨[.piSq], 1, [.one, .negOne]⟩),
   (8/3, ⟨[.piSq], 1, [.negOne, .negOne]⟩),
   (7, ⟨[], 1, [.zero, .zero, .zero]⟩),
   (6, ⟨[], 1, [.one, .zero, .zero]⟩),
   (-12, ⟨[], 1, [.negOne, .zero, .zero]⟩),
   (6, ⟨[], 1, [.zero, .one, .zero]⟩),
   (4, ⟨[], 1, [.one, .one, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .one, .zero]⟩),
   (-12, ⟨[], 1, [.zero, .negOne, .zero]⟩),
   (-8, ⟨[], 1, [.one, .negOne, .zero]⟩),
   (16, ⟨[], 1, [.negOne, .negOne, .zero]⟩),
   (7, ⟨[], 1, [.one, .zero, .zero, .zero]⟩),
   (-8, ⟨[], 1, [.negOne, .zero, .zero, .zero]⟩),
   (11, ⟨[], 1, [.zero, .one, .zero, .zero]⟩),
   (12, ⟨[], 1, [.one, .one, .zero, .zero]⟩),
   (-16, ⟨[], 1, [.negOne, .one, .zero, .zero]⟩),
   (-6, ⟨[], 1, [.zero, .negOne, .zero, .zero]⟩),
   (-16, ⟨[], 1, [.one, .negOne, .zero, .zero]⟩),
   (8, ⟨[], 1, [.negOne, .negOne, .zero, .zero]⟩),
   (7, ⟨[], 1, [.zero, .zero, .one, .zero]⟩),
   (12, ⟨[], 1, [.one, .zero, .one, .zero]⟩),
   (-16, ⟨[], 1, [.negOne, .zero, .one, .zero]⟩),
   (12, ⟨[], 1, [.zero, .one, .one, .zero]⟩),
   (12, ⟨[], 1, [.one, .one, .one, .zero]⟩),
   (-16, ⟨[], 1, [.negOne, .one, .one, .zero]⟩),
   (-12, ⟨[], 1, [.zero, .negOne, .one, .zero]⟩),
   (-16, ⟨[], 1, [.one, .negOne, .one, .zero]⟩),
   (16, ⟨[], 1, [.negOne, .negOne, .one, .zero]⟩),
   (-12, ⟨[], 1, [.one, .zero, .negOne, .zero]⟩),
   (8, ⟨[], 1, [.negOne, .zero, .negOne, .zero]⟩),
   (-12, ⟨[], 1, [.zero, .one, .negOne, .zero]⟩),
   (-16, ⟨[], 1, [.one, .one, .negOne, .zero]⟩),
   (16, ⟨[], 1, [.negOne, .one, .negOne, .zero]⟩),
   (16, ⟨[], 1, [.one, .negOne, .negOne, .zero]⟩)]

private theorem i15Hx4MomentDataMoving4ZN_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (-2) 2 [.zero, .neg]) = i15Hx4MomentDataMoving4ZN := by
  decide +kernel

private theorem i15Hx4MomentDataMoving4ZN_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 2 [.zero, .neg]) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving4ZN := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataMoving4ZN_cert

/-- The coefficient block for signed prefix z at total length 4. -/
def i15Hx4MomentDataMoving4Z : I15Hx4Polynomial :=
  [(-8, ⟨[], 0, []⟩),
   (1/3, ⟨[.piSq], 0, []⟩),
   (-1/40, ⟨[.piSq, .piSq], 0, []⟩),
   (2, ⟨[.zetaThree], 0, []⟩),
   (-8, ⟨[], 0, [.zero]⟩),
   (1/3, ⟨[.piSq], 0, [.zero]⟩),
   (8, ⟨[.zetaThree], 0, [.zero]⟩),
   (-8, ⟨[], 0, [.zero, .zero]⟩),
   (1/3, ⟨[.piSq], 0, [.zero, .zero]⟩),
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
   (-14, ⟨[], 0, [.zero, .zero, .zero, .zero]⟩),
   (-12, ⟨[], 0, [.zero, .one, .zero, .zero]⟩),
   (24, ⟨[], 0, [.zero, .negOne, .zero, .zero]⟩),
   (-12, ⟨[], 0, [.zero, .zero, .one, .zero]⟩),
   (-8, ⟨[], 0, [.zero, .one, .one, .zero]⟩),
   (16, ⟨[], 0, [.zero, .negOne, .one, .zero]⟩),
   (24, ⟨[], 0, [.zero, .zero, .negOne, .zero]⟩),
   (16, ⟨[], 0, [.zero, .one, .negOne, .zero]⟩),
   (-32, ⟨[], 0, [.zero, .negOne, .negOne, .zero]⟩),
   (8, ⟨[], 1, []⟩),
   (-1/3, ⟨[.piSq], 1, []⟩),
   (1/40, ⟨[.piSq, .piSq], 1, []⟩),
   (14, ⟨[.zetaThree], 1, []⟩),
   (-8, ⟨[], 1, [.zero]⟩),
   (1/3, ⟨[.piSq], 1, [.zero]⟩),
   (-8, ⟨[.zetaThree], 1, [.zero]⟩),
   (-16, ⟨[], 1, [.zero, .zero]⟩),
   (-1/3, ⟨[.piSq], 1, [.zero, .zero]⟩),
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
   (-32, ⟨[], 1, [.negOne, .negOne, .zero]⟩),
   (14, ⟨[], 1, [.zero, .zero, .zero, .zero]⟩),
   (12, ⟨[], 1, [.zero, .one, .zero, .zero]⟩),
   (-24, ⟨[], 1, [.zero, .negOne, .zero, .zero]⟩),
   (12, ⟨[], 1, [.zero, .zero, .one, .zero]⟩),
   (8, ⟨[], 1, [.zero, .one, .one, .zero]⟩),
   (-16, ⟨[], 1, [.zero, .negOne, .one, .zero]⟩),
   (-24, ⟨[], 1, [.zero, .zero, .negOne, .zero]⟩),
   (-16, ⟨[], 1, [.zero, .one, .negOne, .zero]⟩),
   (32, ⟨[], 1, [.zero, .negOne, .negOne, .zero]⟩)]

private theorem i15Hx4MomentDataMoving4Z_cert :
    i15Hx4PolySort (i15Hx4JoinBlocks (-2)
    i15Hx4MomentDataMoving4ZZ
    i15Hx4MomentDataMoving4ZO
    i15Hx4MomentDataMoving4ZP
    i15Hx4MomentDataMoving4ZN) = i15Hx4MomentDataMoving4Z := by
  decide +kernel

/-- The checked block has the evaluation of its signed moment. -/
theorem i15Hx4MomentDataMoving4Z_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 3 [.zero]) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving4Z := by
  exact i15Hx4MomentPoly_blocks u (-2) 2 [.zero]
    (i15Hx4MomentDataMoving4ZZ_value u)
    (i15Hx4MomentDataMoving4ZO_value u)
    (i15Hx4MomentDataMoving4ZP_value u)
    (i15Hx4MomentDataMoving4ZN_value u)
    i15Hx4MomentDataMoving4Z_cert


end QED.ThreeLoopD
