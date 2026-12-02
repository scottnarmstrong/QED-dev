/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI15KValFourHxTarget
import all QED.ThreeLoopD.SetDMastersI15KValFourHxBlockZ
import all QED.ThreeLoopD.SetDMastersI15KValFourHxBlockO
import all QED.ThreeLoopD.SetDMastersI15KValFourHxBlockP
import all QED.ThreeLoopD.SetDMastersI15KValFourHxBlockN
import all QED.ThreeLoopD.SetDMastersI15KValFourHxReplay
import all QED.ThreeLoopD.SetDMastersI15KValFourHxAlgebra
import all QED.ThreeLoopD.SetDMastersI15KValFourHxCoefficients
import all QED.ThreeLoopD.SetDMastersI15KValFourHxHarmonic
import all QED.ThreeLoopD.SetDMastersI15KValFourHxValues
import all QED.ThreeLoopD.SetDMastersI15KValFourHxTarget

/-!
# Final comparison of the signed slice coefficient polynomials

The verified prefix blocks give the moment of length four. The shorter
moments fit in single kernel reductions. The two fourth powers and the HPL
target are then compared as rational coefficient lists.
-/

public section

namespace QED.ThreeLoopD

open Set

private def i15Hx4MomentDataMoving0 : I15Hx4Polynomial :=
  [(1, ⟨[], 0, []⟩),
   (-1, ⟨[], 1, []⟩)]

private theorem i15Hx4MomentDataMoving0_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (-2) 0 []) = i15Hx4MomentDataMoving0 := by
  decide +kernel

private theorem i15Hx4MomentDataMoving0_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 0 []) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving0 := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataMoving0_cert

private def i15Hx4MomentDataMoving1 : I15Hx4Polynomial :=
  [(2, ⟨[], 0, []⟩),
   (2, ⟨[], 0, [.zero]⟩),
   (-2, ⟨[], 1, []⟩),
   (2, ⟨[], 1, [.zero]⟩)]

private theorem i15Hx4MomentDataMoving1_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (-2) 1 []) = i15Hx4MomentDataMoving1 := by
  decide +kernel

private theorem i15Hx4MomentDataMoving1_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 1 []) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving1 := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataMoving1_cert

private def i15Hx4MomentDataMoving2 : I15Hx4Polynomial :=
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

private theorem i15Hx4MomentDataMoving2_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (-2) 2 []) = i15Hx4MomentDataMoving2 := by
  decide +kernel

private theorem i15Hx4MomentDataMoving2_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 2 []) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving2 := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataMoving2_cert

private def i15Hx4MomentDataMoving3 : I15Hx4Polynomial :=
  [(8, ⟨[], 0, []⟩),
   (-1/3, ⟨[.piSq], 0, []⟩),
   (-2, ⟨[.zetaThree], 0, []⟩),
   (8, ⟨[], 0, [.zero]⟩),
   (-1/3, ⟨[.piSq], 0, [.zero]⟩),
   (8, ⟨[], 0, [.zero, .zero]⟩),
   (8, ⟨[], 0, [.one, .zero]⟩),
   (-16, ⟨[], 0, [.negOne, .zero]⟩),
   (8, ⟨[], 0, [.zero, .zero, .zero]⟩),
   (12, ⟨[], 0, [.one, .zero, .zero]⟩),
   (-24, ⟨[], 0, [.negOne, .zero, .zero]⟩),
   (8, ⟨[], 0, [.zero, .one, .zero]⟩),
   (8, ⟨[], 0, [.one, .one, .zero]⟩),
   (-16, ⟨[], 0, [.negOne, .one, .zero]⟩),
   (-16, ⟨[], 0, [.zero, .negOne, .zero]⟩),
   (-16, ⟨[], 0, [.one, .negOne, .zero]⟩),
   (32, ⟨[], 0, [.negOne, .negOne, .zero]⟩),
   (-8, ⟨[], 1, []⟩),
   (1/3, ⟨[.piSq], 1, []⟩),
   (-14, ⟨[.zetaThree], 1, []⟩),
   (8, ⟨[], 1, [.zero]⟩),
   (-1/3, ⟨[.piSq], 1, [.zero]⟩),
   (16, ⟨[], 1, [.zero, .zero]⟩),
   (8, ⟨[], 1, [.one, .zero]⟩),
   (-16, ⟨[], 1, [.negOne, .zero]⟩),
   (20, ⟨[], 1, [.zero, .zero, .zero]⟩),
   (12, ⟨[], 1, [.one, .zero, .zero]⟩),
   (-24, ⟨[], 1, [.negOne, .zero, .zero]⟩),
   (16, ⟨[], 1, [.zero, .one, .zero]⟩),
   (8, ⟨[], 1, [.one, .one, .zero]⟩),
   (-16, ⟨[], 1, [.negOne, .one, .zero]⟩),
   (-32, ⟨[], 1, [.zero, .negOne, .zero]⟩),
   (-16, ⟨[], 1, [.one, .negOne, .zero]⟩),
   (32, ⟨[], 1, [.negOne, .negOne, .zero]⟩)]

private theorem i15Hx4MomentDataMoving3_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (-2) 3 []) = i15Hx4MomentDataMoving3 := by
  decide +kernel

private theorem i15Hx4MomentDataMoving3_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 3 []) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving3 := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataMoving3_cert

private def i15Hx4MomentDataMoving4 : I15Hx4Polynomial :=
  [(16, ⟨[], 0, []⟩),
   (-2/3, ⟨[.piSq], 0, []⟩),
   (-1/40, ⟨[.piSq, .piSq], 0, []⟩),
   (-4, ⟨[.zetaThree], 0, []⟩),
   (16, ⟨[], 0, [.zero]⟩),
   (-2/3, ⟨[.piSq], 0, [.zero]⟩),
   (-4, ⟨[.zetaThree], 0, [.zero]⟩),
   (-16, ⟨[.zetaThree], 0, [.one]⟩),
   (32, ⟨[.zetaThree], 0, [.negOne]⟩),
   (16, ⟨[], 0, [.zero, .zero]⟩),
   (-2/3, ⟨[.piSq], 0, [.zero, .zero]⟩),
   (16, ⟨[], 0, [.one, .zero]⟩),
   (-2/3, ⟨[.piSq], 0, [.one, .zero]⟩),
   (-32, ⟨[], 0, [.negOne, .zero]⟩),
   (4/3, ⟨[.piSq], 0, [.negOne, .zero]⟩),
   (16, ⟨[], 0, [.zero, .zero, .zero]⟩),
   (24, ⟨[], 0, [.one, .zero, .zero]⟩),
   (-48, ⟨[], 0, [.negOne, .zero, .zero]⟩),
   (16, ⟨[], 0, [.zero, .one, .zero]⟩),
   (16, ⟨[], 0, [.one, .one, .zero]⟩),
   (-32, ⟨[], 0, [.negOne, .one, .zero]⟩),
   (-32, ⟨[], 0, [.zero, .negOne, .zero]⟩),
   (-32, ⟨[], 0, [.one, .negOne, .zero]⟩),
   (64, ⟨[], 0, [.negOne, .negOne, .zero]⟩),
   (16, ⟨[], 0, [.zero, .zero, .zero, .zero]⟩),
   (28, ⟨[], 0, [.one, .zero, .zero, .zero]⟩),
   (-56, ⟨[], 0, [.negOne, .zero, .zero, .zero]⟩),
   (24, ⟨[], 0, [.zero, .one, .zero, .zero]⟩),
   (24, ⟨[], 0, [.one, .one, .zero, .zero]⟩),
   (-48, ⟨[], 0, [.negOne, .one, .zero, .zero]⟩),
   (-48, ⟨[], 0, [.zero, .negOne, .zero, .zero]⟩),
   (-48, ⟨[], 0, [.one, .negOne, .zero, .zero]⟩),
   (96, ⟨[], 0, [.negOne, .negOne, .zero, .zero]⟩),
   (16, ⟨[], 0, [.zero, .zero, .one, .zero]⟩),
   (24, ⟨[], 0, [.one, .zero, .one, .zero]⟩),
   (-48, ⟨[], 0, [.negOne, .zero, .one, .zero]⟩),
   (16, ⟨[], 0, [.zero, .one, .one, .zero]⟩),
   (16, ⟨[], 0, [.one, .one, .one, .zero]⟩),
   (-32, ⟨[], 0, [.negOne, .one, .one, .zero]⟩),
   (-32, ⟨[], 0, [.zero, .negOne, .one, .zero]⟩),
   (-32, ⟨[], 0, [.one, .negOne, .one, .zero]⟩),
   (64, ⟨[], 0, [.negOne, .negOne, .one, .zero]⟩),
   (-32, ⟨[], 0, [.zero, .zero, .negOne, .zero]⟩),
   (-48, ⟨[], 0, [.one, .zero, .negOne, .zero]⟩),
   (96, ⟨[], 0, [.negOne, .zero, .negOne, .zero]⟩),
   (-32, ⟨[], 0, [.zero, .one, .negOne, .zero]⟩),
   (-32, ⟨[], 0, [.one, .one, .negOne, .zero]⟩),
   (64, ⟨[], 0, [.negOne, .one, .negOne, .zero]⟩),
   (64, ⟨[], 0, [.zero, .negOne, .negOne, .zero]⟩),
   (64, ⟨[], 0, [.one, .negOne, .negOne, .zero]⟩),
   (-128, ⟨[], 0, [.negOne, .negOne, .negOne, .zero]⟩),
   (-16, ⟨[], 1, []⟩),
   (2/3, ⟨[.piSq], 1, []⟩),
   (1/40, ⟨[.piSq, .piSq], 1, []⟩),
   (-28, ⟨[.zetaThree], 1, []⟩),
   (16, ⟨[], 1, [.zero]⟩),
   (-2/3, ⟨[.piSq], 1, [.zero]⟩),
   (-20, ⟨[.zetaThree], 1, [.zero]⟩),
   (-16, ⟨[.zetaThree], 1, [.one]⟩),
   (32, ⟨[.zetaThree], 1, [.negOne]⟩),
   (32, ⟨[], 1, [.zero, .zero]⟩),
   (-4/3, ⟨[.piSq], 1, [.zero, .zero]⟩),
   (16, ⟨[], 1, [.one, .zero]⟩),
   (-2/3, ⟨[.piSq], 1, [.one, .zero]⟩),
   (-32, ⟨[], 1, [.negOne, .zero]⟩),
   (4/3, ⟨[.piSq], 1, [.negOne, .zero]⟩),
   (40, ⟨[], 1, [.zero, .zero, .zero]⟩),
   (24, ⟨[], 1, [.one, .zero, .zero]⟩),
   (-48, ⟨[], 1, [.negOne, .zero, .zero]⟩),
   (32, ⟨[], 1, [.zero, .one, .zero]⟩),
   (16, ⟨[], 1, [.one, .one, .zero]⟩),
   (-32, ⟨[], 1, [.negOne, .one, .zero]⟩),
   (-64, ⟨[], 1, [.zero, .negOne, .zero]⟩),
   (-32, ⟨[], 1, [.one, .negOne, .zero]⟩),
   (64, ⟨[], 1, [.negOne, .negOne, .zero]⟩),
   (44, ⟨[], 1, [.zero, .zero, .zero, .zero]⟩),
   (28, ⟨[], 1, [.one, .zero, .zero, .zero]⟩),
   (-56, ⟨[], 1, [.negOne, .zero, .zero, .zero]⟩),
   (48, ⟨[], 1, [.zero, .one, .zero, .zero]⟩),
   (24, ⟨[], 1, [.one, .one, .zero, .zero]⟩),
   (-48, ⟨[], 1, [.negOne, .one, .zero, .zero]⟩),
   (-96, ⟨[], 1, [.zero, .negOne, .zero, .zero]⟩),
   (-48, ⟨[], 1, [.one, .negOne, .zero, .zero]⟩),
   (96, ⟨[], 1, [.negOne, .negOne, .zero, .zero]⟩),
   (40, ⟨[], 1, [.zero, .zero, .one, .zero]⟩),
   (24, ⟨[], 1, [.one, .zero, .one, .zero]⟩),
   (-48, ⟨[], 1, [.negOne, .zero, .one, .zero]⟩),
   (32, ⟨[], 1, [.zero, .one, .one, .zero]⟩),
   (16, ⟨[], 1, [.one, .one, .one, .zero]⟩),
   (-32, ⟨[], 1, [.negOne, .one, .one, .zero]⟩),
   (-64, ⟨[], 1, [.zero, .negOne, .one, .zero]⟩),
   (-32, ⟨[], 1, [.one, .negOne, .one, .zero]⟩),
   (64, ⟨[], 1, [.negOne, .negOne, .one, .zero]⟩),
   (-80, ⟨[], 1, [.zero, .zero, .negOne, .zero]⟩),
   (-48, ⟨[], 1, [.one, .zero, .negOne, .zero]⟩),
   (96, ⟨[], 1, [.negOne, .zero, .negOne, .zero]⟩),
   (-64, ⟨[], 1, [.zero, .one, .negOne, .zero]⟩),
   (-32, ⟨[], 1, [.one, .one, .negOne, .zero]⟩),
   (64, ⟨[], 1, [.negOne, .one, .negOne, .zero]⟩),
   (128, ⟨[], 1, [.zero, .negOne, .negOne, .zero]⟩),
   (64, ⟨[], 1, [.one, .negOne, .negOne, .zero]⟩),
   (-128, ⟨[], 1, [.negOne, .negOne, .negOne, .zero]⟩)]

private theorem i15Hx4MomentDataMoving4_cert :
    i15Hx4PolySort (i15Hx4JoinBlocks (-2)
    i15Hx4MomentDataMoving4Z
    i15Hx4MomentDataMoving4O
    i15Hx4MomentDataMoving4P
    i15Hx4MomentDataMoving4N) = i15Hx4MomentDataMoving4 := by
  decide +kernel

private theorem i15Hx4MomentDataMoving4_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (-2) 4 []) =
      i15Hx4PolyValue u i15Hx4MomentDataMoving4 := by
  exact i15Hx4MomentPoly_blocks u (-2) 3 []
    (i15Hx4MomentDataMoving4Z_value u)
    (i15Hx4MomentDataMoving4O_value u)
    (i15Hx4MomentDataMoving4P_value u)
    (i15Hx4MomentDataMoving4N_value u)
    i15Hx4MomentDataMoving4_cert

private def i15Hx4MomentDataFixed0 : I15Hx4Polynomial :=
  [(1, ⟨[], 0, []⟩),
   (-1, ⟨[], 1, []⟩)]

private theorem i15Hx4MomentDataFixed0_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (0) 0 []) = i15Hx4MomentDataFixed0 := by
  decide +kernel

private theorem i15Hx4MomentDataFixed0_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (0) 0 []) =
      i15Hx4PolyValue u i15Hx4MomentDataFixed0 := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataFixed0_cert

private def i15Hx4MomentDataFixed1 : I15Hx4Polynomial :=
  [(-2, ⟨[], 0, []⟩),
   (2, ⟨[], 1, []⟩)]

private theorem i15Hx4MomentDataFixed1_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (0) 1 []) = i15Hx4MomentDataFixed1 := by
  decide +kernel

private theorem i15Hx4MomentDataFixed1_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (0) 1 []) =
      i15Hx4PolyValue u i15Hx4MomentDataFixed1 := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataFixed1_cert

private def i15Hx4MomentDataFixed2 : I15Hx4Polynomial :=
  [(4, ⟨[], 0, []⟩),
   (-1/6, ⟨[.piSq], 0, []⟩),
   (-4, ⟨[], 1, []⟩),
   (1/6, ⟨[.piSq], 1, []⟩)]

private theorem i15Hx4MomentDataFixed2_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (0) 2 []) = i15Hx4MomentDataFixed2 := by
  decide +kernel

private theorem i15Hx4MomentDataFixed2_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (0) 2 []) =
      i15Hx4PolyValue u i15Hx4MomentDataFixed2 := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataFixed2_cert

private def i15Hx4MomentDataFixed3 : I15Hx4Polynomial :=
  [(-8, ⟨[], 0, []⟩),
   (1/3, ⟨[.piSq], 0, []⟩),
   (2, ⟨[.zetaThree], 0, []⟩),
   (8, ⟨[], 1, []⟩),
   (-1/3, ⟨[.piSq], 1, []⟩),
   (-2, ⟨[.zetaThree], 1, []⟩)]

private theorem i15Hx4MomentDataFixed3_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (0) 3 []) = i15Hx4MomentDataFixed3 := by
  decide +kernel

private theorem i15Hx4MomentDataFixed3_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (0) 3 []) =
      i15Hx4PolyValue u i15Hx4MomentDataFixed3 := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataFixed3_cert

private def i15Hx4MomentDataFixed4 : I15Hx4Polynomial :=
  [(16, ⟨[], 0, []⟩),
   (-2/3, ⟨[.piSq], 0, []⟩),
   (-1/40, ⟨[.piSq, .piSq], 0, []⟩),
   (-4, ⟨[.zetaThree], 0, []⟩),
   (-16, ⟨[], 1, []⟩),
   (2/3, ⟨[.piSq], 1, []⟩),
   (1/40, ⟨[.piSq, .piSq], 1, []⟩),
   (4, ⟨[.zetaThree], 1, []⟩)]

private theorem i15Hx4MomentDataFixed4_cert :
    i15Hx4PolySort (i15Hx4MomentPoly (0) 4 []) = i15Hx4MomentDataFixed4 := by
  decide +kernel

private theorem i15Hx4MomentDataFixed4_value (u : ℝ) :
    i15Hx4PolyValue u (i15Hx4MomentPoly (0) 4 []) =
      i15Hx4PolyValue u i15Hx4MomentDataFixed4 := by
  exact i15Hx4PolyValue_eq_sorted u i15Hx4MomentDataFixed4_cert


private def i15Hx4PowerFromBlocks (A B C D E : I15Hx4Polynomial) : I15Hx4Polynomial :=
  i15Hx4PolyAdd (i15Hx4PolyMul (i15Hx4LogPowerPoly 4) A)
    (i15Hx4PolyAdd (i15Hx4PolyScale 4 (i15Hx4PolyMul (i15Hx4LogPowerPoly 3) B))
      (i15Hx4PolyAdd (i15Hx4PolyScale 12 (i15Hx4PolyMul (i15Hx4LogPowerPoly 2) C))
        (i15Hx4PolyAdd (i15Hx4PolyScale 24 (i15Hx4PolyMul (i15Hx4LogPowerPoly 1) D))
          (i15Hx4PolyScale 24 (i15Hx4PolyMul (i15Hx4LogPowerPoly 0) E)))))

private def i15Hx4PowerDataMoving : I15Hx4Polynomial :=
  [(384, ⟨[], 0, []⟩),
   (-16, ⟨[.piSq], 0, []⟩),
   (-3/5, ⟨[.piSq, .piSq], 0, []⟩),
   (-96, ⟨[.zetaThree], 0, []⟩),
   (192, ⟨[], 0, [.zero]⟩),
   (-8, ⟨[.piSq], 0, [.zero]⟩),
   (-48, ⟨[.zetaThree], 0, [.zero]⟩),
   (-384, ⟨[.zetaThree], 0, [.one]⟩),
   (768, ⟨[.zetaThree], 0, [.negOne]⟩),
   (96, ⟨[], 0, [.zero, .zero]⟩),
   (-4, ⟨[.piSq], 0, [.zero, .zero]⟩),
   (384, ⟨[], 0, [.one, .zero]⟩),
   (-16, ⟨[.piSq], 0, [.one, .zero]⟩),
   (-768, ⟨[], 0, [.negOne, .zero]⟩),
   (32, ⟨[.piSq], 0, [.negOne, .zero]⟩),
   (48, ⟨[], 0, [.zero, .zero, .zero]⟩),
   (192, ⟨[], 0, [.one, .zero, .zero]⟩),
   (-384, ⟨[], 0, [.negOne, .zero, .zero]⟩),
   (192, ⟨[], 0, [.zero, .one, .zero]⟩),
   (384, ⟨[], 0, [.one, .one, .zero]⟩),
   (-768, ⟨[], 0, [.negOne, .one, .zero]⟩),
   (-384, ⟨[], 0, [.zero, .negOne, .zero]⟩),
   (-768, ⟨[], 0, [.one, .negOne, .zero]⟩),
   (1536, ⟨[], 0, [.negOne, .negOne, .zero]⟩),
   (24, ⟨[], 0, [.zero, .zero, .zero, .zero]⟩),
   (96, ⟨[], 0, [.one, .zero, .zero, .zero]⟩),
   (-192, ⟨[], 0, [.negOne, .zero, .zero, .zero]⟩),
   (96, ⟨[], 0, [.zero, .one, .zero, .zero]⟩),
   (192, ⟨[], 0, [.one, .one, .zero, .zero]⟩),
   (-384, ⟨[], 0, [.negOne, .one, .zero, .zero]⟩),
   (-192, ⟨[], 0, [.zero, .negOne, .zero, .zero]⟩),
   (-384, ⟨[], 0, [.one, .negOne, .zero, .zero]⟩),
   (768, ⟨[], 0, [.negOne, .negOne, .zero, .zero]⟩),
   (96, ⟨[], 0, [.zero, .zero, .one, .zero]⟩),
   (384, ⟨[], 0, [.one, .zero, .one, .zero]⟩),
   (-768, ⟨[], 0, [.negOne, .zero, .one, .zero]⟩),
   (192, ⟨[], 0, [.zero, .one, .one, .zero]⟩),
   (384, ⟨[], 0, [.one, .one, .one, .zero]⟩),
   (-768, ⟨[], 0, [.negOne, .one, .one, .zero]⟩),
   (-384, ⟨[], 0, [.zero, .negOne, .one, .zero]⟩),
   (-768, ⟨[], 0, [.one, .negOne, .one, .zero]⟩),
   (1536, ⟨[], 0, [.negOne, .negOne, .one, .zero]⟩),
   (-192, ⟨[], 0, [.zero, .zero, .negOne, .zero]⟩),
   (-768, ⟨[], 0, [.one, .zero, .negOne, .zero]⟩),
   (1536, ⟨[], 0, [.negOne, .zero, .negOne, .zero]⟩),
   (-384, ⟨[], 0, [.zero, .one, .negOne, .zero]⟩),
   (-768, ⟨[], 0, [.one, .one, .negOne, .zero]⟩),
   (1536, ⟨[], 0, [.negOne, .one, .negOne, .zero]⟩),
   (768, ⟨[], 0, [.zero, .negOne, .negOne, .zero]⟩),
   (1536, ⟨[], 0, [.one, .negOne, .negOne, .zero]⟩),
   (-3072, ⟨[], 0, [.negOne, .negOne, .negOne, .zero]⟩),
   (-384, ⟨[], 1, []⟩),
   (16, ⟨[.piSq], 1, []⟩),
   (3/5, ⟨[.piSq, .piSq], 1, []⟩),
   (-672, ⟨[.zetaThree], 1, []⟩),
   (576, ⟨[], 1, [.zero]⟩),
   (-24, ⟨[.piSq], 1, [.zero]⟩),
   (-144, ⟨[.zetaThree], 1, [.zero]⟩),
   (-384, ⟨[.zetaThree], 1, [.one]⟩),
   (768, ⟨[.zetaThree], 1, [.negOne]⟩),
   (288, ⟨[], 1, [.zero, .zero]⟩),
   (-12, ⟨[.piSq], 1, [.zero, .zero]⟩),
   (384, ⟨[], 1, [.one, .zero]⟩),
   (-16, ⟨[.piSq], 1, [.one, .zero]⟩),
   (-768, ⟨[], 1, [.negOne, .zero]⟩),
   (32, ⟨[.piSq], 1, [.negOne, .zero]⟩),
   (144, ⟨[], 1, [.zero, .zero, .zero]⟩),
   (192, ⟨[], 1, [.one, .zero, .zero]⟩),
   (-384, ⟨[], 1, [.negOne, .zero, .zero]⟩),
   (576, ⟨[], 1, [.zero, .one, .zero]⟩),
   (384, ⟨[], 1, [.one, .one, .zero]⟩),
   (-768, ⟨[], 1, [.negOne, .one, .zero]⟩),
   (-1152, ⟨[], 1, [.zero, .negOne, .zero]⟩),
   (-768, ⟨[], 1, [.one, .negOne, .zero]⟩),
   (1536, ⟨[], 1, [.negOne, .negOne, .zero]⟩),
   (72, ⟨[], 1, [.zero, .zero, .zero, .zero]⟩),
   (96, ⟨[], 1, [.one, .zero, .zero, .zero]⟩),
   (-192, ⟨[], 1, [.negOne, .zero, .zero, .zero]⟩),
   (288, ⟨[], 1, [.zero, .one, .zero, .zero]⟩),
   (192, ⟨[], 1, [.one, .one, .zero, .zero]⟩),
   (-384, ⟨[], 1, [.negOne, .one, .zero, .zero]⟩),
   (-576, ⟨[], 1, [.zero, .negOne, .zero, .zero]⟩),
   (-384, ⟨[], 1, [.one, .negOne, .zero, .zero]⟩),
   (768, ⟨[], 1, [.negOne, .negOne, .zero, .zero]⟩),
   (288, ⟨[], 1, [.zero, .zero, .one, .zero]⟩),
   (384, ⟨[], 1, [.one, .zero, .one, .zero]⟩),
   (-768, ⟨[], 1, [.negOne, .zero, .one, .zero]⟩),
   (576, ⟨[], 1, [.zero, .one, .one, .zero]⟩),
   (384, ⟨[], 1, [.one, .one, .one, .zero]⟩),
   (-768, ⟨[], 1, [.negOne, .one, .one, .zero]⟩),
   (-1152, ⟨[], 1, [.zero, .negOne, .one, .zero]⟩),
   (-768, ⟨[], 1, [.one, .negOne, .one, .zero]⟩),
   (1536, ⟨[], 1, [.negOne, .negOne, .one, .zero]⟩),
   (-576, ⟨[], 1, [.zero, .zero, .negOne, .zero]⟩),
   (-768, ⟨[], 1, [.one, .zero, .negOne, .zero]⟩),
   (1536, ⟨[], 1, [.negOne, .zero, .negOne, .zero]⟩),
   (-1152, ⟨[], 1, [.zero, .one, .negOne, .zero]⟩),
   (-768, ⟨[], 1, [.one, .one, .negOne, .zero]⟩),
   (1536, ⟨[], 1, [.negOne, .one, .negOne, .zero]⟩),
   (2304, ⟨[], 1, [.zero, .negOne, .negOne, .zero]⟩),
   (1536, ⟨[], 1, [.one, .negOne, .negOne, .zero]⟩),
   (-3072, ⟨[], 1, [.negOne, .negOne, .negOne, .zero]⟩)]

private theorem i15Hx4PowerDataMoving_cert :
    i15Hx4PolySort (i15Hx4PowerFromBlocks
      i15Hx4MomentDataMoving0
      i15Hx4MomentDataMoving1
      i15Hx4MomentDataMoving2
      i15Hx4MomentDataMoving3
      i15Hx4MomentDataMoving4) =
      i15Hx4PowerDataMoving := by
  decide +kernel

private theorem i15Hx4PowerDataMoving_value {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    i15Hx4PolyValue u (i15Hx4SlicePowerPoly (-2)) =
      i15Hx4PolyValue u i15Hx4PowerDataMoving := by
  rw [← i15Hx4PolyValue_eq_sorted u i15Hx4PowerDataMoving_cert]
  simp only [i15Hx4PowerFromBlocks, i15Hx4SlicePowerPoly, i15Hx4SlicePowerTerm,
    i15Hx4PolyValue_add, i15Hx4PolyValue_scale, i15Hx4PolyValue_mul hu,
    i15Hx4MomentDataMoving0_value, i15Hx4MomentDataMoving1_value,
    i15Hx4MomentDataMoving2_value, i15Hx4MomentDataMoving3_value,
    i15Hx4MomentDataMoving4_value, Rat.cast_one, one_mul]

private def i15Hx4PowerDataFixed : I15Hx4Polynomial :=
  [(384, ⟨[], 0, []⟩),
   (-16, ⟨[.piSq], 0, []⟩),
   (-3/5, ⟨[.piSq, .piSq], 0, []⟩),
   (-96, ⟨[.zetaThree], 0, []⟩),
   (192, ⟨[], 0, [.zero]⟩),
   (-8, ⟨[.piSq], 0, [.zero]⟩),
   (-48, ⟨[.zetaThree], 0, [.zero]⟩),
   (96, ⟨[], 0, [.zero, .zero]⟩),
   (-4, ⟨[.piSq], 0, [.zero, .zero]⟩),
   (48, ⟨[], 0, [.zero, .zero, .zero]⟩),
   (24, ⟨[], 0, [.zero, .zero, .zero, .zero]⟩),
   (-384, ⟨[], 1, []⟩),
   (16, ⟨[.piSq], 1, []⟩),
   (3/5, ⟨[.piSq, .piSq], 1, []⟩),
   (96, ⟨[.zetaThree], 1, []⟩),
   (-192, ⟨[], 1, [.zero]⟩),
   (8, ⟨[.piSq], 1, [.zero]⟩),
   (48, ⟨[.zetaThree], 1, [.zero]⟩),
   (-96, ⟨[], 1, [.zero, .zero]⟩),
   (4, ⟨[.piSq], 1, [.zero, .zero]⟩),
   (-48, ⟨[], 1, [.zero, .zero, .zero]⟩),
   (-24, ⟨[], 1, [.zero, .zero, .zero, .zero]⟩)]

private theorem i15Hx4PowerDataFixed_cert :
    i15Hx4PolySort (i15Hx4PowerFromBlocks
      i15Hx4MomentDataFixed0
      i15Hx4MomentDataFixed1
      i15Hx4MomentDataFixed2
      i15Hx4MomentDataFixed3
      i15Hx4MomentDataFixed4) =
      i15Hx4PowerDataFixed := by
  decide +kernel

private theorem i15Hx4PowerDataFixed_value {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    i15Hx4PolyValue u (i15Hx4SlicePowerPoly (0)) =
      i15Hx4PolyValue u i15Hx4PowerDataFixed := by
  rw [← i15Hx4PolyValue_eq_sorted u i15Hx4PowerDataFixed_cert]
  simp only [i15Hx4PowerFromBlocks, i15Hx4SlicePowerPoly, i15Hx4SlicePowerTerm,
    i15Hx4PolyValue_add, i15Hx4PolyValue_scale, i15Hx4PolyValue_mul hu,
    i15Hx4MomentDataFixed0_value, i15Hx4MomentDataFixed1_value,
    i15Hx4MomentDataFixed2_value, i15Hx4MomentDataFixed3_value,
    i15Hx4MomentDataFixed4_value, Rat.cast_one, one_mul]


private def i15Hx4JoinedPowerData : I15Hx4Polynomial :=
  i15Hx4PolyAdd (i15Hx4PolyMul (i15Hx4PolyMul i15Hx4OneSubPoly i15Hx4OneSubPoly)
    i15Hx4PowerDataMoving) (i15Hx4PolyScale (-1) i15Hx4PowerDataFixed)

private theorem i15Hx4JoinedPowerData_cert :
    i15Hx4PolySort i15Hx4JoinedPowerData = i15Hx4PolySort i15Hx4H4Poly := by
  decide +kernel

/-- The two polynomials for the cleared signed slice have the same real evaluation. -/
theorem i15Hx4_polynomial_evaluation {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    i15Hx4PolyValue u i15Hx4SlicePoly = i15Hx4PolyValue u i15Hx4H4Poly := by
  calc
    _ = i15Hx4PolyValue u i15Hx4JoinedPowerData := by
      simp only [i15Hx4SlicePoly, i15Hx4JoinedPowerData, i15Hx4PolyValue_add,
        i15Hx4PolyValue_mul hu, i15Hx4PolyValue_scale, i15Hx4PowerDataMoving_value hu,
        i15Hx4PowerDataFixed_value hu]
    _ = _ := by
      rw [i15Hx4PolyValue_eq_sorted u i15Hx4JoinedPowerData_cert, i15Hx4PolyValue_sort]

end QED.ThreeLoopD
