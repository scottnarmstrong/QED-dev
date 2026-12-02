/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertChunks

/-!
# Rational outer word certificates

The evaluated primitive is collected in bounded rational
chunks, retaining each scalar monomial and pole word.
-/

public section

namespace QED.ThreeLoopD.I5C2Cert

/-- Collected rational word terms for outerChunk6. -/
@[expose] def outerChunk6 : List I5C2OuterTerm :=
  i5C2DecodeOuterTable
    [(4, 56, 4), (3, 172, 4), (12, 19, 12), (24, 2, 76), (-12, 2, 396), (-12, 2, 460), (4, 55,
     4), (3, 91, 4), (21, 10, 12), (96, 1, 76), (-60, 1, 396), (-60, 1, 460), (-8, 6, 52), (-12,
     10, 52), (-48, 1, 116), (-96, 0, 628), (-132, 0, 908), (-168, 0, 3148), (48, 0, 3188), (72,
     0, 3468), (48, 0, 3700), (72, 0, 3980), (72, 0, 3532), (-8, 6, 60), (-12, 10, 60), (-48, 1,
     124), (-96, 0, 636), (-132, 0, 972), (-168, 0, 3660), (48, 0, 3196), (48, 0, 3708), (72, 0,
     4044), (12, 6, 12), (216, 0, 588), (24, 1, 436), (18, 1, 500), (12, 1, 444), (12, 1, 508),
     (24, 0, 948), (24, 0, 1012), (24, 0, 956), (24, 0, 1020)]

/-- Weighted evaluation of the corresponding outer terms. -/
theorem outerChunk6_eval (s : ℝ) (G : List I5C2Pole → ℂ) :
    i5C2EvalOuterAt s G
      ((((((i5C2OuterRawGroup 0).take 2262).take 1131).take 565).take 282).take 141) =
      i5C2EvalOuterAt s G outerChunk6 := by
  exact i5C2_evalOuterAt_eq_of_norm_diff _ _ (by decide +kernel) s G

/-- Collected rational word terms for outerChunk7. -/
@[expose] def outerChunk7 : List I5C2OuterTerm :=
  i5C2DecodeOuterTable
    [(-24, 0, 3188), (-24, 0, 3700), (-24, 0, 3468), (-24, 0, 3980), (-48, 0, 3532), (-24, 0,
     3196), (-6, 1, 500), (-24, 0, 3708), (-48, 0, 4044), (24, 1, 396), (24, 1, 460), (-12, 1,
     436), (48, 0, 3148), (48, 0, 908), (48, 0, 3660), (48, 0, 972)]

/-- Weighted evaluation of the corresponding outer terms. -/
theorem outerChunk7_eval (s : ℝ) (G : List I5C2Pole → ℂ) :
    i5C2EvalOuterAt s G
      ((((((i5C2OuterRawGroup 0).take 2262).take 1131).take 565).take 282).drop 141) =
      i5C2EvalOuterAt s G outerChunk7 := by
  exact i5C2_evalOuterAt_eq_of_norm_diff _ _ (by decide +kernel) s G

/-- Collected rational word terms for outerChunk5. -/
@[expose] def outerChunk5 : List I5C2OuterTerm :=
  i5C2DecodeOuterTable
    [(4, 56, 4), (3, 172, 4), (12, 19, 12), (24, 2, 76), (-12, 2, 396), (-12, 2, 460), (4, 55,
     4), (3, 91, 4), (21, 10, 12), (96, 1, 76), (-36, 1, 396), (-36, 1, 460), (-8, 6, 52), (-12,
     10, 52), (-48, 1, 116), (-96, 0, 628), (-84, 0, 908), (-120, 0, 3148), (24, 0, 3188), (48,
     0, 3468), (24, 0, 3700), (48, 0, 3980), (24, 0, 3532), (-8, 6, 60), (-12, 10, 60), (-48, 1,
     124), (-96, 0, 636), (-84, 0, 972), (-120, 0, 3660), (24, 0, 3196), (24, 0, 3708), (24, 0,
     4044), (12, 6, 12), (216, 0, 588), (12, 1, 436), (12, 1, 500), (12, 1, 444), (12, 1, 508),
     (24, 0, 948), (24, 0, 1012), (24, 0, 956), (24, 0, 1020)]

/-- Weighted evaluation of the corresponding outer terms. -/
theorem outerChunk5_eval (s : ℝ) (G : List I5C2Pole → ℂ) :
    i5C2EvalOuterAt s G
      (((((i5C2OuterRawGroup 0).take 2262).take 1131).take 565).take 282) =
      i5C2EvalOuterAt s G outerChunk5 := by
  refine (i5C2_evalOuterAt_eq_of_split _ _ _ 141 s G
    (outerChunk6_eval s G) (outerChunk7_eval s G)).trans ?_
  exact i5C2_evalOuterAt_eq_of_norm_diff _ _ (by decide +kernel) s G

/-- Collected rational word terms for outerChunk9. -/
@[expose] def outerChunk9 : List I5C2OuterTerm :=
  i5C2DecodeOuterTable
    [(12, 0, 3532), (16, 0, 4044), (4, 0, 3188), (12, 0, 3700), (-6, 0, 3508), (-10, 0, 4020),
     (-12, 0, 3572), (-12, 0, 4084), (12, 0, 3196), (16, 0, 3708), (-12, 0, 3516), (-12, 0,
     4028), (-12, 0, 3580), (-12, 0, 4092), (-2, 91, 4), (-12, 10, 12), (6, 10, 52), (4, 10, 60),
     (-48, 1, 76), (24, 1, 396), (24, 1, 116), (16, 1, 460), (16, 1, 124), (-10, 1, 436), (-6, 1,
     500), (-6, 1, 444), (-4, 1, 508), (-96, 0, 588), (48, 0, 3148), (48, 0, 908), (48, 0, 628),
     (32, 0, 3660), (32, 0, 972), (32, 0, 636), (-20, 0, 3468), (-12, 0, 3980), (-20, 0, 948),
     (-12, 0, 1012), (-12, 0, 956), (-8, 0, 1020)]

/-- Weighted evaluation of the corresponding outer terms. -/
theorem outerChunk9_eval (s : ℝ) (G : List I5C2Pole → ℂ) :
    i5C2EvalOuterAt s G
      ((((((i5C2OuterRawGroup 0).take 2262).take 1131).take 565).drop 282).take 141) =
      i5C2EvalOuterAt s G outerChunk9 := by
  exact i5C2_evalOuterAt_eq_of_norm_diff _ _ (by decide +kernel) s G

/-- Collected rational word terms for outerChunk10. -/
@[expose] def outerChunk10 : List I5C2OuterTerm :=
  i5C2DecodeOuterTable
    [(12, 0, 3572), (12, 0, 3516), (-2, 1, 436), (-4, 0, 948), (-4, 0, 3188), (-4, 0, 3468), (6,
     0, 3508), (10, 0, 4020), (-6, 1, 500), (-12, 0, 1012), (-12, 0, 3700), (-12, 0, 3980), (12,
     0, 4084), (12, 0, 4028), (-6, 1, 444), (-12, 0, 956), (-12, 0, 3196), (-12, 0, 3532), (12,
     0, 3580), (2, 10, 60), (8, 1, 124), (8, 1, 460), (-8, 1, 508), (16, 0, 636), (16, 0, 972),
     (-16, 0, 3708), (-16, 0, 1020), (40, 0, 3660), (-16, 0, 4044), (12, 0, 4092), (-2, 7, 4),
     (24, 0, 3148), (-6, 55, 4), (-12, 6, 12), (-1, 91, 4), (-6, 10, 12), (-24, 1, 76), (-48, 0,
     588), (-1, 181, 4), (-2, 182, 4), (-6, 20, 12), (-2, 20, 44), (2, 20, 28), (1, 172, 4), (3,
     19, 12), (1, 19, 44), (-1, 19, 28), (4, 19, 52), (4, 20, 52), (12, 2, 116), (12, 2, 396),
     (4, 2, 372), (4, 2, 428), (-4, 2, 244), (-4, 2, 412), (4, 19, 60), (4, 20, 60), (12, 2,
     124), (12, 2, 460)]

/-- Weighted evaluation of the corresponding outer terms. -/
theorem outerChunk10_eval (s : ℝ) (G : List I5C2Pole → ℂ) :
    i5C2EvalOuterAt s G
      ((((((i5C2OuterRawGroup 0).take 2262).take 1131).take 565).drop 282).drop 141) =
      i5C2EvalOuterAt s G outerChunk10 := by
  exact i5C2_evalOuterAt_eq_of_norm_diff _ _ (by decide +kernel) s G

end QED.ThreeLoopD.I5C2Cert
