/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertOuter08

/-!
# Rational outer word certificates

The evaluated primitive is collected in bounded rational
chunks, retaining each scalar monomial and pole word.
-/

public section

namespace QED.ThreeLoopD.I5C2Cert

/-- Collected rational word terms for outerChunk43. -/
@[expose] def outerChunk43 : List I5C2OuterTerm :=
  i5C2DecodeOuterTable
    [(-12, 2, 244), (-12, 0, 924), (-12, 0, 756), (-12, 0, 1652), (-12, 0, 2972), (-12, 0, 2804),
     (-12, 0, 1908), (36, 0, 3484), (24, 0, 3316), (24, 0, 1972), (32, 0, 3996), (20, 0, 3828),
     (22, 0, 2036), (-12, 2, 476), (-12, 2, 252), (-12, 0, 988), (-12, 0, 764), (-12, 0, 1660),
     (-12, 0, 3036), (-12, 0, 2812), (-12, 0, 1916), (34, 0, 3548), (22, 0, 3324), (22, 0, 1980),
     (28, 0, 4060), (18, 0, 3836), (20, 0, 2044), (-12, 0, 3164), (-12, 0, 3420), (12, 2, 436),
     (12, 0, 948), (12, 0, 3188), (12, 0, 2996), (12, 0, 3444), (-36, 0, 3508), (-32, 0, 4020),
     (-32, 0, 3572), (12, 2, 500), (12, 2, 444), (12, 0, 1012), (12, 0, 956), (12, 0, 3196), (12,
     0, 3060), (12, 0, 3004), (12, 0, 3452), (-32, 0, 3516), (-28, 0, 4084), (-28, 0, 4028),
     (-28, 0, 3580), (-12, 0, 3676), (-12, 0, 3932), (12, 0, 3700), (12, 0, 3956), (12, 2, 508),
     (12, 0, 1020), (12, 0, 3708), (12, 0, 3068), (12, 0, 3964), (-24, 0, 4092), (12, 7, 4), (12,
     6, 28), (-12, 2, 220), (-12, 0, 732), (-12, 0, 2780), (12, 0, 1756), (-12, 0, 1948), (-12,
     0, 1780), (-12, 0, 2012), (-12, 0, 1788)]

/-- Weighted evaluation of the corresponding outer terms. -/
theorem outerChunk43_eval (s : ℝ) (G : List I5C2Pole → ℂ) :
    i5C2EvalOuterAt s G
      (((((i5C2OuterRawGroup 0).drop 2262).take 1131).drop 565).take 283) =
      i5C2EvalOuterAt s G outerChunk43 := by
  refine (i5C2_evalOuterAt_eq_of_split _ _ _ 141 s G
    (outerChunk44_eval s G) (outerChunk45_eval s G)).trans ?_
  exact i5C2_evalOuterAt_eq_of_norm_diff _ _ (by decide +kernel) s G

/-- Collected rational word terms for outerChunk47. -/
@[expose] def outerChunk47 : List I5C2OuterTerm :=
  i5C2DecodeOuterTable
    [(4, 0, 3996), (4, 0, 3828), (8, 0, 4060), (6, 0, 3836), (2, 0, 1980), (2, 0, 3324), (2, 0,
     3548), (-4, 0, 3516), (-4, 0, 3572), (-8, 0, 4028), (-8, 0, 3580), (2, 0, 2036), (-4, 0,
     4020), (-8, 0, 4084), (4, 0, 2044), (-12, 0, 4092), (3, 0, 1164), (3, 0, 1196), (3, 0,
     2188), (3, 0, 2220), (-3, 0, 676), (3, 0, 1292), (-3, 0, 2724), (3, 0, 1324), (-3, 2, 292),
     (-3, 0, 804), (3, 0, 2316), (-3, 0, 2852), (3, 0, 2348), (-3, 7, 4)]

/-- Weighted evaluation of the corresponding outer terms. -/
theorem outerChunk47_eval (s : ℝ) (G : List I5C2Pole → ℂ) :
    i5C2EvalOuterAt s G
      ((((((i5C2OuterRawGroup 0).drop 2262).take 1131).drop 565).drop 283).take 141) =
      i5C2EvalOuterAt s G outerChunk47 := by
  exact i5C2_evalOuterAt_eq_of_norm_diff _ _ (by decide +kernel) s G

/-- Collected rational word terms for outerChunk48. -/
@[expose] def outerChunk48 : List I5C2OuterTerm :=
  i5C2DecodeOuterTable
    [(3, 0, 676), (3, 0, 2724), (3, 2, 292), (9, 0, 804), (3, 0, 2852), (-3, 1, 148), (3, 0,
     1684), (-3, 0, 1180), (-6, 0, 660), (6, 0, 1164), (-3, 0, 1812), (-3, 0, 2260), (-3, 0,
     2204), (6, 0, 2132), (6, 0, 2188), (-3, 0, 1700), (-3, 0, 1252), (-3, 0, 1308), (6, 0,
     1292), (3, 1, 292), (-3, 0, 1828), (-3, 0, 2276), (-3, 0, 2332), (6, 0, 2148), (6, 0, 2316),
     (3, 6, 20), (3/2, 10, 20), (6, 1, 84), (6, 1, 140), (12, 0, 596), (12, 0, 652), (12, 0,
     1100), (6, 0, 1172), (6, 0, 2196), (6, 0, 1300), (6, 0, 1188), (3, 0, 2324), (3, 0, 2212),
     (3, 0, 1316), (-6, 0, 1620), (-6, 0, 1676), (-6, 0, 1228)]

/-- Weighted evaluation of the corresponding outer terms. -/
theorem outerChunk48_eval (s : ℝ) (G : List I5C2Pole → ℂ) :
    i5C2EvalOuterAt s G
      ((((((i5C2OuterRawGroup 0).drop 2262).take 1131).drop 565).drop 283).drop 141) =
      i5C2EvalOuterAt s G outerChunk48 := by
  exact i5C2_evalOuterAt_eq_of_norm_diff _ _ (by decide +kernel) s G

/-- Collected rational word terms for outerChunk46. -/
@[expose] def outerChunk46 : List I5C2OuterTerm :=
  i5C2DecodeOuterTable
    [(4, 0, 3996), (4, 0, 3828), (8, 0, 4060), (6, 0, 3836), (2, 0, 1980), (2, 0, 3324), (2, 0,
     3548), (-4, 0, 3516), (-4, 0, 3572), (-8, 0, 4028), (-8, 0, 3580), (2, 0, 2036), (-4, 0,
     4020), (-8, 0, 4084), (4, 0, 2044), (-12, 0, 4092), (-6, 0, 660), (9, 0, 1164), (3, 0,
     1196), (6, 0, 2132), (9, 0, 2188), (3, 0, 2220), (9, 0, 1292), (3, 0, 1324), (6, 0, 804),
     (6, 0, 2148), (9, 0, 2316), (3, 0, 2348), (3, 6, 20), (-3, 7, 4), (-3, 1, 148), (3, 0,
     1684), (-3, 0, 1180), (-3, 0, 1812), (-3, 0, 2260), (-3, 0, 2204), (-3, 0, 1700), (-3, 0,
     1252), (-3, 0, 1308), (3, 1, 292), (-3, 0, 1828), (-3, 0, 2276), (-3, 0, 2332), (3/2, 10,
     20), (6, 1, 84), (6, 1, 140), (12, 0, 596), (12, 0, 652), (12, 0, 1100), (6, 0, 1172), (6,
     0, 2196), (6, 0, 1300), (6, 0, 1188), (3, 0, 2324), (3, 0, 2212), (3, 0, 1316), (-6, 0,
     1620), (-6, 0, 1676), (-6, 0, 1228)]

/-- Weighted evaluation of the corresponding outer terms. -/
theorem outerChunk46_eval (s : ℝ) (G : List I5C2Pole → ℂ) :
    i5C2EvalOuterAt s G
      (((((i5C2OuterRawGroup 0).drop 2262).take 1131).drop 565).drop 283) =
      i5C2EvalOuterAt s G outerChunk46 := by
  refine (i5C2_evalOuterAt_eq_of_split _ _ _ 141 s G
    (outerChunk47_eval s G) (outerChunk48_eval s G)).trans ?_
  exact i5C2_evalOuterAt_eq_of_norm_diff _ _ (by decide +kernel) s G

/-- Collected rational word terms for outerChunk42. -/
@[expose] def outerChunk42 : List I5C2OuterTerm :=
  i5C2DecodeOuterTable
    [(-12, 2, 244), (-12, 0, 924), (-12, 0, 756), (-12, 0, 1652), (-12, 0, 2972), (-12, 0, 2804),
     (-12, 0, 1908), (36, 0, 3484), (24, 0, 3316), (24, 0, 1972), (36, 0, 3996), (24, 0, 3828),
     (24, 0, 2036), (-12, 2, 476), (-12, 2, 252), (-12, 0, 988), (-12, 0, 764), (-12, 0, 1660),
     (-12, 0, 3036), (-12, 0, 2812), (-12, 0, 1916), (36, 0, 3548), (24, 0, 3324), (24, 0, 1980),
     (36, 0, 4060), (24, 0, 3836), (24, 0, 2044), (-12, 0, 3164), (-12, 0, 3420), (12, 2, 436),
     (12, 0, 948), (12, 0, 3188), (12, 0, 2996), (12, 0, 3444), (-36, 0, 3508), (-36, 0, 4020),
     (-36, 0, 3572), (12, 2, 500), (12, 2, 444), (12, 0, 1012), (12, 0, 956), (12, 0, 3196), (12,
     0, 3060), (12, 0, 3004), (12, 0, 3452), (-36, 0, 3516), (-36, 0, 4084), (-36, 0, 4028),
     (-36, 0, 3580), (-12, 0, 3676), (-12, 0, 3932), (12, 0, 3700), (12, 0, 3956), (12, 2, 508),
     (12, 0, 1020), (12, 0, 3708), (12, 0, 3068), (12, 0, 3964), (-36, 0, 4092), (9, 7, 4), (12,
     6, 28), (-12, 2, 220), (-12, 0, 732), (-12, 0, 2780), (12, 0, 1756), (-12, 0, 1948), (-12,
     0, 1780), (-12, 0, 2012), (-12, 0, 1788), (-6, 0, 660), (9, 0, 1164), (3, 0, 1196), (6, 0,
     2132), (9, 0, 2188), (3, 0, 2220), (9, 0, 1292), (3, 0, 1324), (6, 0, 804), (6, 0, 2148),
     (9, 0, 2316), (3, 0, 2348), (3, 6, 20), (-3, 1, 148), (3, 0, 1684), (-3, 0, 1180), (-3, 0,
     1812), (-3, 0, 2260), (-3, 0, 2204), (-3, 0, 1700), (-3, 0, 1252), (-3, 0, 1308), (3, 1,
     292), (-3, 0, 1828), (-3, 0, 2276), (-3, 0, 2332), (3/2, 10, 20), (6, 1, 84), (6, 1, 140),
     (12, 0, 596), (12, 0, 652), (12, 0, 1100), (6, 0, 1172), (6, 0, 2196), (6, 0, 1300), (6, 0,
     1188), (3, 0, 2324), (3, 0, 2212), (3, 0, 1316), (-6, 0, 1620), (-6, 0, 1676), (-6, 0, 1228)]

/-- Weighted evaluation of the corresponding outer terms. -/
theorem outerChunk42_eval (s : ℝ) (G : List I5C2Pole → ℂ) :
    i5C2EvalOuterAt s G
      ((((i5C2OuterRawGroup 0).drop 2262).take 1131).drop 565) =
      i5C2EvalOuterAt s G outerChunk42 := by
  refine (i5C2_evalOuterAt_eq_of_split _ _ _ 283 s G
    (outerChunk43_eval s G) (outerChunk46_eval s G)).trans ?_
  exact i5C2_evalOuterAt_eq_of_norm_diff _ _ (by decide +kernel) s G

end QED.ThreeLoopD.I5C2Cert
