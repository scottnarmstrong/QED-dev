/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertTensor06

/-!
# Tensor arithmetic certificate for the second I5 kernel coefficient

These tables are checked by exact rational arithmetic and weighted
evaluation. The coefficient groups are organized by radial kernels.
-/

public section

open Set

namespace QED.ThreeLoopD.I5C2Cert

open I5C2TensorTerm

/-- Compact coefficients of tensorChunk31. -/
@[expose] def tensorChunk31Codes : List I5C2EncodedTensor :=
  [(6, 0, 0, 214), (-8, 0, 0, 246), (-32, 0, 0, 182), (12, 0, 0, 158), (-16, 0, 0, 435), (-24,
   0, 0, 406), (-24, 0, 0, 470), (16, 0, 1, 62), (-24, 0, 0, 190), (-24, 0, 0, 407), (16, 0, 1,
   55), (-24, 0, 0, 183), (8, 0, 2, 62), (8, 0, 3, 62), (8, 0, 2, 55), (8, 0, 3, 55), (24, 0,
   0, 126), (24, 0, 0, 119), (8, 0, 0, 382), (-8, 0, 0, 343), (-8, 0, 0, 175), (8, 0, 0, 375),
   (-16, 0, 0, 501), (-8, 0, 0, 469), (-12, 0, 0, 405), (-12, 0, 0, 181), (-8, 0, 0, 189),
   (-16, 0, 0, 445), (-8, 0, 0, 254), (-8, 0, 0, 247), (-16, 0, 0, 499), (-16, 0, 0, 443), (12,
   0, 0, 206), (12, 0, 0, 241), (-24, 0, 0, 401), (12, 0, 0, 409), (6, 0, 0, 273), (6, 0, 0,
   278), (6, 0, 0, 166), (6, 0, 0, 161), (-4, 0, 0, 309), (4, 0, 0, 238), (-4, 0, 0, 213), (-4,
   0, 0, 157)]

/-- Decoded word sum of tensorChunk31. -/
@[expose] def tensorChunk31 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk31Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk31_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s
      (rawDerivative .zero (((((tensorRoot).drop 777).take 348).drop 195).drop 89)) =
      eval ρ s tensorChunk31 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk29. -/
@[expose] def tensorChunk29Codes : List I5C2EncodedTensor :=
  [(-16, 0, 0, 469), (16, 0, 0, 465), (24, 0, 0, 489), (2, 0, 0, 303), (-8, 0, 0, 313), (20, 0,
   0, 377), (4, 0, 0, 317), (4, 0, 0, 485), (-8, 0, 0, 481), (-4, 0, 0, 239), (-16, 0, 0, 249),
   (-8, 0, 0, 253), (-8, 0, 0, 477), (-16, 0, 0, 473), (-8, 0, 0, 159), (16, 0, 0, 185), (-2,
   0, 0, 287), (4, 0, 0, 223), (-4, 0, 0, 367), (-8, 0, 0, 381), (-8, 0, 0, 493), (4, 0, 0,
   351), (-8, 5, 0, 49), (-8, 5, 1, 6), (-4, 5, 2, 6), (-4, 5, 3, 6), (-12, 5, 0, 14), (-4, 5,
   0, 46), (-8, 5, 0, 53), (4, 5, 0, 30), (-8, 5, 0, 57), (-8, 5, 1, 7), (-4, 5, 2, 7), (-4, 5,
   3, 7), (-12, 5, 0, 15), (-4, 5, 0, 47), (-8, 5, 0, 61), (4, 5, 0, 31), (4, 6, 0, 6), (-8, 0,
   1, 22), (8, 0, 9, 6), (-12, 0, 0, 78), (-18, 0, 0, 86), (-12, 0, 0, 142), (-42, 0, 0, 401),
   (2, 0, 2, 22), (-8, 0, 17, 6), (-8, 0, 10, 6), (2, 0, 3, 22), (-8, 0, 25, 6), (-8, 0, 11,
   6), (-4, 0, 18, 6), (-4, 0, 26, 6), (-4, 0, 19, 6), (-4, 0, 27, 6), (-12, 0, 2, 14), (-12,
   0, 3, 14), (16, 0, 1, 54), (8, 0, 2, 54), (8, 0, 3, 54), (24, 0, 0, 118), (8, 0, 0, 374),
   (-8, 0, 0, 342), (-8, 0, 0, 174), (-16, 0, 0, 437), (-20, 0, 0, 405), (-20, 0, 0, 181), (-8,
   0, 0, 246), (6, 0, 0, 214), (12, 0, 0, 158), (-16, 0, 0, 435), (16, 0, 1, 62), (16, 0, 1,
   55), (8, 0, 2, 62), (8, 0, 3, 62), (8, 0, 2, 55), (8, 0, 3, 55), (24, 0, 0, 126), (24, 0, 0,
   119), (8, 0, 0, 382), (-8, 0, 0, 343), (-8, 0, 0, 175), (8, 0, 0, 375), (-16, 0, 0, 501),
   (-8, 0, 0, 189), (-16, 0, 0, 445), (-8, 0, 0, 254), (-8, 0, 0, 247), (-16, 0, 0, 499), (-16,
   0, 0, 443), (12, 0, 0, 206), (12, 0, 0, 241), (12, 0, 0, 409), (6, 0, 0, 273), (6, 0, 0,
   278), (6, 0, 0, 166), (6, 0, 0, 161), (-4, 0, 0, 309), (4, 0, 0, 238), (-4, 0, 0, 213), (-4,
   0, 0, 157)]

/-- Decoded word sum of tensorChunk29. -/
@[expose] def tensorChunk29 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk29Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk29_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s
      (rawDerivative .zero ((((tensorRoot).drop 777).take 348).drop 195)) =
      eval ρ s tensorChunk29 := by
  refine (eval_eq_of_source_split (rawDerivative .zero) (rawDerivative_append .zero) _ _ _ 89 ρ s
    (tensorChunk30_eval ρ s) (tensorChunk31_eval ρ s)).trans ?_
  unfold tensorChunk30 tensorChunk31 tensorChunk29
  simp only [← i5C2DecodeTensorTable_append]
  exact I5C2EncodedTensor.eval_decode_eq _ _ (by decide +kernel) ρ s

/-- Encoded chunk of tensorChunk25. -/
@[expose] def tensorChunk25CodesPart0 : List I5C2EncodedTensor :=
  [(8, 0, 0, 348), (-16, 0, 0, 340), (4, 0, 0, 212), (-4, 0, 0, 355), (-8, 0, 0, 172), (-4, 0,
   0, 299), (-8, 0, 0, 277), (-8, 0, 0, 165), (6, 0, 4, 17), (6, 0, 5, 17), (2, 0, 4, 21), (-4,
   0, 33, 5), (2, 0, 5, 21), (-4, 0, 41, 5), (-2, 0, 4, 19), (-4, 0, 33, 3), (-2, 0, 5, 19),
   (-4, 0, 41, 3), (4, 0, 36, 5), (4, 0, 44, 5), (4, 0, 37, 5), (4, 0, 45, 5), (4, 0, 36, 3),
   (4, 0, 44, 3), (4, 0, 37, 3), (4, 0, 45, 3), (-4, 5, 4, 5), (-4, 5, 5, 5), (-4, 5, 4, 3),
   (-4, 5, 5, 3), (-8, 5, 1, 4), (-4, 5, 2, 4), (-4, 5, 3, 4), (-12, 5, 0, 12), (-4, 5, 0, 37),
   (4, 5, 0, 21), (8, 5, 0, 28), (-4, 5, 0, 35), (-4, 0, 1, 20), (4, 0, 1, 36), (-2, 0, 2, 20),
   (2, 0, 2, 36), (-2, 0, 3, 20), (2, 0, 3, 36), (-6, 0, 0, 84), (6, 0, 0, 100), (-4, 0, 0,
   228), (-4, 0, 1, 22), (4, 0, 2, 22), (4, 0, 3, 22), (-12, 0, 0, 86), (-8, 0, 0, 401), (-8,
   0, 0, 177), (-10, 0, 0, 342), (-16, 0, 0, 174), (-34, 0, 0, 405), (-30, 0, 0, 181), (-18, 0,
   0, 403), (2, 0, 0, 179), (4, 0, 1, 23), (2, 0, 2, 23), (2, 0, 3, 23), (6, 0, 0, 87), (34, 0,
   0, 465), (-8, 0, 0, 185), (-10, 0, 0, 343), (-16, 0, 0, 175), (-22, 0, 0, 469), (-18, 0, 0,
   189), (-6, 0, 0, 215), (-12, 0, 0, 159), (-18, 0, 0, 467), (2, 0, 0, 187), (-8, 0, 1, 49),
   (-12, 0, 0, 113), (-12, 0, 0, 393), (16, 0, 0, 433), (-12, 0, 0, 457), (16, 0, 0, 497), (16,
   0, 0, 441), (4, 0, 2, 49), (4, 0, 3, 49), (12, 0, 0, 369), (12, 0, 0, 425), (-4, 0, 0, 409),
   (-8, 0, 1, 57), (4, 0, 2, 57), (4, 0, 3, 57), (-12, 0, 0, 121), (12, 0, 0, 377), (12, 0, 0,
   489), (-12, 0, 0, 249), (-16, 0, 0, 473), (6, 0, 0, 270), (4, 0, 0, 305), (4, 0, 0, 417),
   (2, 0, 0, 302), (4, 0, 0, 421), (-8, 0, 0, 245), (-8, 0, 0, 413), (-2, 0, 0, 286), (4, 0, 0,
   222), (-4, 0, 0, 366), (-8, 0, 0, 373), (-8, 0, 0, 429), (4, 0, 0, 350), (-4, 6, 0, 7), (-8,
   0, 9, 7), (12, 0, 0, 79), (16, 0, 0, 505), (8, 0, 17, 7), (8, 0, 10, 7), (8, 0, 25, 7), (8,
   0, 11, 7), (4, 0, 18, 7), (4, 0, 26, 7), (4, 0, 19, 7), (4, 0, 27, 7), (12, 0, 2, 15), (12,
   0, 3, 15), (-16, 0, 1, 63), (-8, 0, 2, 63), (-8, 0, 3, 63), (-24, 0, 0, 127), (-8, 0, 0,
   383), (16, 0, 0, 509), (8, 0, 0, 255), (-12, 0, 0, 207)]

/-- Encoded chunk of tensorChunk25. -/
@[expose] def tensorChunk25CodesPart1 : List I5C2EncodedTensor :=
  [(6, 0, 0, 271), (4, 0, 0, 313), (4, 0, 0, 481), (2, 0, 0, 303), (4, 0, 0, 317), (4, 0, 0,
   485), (-4, 0, 0, 239), (-8, 0, 0, 253), (-8, 0, 0, 477), (-2, 0, 0, 287), (4, 0, 0, 223),
   (-4, 0, 0, 367), (-8, 0, 0, 381), (-8, 0, 0, 493), (4, 0, 0, 351), (-8, 5, 0, 49), (-8, 5,
   1, 6), (-4, 5, 2, 6), (-4, 5, 3, 6), (-12, 5, 0, 14), (-4, 5, 0, 46), (-8, 5, 0, 53), (4, 5,
   0, 30), (-8, 5, 0, 57), (-8, 5, 1, 7), (-4, 5, 2, 7), (-4, 5, 3, 7), (-12, 5, 0, 15), (-4,
   5, 0, 47), (-8, 5, 0, 61), (4, 5, 0, 31), (-12, 0, 0, 142), (-16, 0, 0, 435), (-16, 0, 0,
   499), (-16, 0, 0, 443), (6, 0, 0, 273), (6, 0, 0, 278), (6, 0, 0, 166), (6, 0, 0, 161), (-4,
   0, 0, 213), (-4, 0, 0, 157)]

/-- Compact coefficients of tensorChunk25. -/
@[expose] def tensorChunk25Codes : List I5C2EncodedTensor :=
  tensorChunk25CodesPart0 ++
    tensorChunk25CodesPart1

/-- Decoded word sum of tensorChunk25. -/
@[expose] def tensorChunk25 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk25Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk25_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .zero (((tensorRoot).drop 777).take 348)) = eval ρ s tensorChunk25 := by
  refine (eval_eq_of_source_split (rawDerivative .zero) (rawDerivative_append .zero) _ _ _ 195 ρ s
    (tensorChunk26_eval ρ s) (tensorChunk29_eval ρ s)).trans ?_
  unfold tensorChunk26 tensorChunk29 tensorChunk25
  simp only [← i5C2DecodeTensorTable_append]
  exact I5C2EncodedTensor.eval_decode_eq _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk34. -/
@[expose] def tensorChunk34Codes : List I5C2EncodedTensor :=
  [(8, 0, 0, 245), (4, 0, 0, 213), (24, 0, 0, 405), (8, 0, 0, 214), (24, 0, 0, 181), (8, 0, 0,
   158), (4, 0, 0, 157), (8, 0, 0, 413), (12, 0, 0, 403), (-4, 0, 0, 179), (-4, 0, 0, 307),
   (-2, 0, 0, 275), (-6, 0, 0, 278), (-6, 0, 0, 166), (-2, 0, 0, 163), (-4, 0, 0, 222), (8, 0,
   0, 243), (8, 0, 0, 411), (4, 0, 0, 366), (16, 0, 0, 342), (16, 0, 0, 174), (8, 0, 0, 373),
   (8, 0, 0, 429), (-4, 0, 0, 350), (8, 0, 0, 371), (8, 0, 0, 427), (4, 6, 0, 7), (-8, 0, 1,
   23), (8, 0, 9, 7), (-12, 0, 0, 79), (-18, 0, 0, 87), (-12, 0, 0, 143), (-18, 0, 0, 465),
   (32, 0, 0, 471), (32, 0, 0, 191), (2, 0, 2, 23), (-8, 0, 17, 7), (-8, 0, 10, 7), (2, 0, 3,
   23), (-8, 0, 25, 7), (-8, 0, 11, 7), (-4, 0, 18, 7), (-4, 0, 26, 7), (-4, 0, 19, 7), (-4, 0,
   27, 7), (-12, 0, 2, 15), (-12, 0, 3, 15), (16, 0, 1, 63), (8, 0, 2, 63), (8, 0, 3, 63), (24,
   0, 0, 127), (8, 0, 0, 383), (-8, 0, 0, 343), (-8, 0, 0, 175), (-8, 0, 0, 509), (-8, 0, 0,
   469)]

/-- Decoded word sum of tensorChunk34. -/
@[expose] def tensorChunk34 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk34Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk34_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s
      (rawDerivative .zero (((((tensorRoot).drop 777).drop 348).take 143).take 78)) =
      eval ρ s tensorChunk34 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk35. -/
@[expose] def tensorChunk35Codes : List I5C2EncodedTensor :=
  [(-32, 0, 0, 191), (12, 0, 0, 189), (-8, 0, 0, 509), (-8, 0, 0, 255), (14, 0, 0, 215), (-32,
   0, 0, 471), (20, 0, 0, 159), (-16, 0, 0, 507), (12, 0, 0, 467), (-4, 0, 0, 187), (12, 0, 0,
   207), (12, 0, 0, 249), (-24, 0, 0, 465), (12, 0, 0, 473), (6, 0, 0, 273), (6, 0, 0, 161),
   (20, 0, 0, 469), (-4, 0, 0, 317), (4, 0, 0, 239), (24, 0, 0, 343), (24, 0, 0, 175), (8, 0,
   0, 253), (8, 0, 0, 477), (-4, 0, 0, 315), (-2, 0, 0, 275), (-2, 0, 0, 163), (-4, 0, 0, 223),
   (8, 0, 0, 251), (8, 0, 0, 475), (4, 0, 0, 367), (8, 0, 0, 381), (8, 0, 0, 493), (-4, 0, 0,
   351), (8, 0, 0, 379), (8, 0, 0, 491), (-8, 5, 0, 22), (8, 5, 1, 6), (4, 5, 2, 6), (4, 5, 3,
   6), (12, 5, 0, 14)]

/-- Decoded word sum of tensorChunk35. -/
@[expose] def tensorChunk35 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk35Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk35_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s
      (rawDerivative .zero (((((tensorRoot).drop 777).drop 348).take 143).drop 78)) =
      eval ρ s tensorChunk35 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk33. -/
@[expose] def tensorChunk33Codes : List I5C2EncodedTensor :=
  [(8, 0, 0, 245), (4, 0, 0, 213), (24, 0, 0, 405), (8, 0, 0, 214), (24, 0, 0, 181), (8, 0, 0,
   158), (4, 0, 0, 157), (8, 0, 0, 413), (12, 0, 0, 403), (-4, 0, 0, 179), (-4, 0, 0, 307),
   (-4, 0, 0, 275), (-6, 0, 0, 278), (-6, 0, 0, 166), (-4, 0, 0, 163), (-4, 0, 0, 222), (8, 0,
   0, 243), (8, 0, 0, 411), (4, 0, 0, 366), (16, 0, 0, 342), (16, 0, 0, 174), (8, 0, 0, 373),
   (8, 0, 0, 429), (-4, 0, 0, 350), (8, 0, 0, 371), (8, 0, 0, 427), (4, 6, 0, 7), (-8, 0, 1,
   23), (8, 0, 9, 7), (-12, 0, 0, 79), (-18, 0, 0, 87), (-12, 0, 0, 143), (-42, 0, 0, 465), (2,
   0, 2, 23), (-8, 0, 17, 7), (-8, 0, 10, 7), (2, 0, 3, 23), (-8, 0, 25, 7), (-8, 0, 11, 7),
   (-4, 0, 18, 7), (-4, 0, 26, 7), (-4, 0, 19, 7), (-4, 0, 27, 7), (-12, 0, 2, 15), (-12, 0, 3,
   15), (16, 0, 1, 63), (8, 0, 2, 63), (8, 0, 3, 63), (24, 0, 0, 127), (8, 0, 0, 383), (16, 0,
   0, 343), (16, 0, 0, 175), (-16, 0, 0, 509), (12, 0, 0, 469), (12, 0, 0, 189), (-8, 0, 0,
   255), (14, 0, 0, 215), (20, 0, 0, 159), (-16, 0, 0, 507), (12, 0, 0, 467), (-4, 0, 0, 187),
   (12, 0, 0, 207), (12, 0, 0, 249), (12, 0, 0, 473), (6, 0, 0, 273), (6, 0, 0, 161), (-4, 0,
   0, 317), (4, 0, 0, 239), (8, 0, 0, 253), (8, 0, 0, 477), (-4, 0, 0, 315), (-4, 0, 0, 223),
   (8, 0, 0, 251), (8, 0, 0, 475), (4, 0, 0, 367), (8, 0, 0, 381), (8, 0, 0, 493), (-4, 0, 0,
   351), (8, 0, 0, 379), (8, 0, 0, 491), (-8, 5, 0, 22), (8, 5, 1, 6), (4, 5, 2, 6), (4, 5, 3,
   6), (12, 5, 0, 14)]

/-- Decoded word sum of tensorChunk33. -/
@[expose] def tensorChunk33 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk33Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk33_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s
      (rawDerivative .zero ((((tensorRoot).drop 777).drop 348).take 143)) =
      eval ρ s tensorChunk33 := by
  refine (eval_eq_of_source_split (rawDerivative .zero) (rawDerivative_append .zero) _ _ _ 78 ρ s
    (tensorChunk34_eval ρ s) (tensorChunk35_eval ρ s)).trans ?_
  unfold tensorChunk34 tensorChunk35 tensorChunk33
  simp only [← i5C2DecodeTensorTable_append]
  exact I5C2EncodedTensor.eval_decode_eq _ _ (by decide +kernel) ρ s

end QED.ThreeLoopD.I5C2Cert
