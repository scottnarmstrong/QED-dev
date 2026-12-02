/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertTensor04

/-!
# Tensor arithmetic certificate for the second I5 kernel coefficient

These tables are checked by exact rational arithmetic and weighted
evaluation. The coefficient groups are organized by radial kernels.
-/

public section

open Set

namespace QED.ThreeLoopD.I5C2Cert

open I5C2TensorTerm

/-- Compact coefficients of tensorChunk19. -/
@[expose] def tensorChunk19Codes : List I5C2EncodedTensor :=
  [(-2, 0, 2, 36), (-2, 0, 3, 36), (-12, 0, 0, 100), (-10, 0, 0, 420), (-8, 0, 0, 308), (-8, 0,
   0, 372), (4, 0, 0, 356), (-4, 0, 0, 428), (8, 0, 0, 421), (12, 0, 0, 300), (4, 0, 0, 228),
   (-8, 0, 0, 284), (-6, 0, 0, 484), (-4, 0, 1, 36), (-8, 0, 0, 380), (-4, 0, 0, 492), (8, 0,
   0, 485), (4, 0, 0, 172), (-4, 0, 0, 236), (-4, 0, 0, 364), (6, 0, 4, 12), (-4, 0, 33, 4),
   (6, 0, 5, 12), (-4, 0, 41, 4), (2, 0, 4, 44), (-4, 0, 33, 5), (2, 0, 5, 44), (-4, 0, 41, 5),
   (-2, 0, 4, 28), (-2, 0, 5, 28), (4, 0, 36, 5), (4, 0, 44, 5), (4, 0, 37, 5), (4, 0, 45, 5),
   (-8, 5, 4, 4), (-8, 5, 5, 4)]

/-- Decoded word sum of tensorChunk19. -/
@[expose] def tensorChunk19 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk19Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk19_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s
      (rawDerivative .zero (((((tensorRoot).take 777).drop 361).take 258).take 107)) =
      eval ρ s tensorChunk19 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk20. -/
@[expose] def tensorChunk20Codes : List I5C2EncodedTensor :=
  [(-4, 5, 4, 5), (8, 5, 4, 4), (-4, 5, 5, 5), (8, 5, 5, 4), (-4, 5, 0, 44), (2, 0, 0, 356),
   (18, 0, 0, 268), (6, 0, 0, 340), (-12, 0, 0, 284), (8, 0, 33, 4), (8, 0, 12, 4), (8, 0, 41,
   4), (8, 0, 13, 4), (4, 0, 34, 4), (4, 0, 20, 4), (4, 0, 42, 4), (4, 0, 21, 4), (4, 0, 35,
   4), (4, 0, 28, 4), (4, 0, 43, 4), (4, 0, 29, 4), (12, 0, 4, 12), (12, 0, 5, 12), (2, 0, 4,
   44), (2, 0, 5, 44), (-8, 0, 4, 28), (-8, 0, 5, 28), (-8, 0, 4, 20), (-8, 0, 5, 20), (-8, 0,
   1, 52), (-4, 0, 2, 52), (-4, 0, 3, 52), (-12, 0, 0, 116), (-4, 0, 0, 372), (4, 0, 0, 244),
   (-8, 0, 1, 60), (-4, 0, 2, 60), (-4, 0, 3, 60), (-12, 0, 0, 124), (-4, 0, 0, 380), (4, 0, 0,
   252), (-8, 0, 33, 6), (-8, 0, 12, 6), (-8, 0, 41, 6), (-8, 0, 13, 6), (-4, 0, 34, 6), (-4,
   0, 20, 6), (-4, 0, 42, 6), (-4, 0, 21, 6), (-4, 0, 35, 6), (-4, 0, 28, 6), (-4, 0, 43, 6),
   (-4, 0, 29, 6), (-12, 0, 4, 14), (-12, 0, 5, 14), (-4, 0, 4, 46), (-4, 0, 5, 46), (14, 0, 4,
   21), (14, 0, 5, 21), (4, 0, 4, 30), (4, 0, 5, 30), (-8, 0, 33, 7), (-8, 0, 12, 7), (-8, 0,
   41, 7), (-8, 0, 13, 7), (-4, 0, 34, 7), (-4, 0, 20, 7), (-4, 0, 42, 7), (-4, 0, 21, 7), (-4,
   0, 35, 7), (-4, 0, 28, 7), (-4, 0, 43, 7), (-4, 0, 29, 7), (-12, 0, 4, 15), (-12, 0, 5, 15),
   (-4, 0, 4, 47), (-4, 0, 5, 47), (4, 0, 4, 31), (4, 0, 5, 31), (4, 0, 4, 37), (4, 0, 5, 37),
   (-8, 0, 4, 29), (-8, 0, 5, 29)]

/-- Decoded word sum of tensorChunk20. -/
@[expose] def tensorChunk20 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk20Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk20_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s
      (rawDerivative .zero (((((tensorRoot).take 777).drop 361).take 258).drop 107)) =
      eval ρ s tensorChunk20 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk18. -/
@[expose] def tensorChunk18Codes : List I5C2EncodedTensor :=
  [(-2, 0, 2, 36), (-4, 0, 2, 52), (-2, 0, 3, 36), (-4, 0, 3, 52), (-12, 0, 0, 116), (-12, 0,
   0, 100), (-10, 0, 0, 420), (-8, 0, 0, 308), (-12, 0, 0, 372), (6, 0, 0, 356), (-4, 0, 0,
   428), (8, 0, 0, 421), (12, 0, 0, 300), (4, 0, 0, 244), (4, 0, 0, 228), (-20, 0, 0, 284),
   (-6, 0, 0, 484), (-8, 0, 1, 60), (-4, 0, 1, 36), (-4, 0, 2, 60), (-4, 0, 3, 60), (-12, 0, 0,
   124), (-12, 0, 0, 380), (-4, 0, 0, 492), (8, 0, 0, 485), (4, 0, 0, 252), (18, 0, 0, 268),
   (4, 0, 0, 172), (-4, 0, 0, 236), (-4, 0, 0, 364), (18, 0, 4, 12), (4, 0, 33, 4), (18, 0, 5,
   12), (4, 0, 41, 4), (4, 0, 4, 44), (-4, 0, 33, 5), (4, 0, 5, 44), (-4, 0, 41, 5), (-10, 0,
   4, 28), (-10, 0, 5, 28), (4, 0, 36, 5), (4, 0, 44, 5), (4, 0, 37, 5), (4, 0, 45, 5), (-4, 5,
   4, 5), (-4, 5, 5, 5), (-4, 5, 0, 44), (6, 0, 0, 340), (8, 0, 12, 4), (8, 0, 13, 4), (4, 0,
   34, 4), (4, 0, 20, 4), (4, 0, 42, 4), (4, 0, 21, 4), (4, 0, 35, 4), (4, 0, 28, 4), (4, 0,
   43, 4), (4, 0, 29, 4), (-8, 0, 4, 20), (-8, 0, 5, 20), (-8, 0, 1, 52), (-8, 0, 33, 6), (-8,
   0, 12, 6), (-8, 0, 41, 6), (-8, 0, 13, 6), (-4, 0, 34, 6), (-4, 0, 20, 6), (-4, 0, 42, 6),
   (-4, 0, 21, 6), (-4, 0, 35, 6), (-4, 0, 28, 6), (-4, 0, 43, 6), (-4, 0, 29, 6), (-12, 0, 4,
   14), (-12, 0, 5, 14), (-4, 0, 4, 46), (-4, 0, 5, 46), (14, 0, 4, 21), (14, 0, 5, 21), (4, 0,
   4, 30), (4, 0, 5, 30), (-8, 0, 33, 7), (-8, 0, 12, 7), (-8, 0, 41, 7), (-8, 0, 13, 7), (-4,
   0, 34, 7), (-4, 0, 20, 7), (-4, 0, 42, 7), (-4, 0, 21, 7), (-4, 0, 35, 7), (-4, 0, 28, 7),
   (-4, 0, 43, 7), (-4, 0, 29, 7), (-12, 0, 4, 15), (-12, 0, 5, 15), (-4, 0, 4, 47), (-4, 0, 5,
   47), (4, 0, 4, 31), (4, 0, 5, 31), (4, 0, 4, 37), (4, 0, 5, 37), (-8, 0, 4, 29), (-8, 0, 5,
   29)]

/-- Decoded word sum of tensorChunk18. -/
@[expose] def tensorChunk18 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk18Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk18_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s
      (rawDerivative .zero ((((tensorRoot).take 777).drop 361).take 258)) =
      eval ρ s tensorChunk18 := by
  refine (eval_eq_of_source_split (rawDerivative .zero) (rawDerivative_append .zero) _ _ _ 107 ρ s
    (tensorChunk19_eval ρ s) (tensorChunk20_eval ρ s)).trans ?_
  unfold tensorChunk19 tensorChunk20 tensorChunk18
  simp only [← i5C2DecodeTensorTable_append]
  exact I5C2EncodedTensor.eval_decode_eq _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk22. -/
@[expose] def tensorChunk22Codes : List I5C2EncodedTensor :=
  [(2, 0, 4, 19), (-16, 0, 4, 21), (4, 0, 4, 29), (2, 0, 5, 19), (-16, 0, 5, 21), (4, 0, 5,
   29), (4, 0, 4, 35), (4, 0, 5, 35), (8, 0, 4, 20), (8, 0, 5, 20), (-4, 0, 4, 27), (-4, 0, 5,
   27), (-4, 0, 4, 45), (-4, 0, 5, 45), (-4, 0, 4, 43), (-4, 0, 5, 43), (-4, 6, 0, 4), (12, 0,
   1, 20), (-8, 0, 9, 4), (12, 0, 0, 76), (6, 0, 0, 84), (12, 0, 0, 396), (16, 0, 0, 188), (12,
   0, 0, 460), (-4, 0, 2, 20), (8, 0, 17, 4), (8, 0, 10, 4), (-4, 0, 3, 20), (8, 0, 25, 4), (8,
   0, 11, 4), (4, 0, 18, 4), (4, 0, 26, 4), (4, 0, 19, 4), (4, 0, 27, 4), (12, 0, 2, 12), (12,
   0, 3, 12), (-4, 0, 1, 52), (-8, 0, 1, 38), (-2, 0, 2, 52), (-2, 0, 3, 52), (-4, 0, 2, 38),
   (-4, 0, 3, 38), (-6, 0, 0, 116), (-12, 0, 0, 102), (-18, 0, 0, 270), (4, 0, 0, 342), (2, 0,
   0, 340), (2, 0, 0, 372), (-4, 0, 0, 358), (8, 0, 0, 172), (4, 0, 0, 174), (-6, 0, 0, 302),
   (6, 0, 0, 277), (6, 0, 0, 165), (8, 0, 0, 181), (4, 0, 0, 428), (-2, 0, 0, 212), (6, 0, 0,
   244), (4, 0, 0, 230), (-4, 0, 0, 156), (6, 0, 0, 286), (-4, 0, 0, 412), (-4, 0, 1, 60), (8,
   0, 0, 279), (-8, 0, 1, 39), (8, 0, 0, 167), (-2, 0, 2, 60), (-2, 0, 3, 60), (4, 0, 2, 39),
   (4, 0, 3, 39)]

/-- Decoded word sum of tensorChunk22. -/
@[expose] def tensorChunk22 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk22Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk22_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s
      (rawDerivative .zero (((((tensorRoot).take 777).drop 361).drop 258).take 87)) =
      eval ρ s tensorChunk22 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk23. -/
@[expose] def tensorChunk23Codes : List I5C2EncodedTensor :=
  [(4, 0, 2, 20), (-8, 0, 2, 39), (4, 0, 3, 20), (-8, 0, 3, 39), (6, 0, 0, 84), (-6, 0, 0,
   124), (-12, 0, 0, 103), (-8, 0, 0, 279), (12, 0, 0, 140), (-8, 0, 0, 167), (-18, 0, 0, 271),
   (-6, 0, 0, 273), (-6, 0, 0, 161), (4, 0, 0, 343), (-6, 0, 0, 340), (2, 0, 0, 380), (-16, 0,
   0, 188), (-4, 0, 0, 359), (4, 0, 0, 172), (4, 0, 0, 175), (-6, 0, 0, 303), (-2, 0, 0, 165),
   (8, 0, 0, 189), (4, 0, 0, 492), (-6, 0, 0, 212), (6, 0, 0, 252), (4, 0, 0, 231), (-4, 0, 0,
   156), (6, 0, 0, 287), (4, 0, 0, 275), (2, 0, 0, 163), (-4, 0, 0, 476), (-12, 0, 0, 204),
   (-2, 0, 0, 149), (6, 0, 0, 293), (-4, 0, 0, 229), (4, 0, 0, 213), (4, 0, 0, 157), (-4, 0, 0,
   285), (6, 0, 0, 291), (8, 0, 0, 220), (-4, 0, 0, 227), (-4, 0, 0, 283), (-4, 0, 0, 357), (4,
   0, 0, 341), (-4, 0, 0, 301), (4, 0, 0, 173)]

/-- Decoded word sum of tensorChunk23. -/
@[expose] def tensorChunk23 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk23Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk23_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s
      (rawDerivative .zero (((((tensorRoot).take 777).drop 361).drop 258).drop 87)) =
      eval ρ s tensorChunk23 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk21. -/
@[expose] def tensorChunk21Codes : List I5C2EncodedTensor :=
  [(2, 0, 4, 19), (-16, 0, 4, 21), (4, 0, 4, 29), (2, 0, 5, 19), (-16, 0, 5, 21), (4, 0, 5,
   29), (4, 0, 4, 35), (4, 0, 5, 35), (8, 0, 4, 20), (8, 0, 5, 20), (-4, 0, 4, 27), (-4, 0, 5,
   27), (-4, 0, 4, 45), (-4, 0, 5, 45), (-4, 0, 4, 43), (-4, 0, 5, 43), (-4, 6, 0, 4), (12, 0,
   1, 20), (-8, 0, 9, 4), (12, 0, 0, 76), (12, 0, 0, 84), (-6, 0, 0, 273), (12, 0, 0, 140),
   (-6, 0, 0, 161), (12, 0, 0, 396), (12, 0, 0, 460), (8, 0, 17, 4), (8, 0, 10, 4), (8, 0, 25,
   4), (8, 0, 11, 4), (4, 0, 18, 4), (4, 0, 26, 4), (4, 0, 19, 4), (4, 0, 27, 4), (12, 0, 2,
   12), (12, 0, 3, 12), (-4, 0, 1, 52), (-8, 0, 1, 38), (-2, 0, 2, 52), (-2, 0, 3, 52), (-4, 0,
   2, 38), (-4, 0, 3, 38), (-6, 0, 0, 116), (-12, 0, 0, 102), (-18, 0, 0, 270), (4, 0, 0, 342),
   (-4, 0, 0, 340), (2, 0, 0, 372), (-4, 0, 0, 358), (12, 0, 0, 172), (4, 0, 0, 174), (-6, 0,
   0, 302), (6, 0, 0, 277), (4, 0, 0, 165), (8, 0, 0, 181), (4, 0, 0, 428), (-8, 0, 0, 212),
   (6, 0, 0, 244), (4, 0, 0, 230), (-8, 0, 0, 156), (6, 0, 0, 286), (4, 0, 0, 275), (2, 0, 0,
   163), (-4, 0, 0, 412), (-4, 0, 1, 60), (-8, 0, 1, 39), (-2, 0, 2, 60), (-2, 0, 3, 60), (-4,
   0, 2, 39), (-4, 0, 3, 39), (-6, 0, 0, 124), (-12, 0, 0, 103), (-18, 0, 0, 271), (4, 0, 0,
   343), (2, 0, 0, 380), (-4, 0, 0, 359), (4, 0, 0, 175), (-6, 0, 0, 303), (8, 0, 0, 189), (4,
   0, 0, 492), (6, 0, 0, 252), (4, 0, 0, 231), (6, 0, 0, 287), (-4, 0, 0, 476), (-12, 0, 0,
   204), (-2, 0, 0, 149), (6, 0, 0, 293), (-4, 0, 0, 229), (4, 0, 0, 213), (4, 0, 0, 157), (-4,
   0, 0, 285), (6, 0, 0, 291), (8, 0, 0, 220), (-4, 0, 0, 227), (-4, 0, 0, 283), (-4, 0, 0,
   357), (4, 0, 0, 341), (-4, 0, 0, 301), (4, 0, 0, 173)]

/-- Decoded word sum of tensorChunk21. -/
@[expose] def tensorChunk21 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk21Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk21_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s
      (rawDerivative .zero ((((tensorRoot).take 777).drop 361).drop 258)) =
      eval ρ s tensorChunk21 := by
  refine (eval_eq_of_source_split (rawDerivative .zero) (rawDerivative_append .zero) _ _ _ 87 ρ s
    (tensorChunk22_eval ρ s) (tensorChunk23_eval ρ s)).trans ?_
  unfold tensorChunk22 tensorChunk23 tensorChunk21
  simp only [← i5C2DecodeTensorTable_append]
  exact I5C2EncodedTensor.eval_decode_eq _ _ (by decide +kernel) ρ s

end QED.ThreeLoopD.I5C2Cert
