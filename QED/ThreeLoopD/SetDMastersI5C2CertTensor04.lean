/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertTensor03

/-!
# Tensor arithmetic certificate for the second I5 kernel coefficient

These tables are checked by exact rational arithmetic and weighted
evaluation. The coefficient groups are organized by radial kernels.
-/

public section

open Set

namespace QED.ThreeLoopD.I5C2Cert

open I5C2TensorTerm

/-- Compact coefficients of tensorChunk13. -/
@[expose] def tensorChunk13Codes : List I5C2EncodedTensor :=
  [(8, 0, 3, 52), (8, 0, 3, 60), (6, 0, 0, 372), (-10, 0, 0, 380), (-8, 0, 0, 444), (-2, 0, 0,
   244), (-2, 0, 0, 252), (12, 0, 0, 332), (6, 0, 0, 396), (8, 0, 2, 60), (-8, 0, 0, 508), (6,
   0, 0, 460), (-42, 0, 0, 268), (-12, 0, 0, 172), (-8, 0, 0, 300), (4, 0, 0, 156), (8, 0, 0,
   284), (8, 0, 0, 220), (8, 0, 0, 348), (4, 0, 0, 149), (10, 0, 0, 277), (8, 0, 0, 165), (-8,
   0, 0, 213), (16, 0, 0, 340), (-8, 0, 0, 157), (8, 0, 0, 293), (-8, 0, 0, 229)]

/-- Decoded word sum of tensorChunk13. -/
@[expose] def tensorChunk13 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk13Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk13_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s
      (rawDerivative .zero (((((tensorRoot).take 777).take 361).take 151).drop 89)) =
      eval ρ s tensorChunk13 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk11. -/
@[expose] def tensorChunk11Codes : List I5C2EncodedTensor :=
  [(-8, 0, 17, 4), (-8, 0, 10, 4), (-8, 0, 25, 4), (-8, 0, 11, 4), (6, 0, 2, 52), (6, 0, 3,
   52), (6, 0, 2, 60), (6, 0, 3, 60), (8, 0, 9, 4), (-12, 0, 1, 52), (-12, 0, 1, 60), (2, 6, 0,
   4), (-6, 0, 0, 116), (-6, 0, 0, 124), (8, 0, 18, 4), (8, 0, 26, 4), (8, 0, 19, 4), (8, 0,
   27, 4), (-2, 0, 0, 372), (-10, 0, 0, 244), (-2, 0, 0, 380), (-10, 0, 0, 252), (12, 0, 0,
   332), (-42, 0, 0, 268), (-12, 0, 0, 172), (-8, 0, 0, 300), (4, 0, 0, 156), (8, 0, 0, 284),
   (8, 0, 0, 220), (8, 0, 0, 348), (4, 0, 0, 149), (10, 0, 0, 277), (8, 0, 0, 165), (-8, 0, 0,
   213), (16, 0, 0, 340), (-8, 0, 0, 157), (8, 0, 0, 293), (-8, 0, 0, 229)]

/-- Decoded word sum of tensorChunk11. -/
@[expose] def tensorChunk11 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk11Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk11_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s
      (rawDerivative .zero ((((tensorRoot).take 777).take 361).take 151)) =
      eval ρ s tensorChunk11 := by
  refine (eval_eq_of_source_split (rawDerivative .zero) (rawDerivative_append .zero) _ _ _ 89 ρ s
    (tensorChunk12_eval ρ s) (tensorChunk13_eval ρ s)).trans ?_
  unfold tensorChunk12 tensorChunk13 tensorChunk11
  simp only [← i5C2DecodeTensorTable_append]
  exact I5C2EncodedTensor.eval_decode_eq _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk15. -/
@[expose] def tensorChunk15Codes : List I5C2EncodedTensor :=
  [(-16, 0, 0, 348), (8, 0, 0, 284), (8, 0, 0, 300), (-8, 0, 0, 285), (-16, 0, 0, 220), (8, 0,
   0, 221), (-4, 6, 0, 4), (8, 0, 0, 365), (8, 0, 0, 237), (8, 0, 0, 349), (-4, 0, 0, 340),
   (12, 0, 0, 268), (-8, 0, 0, 173), (8, 0, 0, 172), (-8, 0, 0, 341), (-8, 0, 0, 301), (-8, 0,
   0, 357), (8, 5, 1, 4), (-8, 5, 2, 4), (-8, 5, 3, 4), (-8, 5, 0, 28), (-8, 5, 0, 21), (-8, 5,
   0, 37), (8, 5, 0, 29), (8, 5, 0, 45), (4, 50, 0, 5), (2, 6, 0, 5), (12, 0, 33, 4), (8, 0,
   12, 4), (12, 0, 41, 4), (8, 0, 13, 4), (12, 0, 4, 12), (12, 0, 5, 12), (-2, 0, 34, 4), (-2,
   0, 20, 4), (-2, 0, 42, 4), (-2, 0, 21, 4), (-2, 0, 35, 4), (-2, 0, 28, 4), (-2, 0, 43, 4),
   (-2, 0, 29, 4)]

/-- Decoded word sum of tensorChunk15. -/
@[expose] def tensorChunk15 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk15Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk15_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s
      (rawDerivative .zero (((((tensorRoot).take 777).take 361).drop 151).take 120)) =
      eval ρ s tensorChunk15 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk16. -/
@[expose] def tensorChunk16Codes : List I5C2EncodedTensor :=
  [(4, 0, 34, 4), (4, 0, 20, 4), (4, 0, 42, 4), (4, 0, 21, 4), (4, 0, 35, 4), (4, 0, 28, 4),
   (4, 0, 43, 4), (4, 0, 29, 4), (-16, 0, 33, 4), (-16, 0, 12, 4), (-16, 0, 41, 4), (-16, 0,
   13, 4), (-24, 0, 4, 12), (-24, 0, 5, 12), (2, 0, 4, 44), (2, 0, 5, 44), (10, 0, 4, 28), (10,
   0, 5, 28), (6, 0, 4, 21), (6, 0, 5, 21), (4, 0, 4, 37), (4, 0, 5, 37), (-4, 0, 4, 29), (-4,
   0, 5, 29), (-4, 0, 4, 45), (-4, 0, 5, 45), (12, 0, 0, 100), (36, 0, 0, 268), (10, 0, 0,
   420), (6, 0, 0, 484), (6, 0, 2, 36), (6, 0, 3, 36), (8, 0, 0, 308)]

/-- Decoded word sum of tensorChunk16. -/
@[expose] def tensorChunk16 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk16Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk16_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s
      (rawDerivative .zero (((((tensorRoot).take 777).take 361).drop 151).drop 120)) =
      eval ρ s tensorChunk16 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk14. -/
@[expose] def tensorChunk14Codes : List I5C2EncodedTensor :=
  [(-16, 0, 0, 348), (8, 0, 0, 284), (8, 0, 0, 300), (-8, 0, 0, 285), (-16, 0, 0, 220), (8, 0,
   0, 221), (-4, 6, 0, 4), (8, 0, 0, 365), (8, 0, 0, 237), (8, 0, 0, 349), (-4, 0, 0, 340),
   (48, 0, 0, 268), (-8, 0, 0, 173), (8, 0, 0, 172), (-8, 0, 0, 341), (-8, 0, 0, 301), (-8, 0,
   0, 357), (8, 5, 1, 4), (-8, 5, 2, 4), (-8, 5, 3, 4), (-8, 5, 0, 28), (-8, 5, 0, 21), (-8, 5,
   0, 37), (8, 5, 0, 29), (8, 5, 0, 45), (4, 50, 0, 5), (2, 6, 0, 5), (-4, 0, 33, 4), (-8, 0,
   12, 4), (-4, 0, 41, 4), (-8, 0, 13, 4), (-12, 0, 4, 12), (-12, 0, 5, 12), (2, 0, 34, 4), (2,
   0, 20, 4), (2, 0, 42, 4), (2, 0, 21, 4), (2, 0, 35, 4), (2, 0, 28, 4), (2, 0, 43, 4), (2, 0,
   29, 4), (2, 0, 4, 44), (2, 0, 5, 44), (10, 0, 4, 28), (10, 0, 5, 28), (6, 0, 4, 21), (6, 0,
   5, 21), (4, 0, 4, 37), (4, 0, 5, 37), (-4, 0, 4, 29), (-4, 0, 5, 29), (-4, 0, 4, 45), (-4,
   0, 5, 45), (12, 0, 0, 100), (10, 0, 0, 420), (6, 0, 0, 484), (6, 0, 2, 36), (6, 0, 3, 36),
   (8, 0, 0, 308)]

/-- Decoded word sum of tensorChunk14. -/
@[expose] def tensorChunk14 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk14Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk14_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s
      (rawDerivative .zero ((((tensorRoot).take 777).take 361).drop 151)) =
      eval ρ s tensorChunk14 := by
  refine (eval_eq_of_source_split (rawDerivative .zero) (rawDerivative_append .zero) _ _ _ 120 ρ s
    (tensorChunk15_eval ρ s) (tensorChunk16_eval ρ s)).trans ?_
  unfold tensorChunk15 tensorChunk16 tensorChunk14
  simp only [← i5C2DecodeTensorTable_append]
  exact I5C2EncodedTensor.eval_decode_eq _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk10. -/
@[expose] def tensorChunk10Codes : List I5C2EncodedTensor :=
  [(-8, 0, 17, 4), (-8, 0, 10, 4), (-8, 0, 25, 4), (-8, 0, 11, 4), (6, 0, 2, 52), (6, 0, 3,
   52), (6, 0, 2, 60), (6, 0, 3, 60), (8, 0, 9, 4), (-12, 0, 1, 52), (-12, 0, 1, 60), (-2, 6,
   0, 4), (-6, 0, 0, 116), (-6, 0, 0, 124), (8, 0, 18, 4), (8, 0, 26, 4), (8, 0, 19, 4), (8, 0,
   27, 4), (-2, 0, 0, 372), (-10, 0, 0, 244), (-2, 0, 0, 380), (-10, 0, 0, 252), (12, 0, 0,
   332), (6, 0, 0, 268), (8, 0, 0, 308), (-4, 0, 0, 172), (4, 0, 0, 156), (16, 0, 0, 284), (-8,
   0, 0, 220), (-8, 0, 0, 348), (4, 0, 0, 149), (10, 0, 0, 277), (8, 0, 0, 165), (-8, 0, 0,
   213), (12, 0, 0, 340), (-8, 0, 0, 157), (8, 0, 0, 293), (-8, 0, 0, 229), (-8, 0, 0, 285),
   (8, 0, 0, 221), (8, 0, 0, 365), (8, 0, 0, 237), (8, 0, 0, 349), (-8, 0, 0, 173), (-8, 0, 0,
   341), (-8, 0, 0, 301), (-8, 0, 0, 357), (8, 5, 1, 4), (-8, 5, 2, 4), (-8, 5, 3, 4), (-8, 5,
   0, 28), (-8, 5, 0, 21), (-8, 5, 0, 37), (8, 5, 0, 29), (8, 5, 0, 45), (4, 50, 0, 5), (2, 6,
   0, 5), (-4, 0, 33, 4), (-8, 0, 12, 4), (-4, 0, 41, 4), (-8, 0, 13, 4), (-12, 0, 4, 12),
   (-12, 0, 5, 12), (2, 0, 34, 4), (2, 0, 20, 4), (2, 0, 42, 4), (2, 0, 21, 4), (2, 0, 35, 4),
   (2, 0, 28, 4), (2, 0, 43, 4), (2, 0, 29, 4), (2, 0, 4, 44), (2, 0, 5, 44), (10, 0, 4, 28),
   (10, 0, 5, 28), (6, 0, 4, 21), (6, 0, 5, 21), (4, 0, 4, 37), (4, 0, 5, 37), (-4, 0, 4, 29),
   (-4, 0, 5, 29), (-4, 0, 4, 45), (-4, 0, 5, 45), (12, 0, 0, 100), (10, 0, 0, 420), (6, 0, 0,
   484), (6, 0, 2, 36), (6, 0, 3, 36)]

/-- Decoded word sum of tensorChunk10. -/
@[expose] def tensorChunk10 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk10Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk10_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .zero (((tensorRoot).take 777).take 361)) = eval ρ s tensorChunk10 := by
  refine (eval_eq_of_source_split (rawDerivative .zero) (rawDerivative_append .zero) _ _ _ 151 ρ s
    (tensorChunk11_eval ρ s) (tensorChunk14_eval ρ s)).trans ?_
  unfold tensorChunk11 tensorChunk14 tensorChunk10
  simp only [← i5C2DecodeTensorTable_append]
  exact I5C2EncodedTensor.eval_decode_eq _ _ (by decide +kernel) ρ s

end QED.ThreeLoopD.I5C2Cert
