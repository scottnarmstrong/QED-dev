/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertTensor20

/-!
# Tensor arithmetic certificate for the second I5 kernel coefficient

These tables are checked by exact rational arithmetic and weighted
evaluation. The coefficient groups are organized by radial kernels.
-/

public section

open Set

namespace QED.ThreeLoopD.I5C2Cert

open I5C2TensorTerm

/-- Compact coefficients of tensorChunk64. -/
@[expose] def tensorChunk64Codes : List I5C2EncodedTensor :=
  [(8, 0, 17, 0), (8, 0, 10, 0), (8, 0, 25, 0), (8, 0, 11, 0), (2, 0, 2, 6), (2, 0, 3, 6), (2,
   0, 2, 7), (2, 0, 3, 7), (-8, 0, 9, 0), (28, 0, 1, 6), (28, 0, 1, 7), (-4, 0, 1, 4), (30, 0,
   0, 14), (30, 0, 0, 15), (-8, 0, 18, 0), (-8, 0, 26, 0), (-8, 0, 19, 0), (-8, 0, 27, 0), (4,
   0, 2, 4), (4, 0, 3, 4), (14, 0, 0, 46), (-4, 0, 0, 44), (6, 0, 0, 30), (-8, 0, 0, 28), (2,
   0, 0, 47), (6, 0, 0, 31), (36, 0, 0, 41), (6, 0, 0, 38), (10, 0, 0, 37)]

/-- Decoded word sum of tensorChunk64. -/
@[expose] def tensorChunk64 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk64Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk64_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s
      (rawDerivative .zero (((tensorRootD3).take 318).take 133)) =
      eval ρ s tensorChunk64 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk65. -/
@[expose] def tensorChunk65Codes : List I5C2EncodedTensor :=
  [(16, 0, 0, 29), (-4, 0, 0, 30), (12, 0, 0, 46), (-12, 0, 0, 44), (8, 0, 0, 28), (-2, 0, 0,
   35), (-6, 0, 0, 38), (4, 0, 0, 27), (16, 0, 0, 45), (4, 0, 0, 43), (-18, 0, 0, 33), (-24, 0,
   0, 37), (24, 0, 0, 47), (-4, 0, 0, 31), (-24, 0, 0, 41), (-12, 0, 0, 21), (-2, 0, 0, 19),
   (2, 6, 0, 0), (-8, 5, 1, 0), (8, 5, 2, 0), (8, 5, 3, 0), (16, 5, 0, 5), (4, 5, 0, 3), (12,
   0, 33, 0), (8, 0, 12, 0), (12, 0, 41, 0), (8, 0, 13, 0), (-2, 0, 34, 0), (-2, 0, 20, 0),
   (-2, 0, 42, 0), (-2, 0, 21, 0), (-2, 0, 35, 0), (-2, 0, 28, 0), (-2, 0, 43, 0), (-2, 0, 29,
   0), (8, 0, 4, 6), (-2, 0, 4, 4), (8, 0, 5, 6), (-2, 0, 5, 4)]

/-- Decoded word sum of tensorChunk65. -/
@[expose] def tensorChunk65 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk65Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk65_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s
      (rawDerivative .zero (((tensorRootD3).take 318).drop 133)) =
      eval ρ s tensorChunk65 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk63. -/
@[expose] def tensorChunk63Codes : List I5C2EncodedTensor :=
  [(8, 0, 17, 0), (8, 0, 10, 0), (8, 0, 25, 0), (8, 0, 11, 0), (2, 0, 2, 6), (2, 0, 3, 6), (2,
   0, 2, 7), (2, 0, 3, 7), (-8, 0, 9, 0), (28, 0, 1, 6), (28, 0, 1, 7), (2, 6, 0, 0), (-4, 0,
   1, 4), (30, 0, 0, 14), (30, 0, 0, 15), (-8, 0, 18, 0), (-8, 0, 26, 0), (-8, 0, 19, 0), (-8,
   0, 27, 0), (4, 0, 2, 4), (4, 0, 3, 4), (26, 0, 0, 46), (-16, 0, 0, 44), (2, 0, 0, 30), (26,
   0, 0, 47), (2, 0, 0, 31), (12, 0, 0, 41), (-18, 0, 0, 33), (-14, 0, 0, 37), (16, 0, 0, 29),
   (-2, 0, 0, 35), (4, 0, 0, 27), (16, 0, 0, 45), (4, 0, 0, 43), (-12, 0, 0, 21), (-2, 0, 0,
   19), (-8, 5, 1, 0), (8, 5, 2, 0), (8, 5, 3, 0), (16, 5, 0, 5), (4, 5, 0, 3), (12, 0, 33, 0),
   (8, 0, 12, 0), (12, 0, 41, 0), (8, 0, 13, 0), (-2, 0, 34, 0), (-2, 0, 20, 0), (-2, 0, 42,
   0), (-2, 0, 21, 0), (-2, 0, 35, 0), (-2, 0, 28, 0), (-2, 0, 43, 0), (-2, 0, 29, 0), (8, 0,
   4, 6), (-2, 0, 4, 4), (8, 0, 5, 6), (-2, 0, 5, 4)]

/-- Decoded word sum of tensorChunk63. -/
@[expose] def tensorChunk63 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk63Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk63_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .zero ((tensorRootD3).take 318)) = eval ρ s tensorChunk63 := by
  refine (eval_eq_of_source_split (rawDerivative .zero) (rawDerivative_append .zero) _ _ _ 133 ρ s
    (tensorChunk64_eval ρ s) (tensorChunk65_eval ρ s)).trans ?_
  unfold tensorChunk64 tensorChunk65 tensorChunk63
  simp only [← i5C2DecodeTensorTable_append]
  exact I5C2EncodedTensor.eval_decode_eq _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk67. -/
@[expose] def tensorChunk67Codes : List I5C2EncodedTensor :=
  [(6, 0, 4, 1), (-8, 0, 4, 6), (2, 0, 4, 4), (6, 0, 5, 1), (-8, 0, 5, 6), (2, 0, 5, 4), (-2,
   0, 4, 5), (-2, 0, 5, 5), (-4, 0, 4, 3), (-4, 0, 5, 3), (-4, 0, 33, 0), (-4, 0, 41, 0), (12,
   0, 0, 12), (36, 0, 0, 33), (-4, 0, 2, 4), (-4, 0, 3, 4), (16, 0, 1, 4), (14, 0, 0, 44), (-8,
   0, 0, 46), (-4, 0, 0, 53), (8, 0, 0, 37), (-8, 0, 0, 28), (-8, 0, 0, 35), (-8, 0, 0, 47),
   (-4, 0, 0, 61)]

/-- Decoded word sum of tensorChunk67. -/
@[expose] def tensorChunk67 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk67Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk67_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s
      (rawDerivative .zero (((tensorRootD3).drop 318).take 157)) =
      eval ρ s tensorChunk67 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk68. -/
@[expose] def tensorChunk68Codes : List I5C2EncodedTensor :=
  [(-4, 0, 1, 4), (-2, 0, 2, 4), (-2, 0, 3, 4), (-6, 0, 0, 12), (4, 0, 0, 28), (4, 0, 1, 6),
   (2, 0, 2, 6), (2, 0, 3, 6), (6, 0, 0, 14), (-14, 0, 0, 46), (-18, 0, 0, 30), (4, 0, 1, 7),
   (2, 0, 2, 7), (2, 0, 3, 7), (6, 0, 0, 15), (-14, 0, 0, 47), (-18, 0, 0, 31), (24, 0, 0, 49),
   (24, 0, 0, 57), (8, 0, 0, 21), (4, 0, 0, 53), (-12, 0, 0, 51), (4, 0, 0, 61), (-12, 0, 0,
   59), (-12, 0, 0, 41), (-12, 0, 0, 33), (-8, 0, 0, 29), (4, 0, 0, 35), (-8, 0, 0, 45), (-8,
   5, 0, 5)]

/-- Decoded word sum of tensorChunk68. -/
@[expose] def tensorChunk68 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk68Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk68_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s
      (rawDerivative .zero (((tensorRootD3).drop 318).drop 157)) =
      eval ρ s tensorChunk68 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk66. -/
@[expose] def tensorChunk66Codes : List I5C2EncodedTensor :=
  [(6, 0, 4, 1), (-8, 0, 4, 6), (2, 0, 4, 4), (6, 0, 5, 1), (-8, 0, 5, 6), (2, 0, 5, 4), (-2,
   0, 4, 5), (-2, 0, 5, 5), (-4, 0, 4, 3), (-4, 0, 5, 3), (-4, 0, 33, 0), (-4, 0, 41, 0), (6,
   0, 0, 12), (24, 0, 0, 33), (24, 0, 0, 49), (24, 0, 0, 57), (-6, 0, 2, 4), (-6, 0, 3, 4),
   (12, 0, 1, 4), (4, 0, 1, 6), (2, 0, 2, 6), (2, 0, 3, 6), (6, 0, 0, 14), (14, 0, 0, 44),
   (-22, 0, 0, 46), (8, 0, 0, 37), (-4, 0, 0, 28), (-18, 0, 0, 30), (-12, 0, 0, 51), (-4, 0, 0,
   35), (4, 0, 1, 7), (2, 0, 2, 7), (2, 0, 3, 7), (6, 0, 0, 15), (-22, 0, 0, 47), (-18, 0, 0,
   31), (-12, 0, 0, 59), (8, 0, 0, 21), (-12, 0, 0, 41), (-8, 0, 0, 29), (-8, 0, 0, 45), (-8,
   5, 0, 5)]

/-- Decoded word sum of tensorChunk66. -/
@[expose] def tensorChunk66 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk66Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk66_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .zero ((tensorRootD3).drop 318)) = eval ρ s tensorChunk66 := by
  refine (eval_eq_of_source_split (rawDerivative .zero) (rawDerivative_append .zero) _ _ _ 157 ρ s
    (tensorChunk67_eval ρ s) (tensorChunk68_eval ρ s)).trans ?_
  unfold tensorChunk67 tensorChunk68 tensorChunk66
  simp only [← i5C2DecodeTensorTable_append]
  exact I5C2EncodedTensor.eval_decode_eq _ _ (by decide +kernel) ρ s

end QED.ThreeLoopD.I5C2Cert
