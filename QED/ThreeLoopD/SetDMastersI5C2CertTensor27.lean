/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertTensor26

/-!
# Tensor arithmetic certificate for the second I5 kernel coefficient

These tables are checked by exact rational arithmetic and weighted
evaluation. The coefficient groups are organized by radial kernels.
-/

public section

open Set

namespace QED.ThreeLoopD.I5C2Cert

open I5C2TensorTerm

/-- Compact coefficients of tensorChunk84. -/
@[expose] def tensorChunk84Codes : List I5C2EncodedTensor :=
  [(-4, 0, 1, 4), (-2, 0, 2, 4), (-2, 0, 3, 4), (-6, 0, 0, 12), (4, 0, 0, 28), (4, 0, 1, 6),
   (2, 0, 2, 6), (2, 0, 3, 6), (6, 0, 0, 14), (-14, 0, 0, 46), (-18, 0, 0, 30), (4, 0, 1, 7),
   (2, 0, 2, 7), (2, 0, 3, 7), (6, 0, 0, 15), (-14, 0, 0, 47), (-18, 0, 0, 31), (24, 0, 0, 49),
   (24, 0, 0, 57), (8, 0, 0, 21), (4, 0, 0, 53), (-12, 0, 0, 51), (4, 0, 0, 61), (-12, 0, 0,
   59), (-12, 0, 0, 41), (-12, 0, 0, 33), (4, 0, 0, 35), (-8, 0, 0, 29), (-8, 0, 0, 45), (-8,
   5, 0, 5)]

/-- Decoded word sum of tensorChunk84. -/
@[expose] def tensorChunk84 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk84Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk84_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s
      (rawDerivative .zero (((tensorRootD4).drop 319).drop 156)) =
      eval ρ s tensorChunk84 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk82. -/
@[expose] def tensorChunk82Codes : List I5C2EncodedTensor :=
  [(6, 0, 4, 1), (-8, 0, 4, 6), (6, 0, 5, 1), (-8, 0, 5, 6), (-2, 0, 4, 5), (-2, 0, 5, 5), (-4,
   0, 4, 3), (-4, 0, 5, 3), (-4, 0, 33, 0), (-4, 0, 41, 0), (6, 0, 0, 12), (24, 0, 0, 33), (24,
   0, 0, 49), (24, 0, 0, 57), (-6, 0, 2, 4), (-6, 0, 3, 4), (12, 0, 1, 4), (4, 0, 1, 6), (2, 0,
   2, 6), (2, 0, 3, 6), (6, 0, 0, 14), (14, 0, 0, 44), (-22, 0, 0, 46), (8, 0, 0, 37), (-4, 0,
   0, 28), (-18, 0, 0, 30), (-12, 0, 0, 51), (-4, 0, 0, 35), (4, 0, 1, 7), (2, 0, 2, 7), (2, 0,
   3, 7), (6, 0, 0, 15), (-22, 0, 0, 47), (-18, 0, 0, 31), (-12, 0, 0, 59), (8, 0, 0, 21),
   (-12, 0, 0, 41), (-8, 0, 0, 29), (-8, 0, 0, 45), (-8, 5, 0, 5)]

/-- Decoded word sum of tensorChunk82. -/
@[expose] def tensorChunk82 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk82Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk82_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .zero ((tensorRootD4).drop 319)) = eval ρ s tensorChunk82 := by
  refine (eval_eq_of_source_split (rawDerivative .zero) (rawDerivative_append .zero) _ _ _ 156 ρ s
    (tensorChunk83_eval ρ s) (tensorChunk84_eval ρ s)).trans ?_
  unfold tensorChunk83 tensorChunk84 tensorChunk82
  simp only [← i5C2DecodeTensorTable_append]
  exact I5C2EncodedTensor.eval_decode_eq _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorRootD4D0. -/
@[expose] def tensorRootD4D0Codes : List I5C2EncodedTensor :=
  [(8, 0, 17, 0), (8, 0, 10, 0), (8, 0, 25, 0), (8, 0, 11, 0), (4, 0, 2, 6), (4, 0, 3, 6), (4,
   0, 2, 7), (4, 0, 3, 7), (-8, 0, 9, 0), (24, 0, 0, 49), (32, 0, 1, 6), (24, 0, 0, 57), (32,
   0, 1, 7), (2, 6, 0, 0), (36, 0, 0, 14), (8, 0, 1, 4), (36, 0, 0, 15), (6, 0, 0, 12), (-8, 0,
   18, 0), (-8, 0, 26, 0), (-8, 0, 19, 0), (-8, 0, 27, 0), (-2, 0, 2, 4), (-2, 0, 3, 4), (4, 0,
   0, 46), (-16, 0, 0, 30), (4, 0, 0, 47), (-16, 0, 0, 31), (-2, 0, 0, 44), (-4, 0, 0, 28), (6,
   0, 0, 33), (-6, 0, 0, 37), (8, 0, 0, 29), (-6, 0, 0, 35), (4, 0, 0, 27), (8, 0, 0, 45), (4,
   0, 0, 43), (-4, 0, 0, 21), (-2, 0, 0, 19), (-8, 5, 1, 0), (8, 5, 2, 0), (8, 5, 3, 0), (8, 5,
   0, 5), (4, 5, 0, 3), (8, 0, 33, 0), (8, 0, 12, 0), (8, 0, 41, 0), (8, 0, 13, 0), (-2, 0, 34,
   0), (-2, 0, 20, 0), (-2, 0, 42, 0), (-2, 0, 21, 0), (-2, 0, 35, 0), (-2, 0, 28, 0), (-2, 0,
   43, 0), (-2, 0, 29, 0), (6, 0, 4, 1), (6, 0, 5, 1), (-2, 0, 4, 5), (-2, 0, 5, 5), (-4, 0, 4,
   3), (-4, 0, 5, 3), (-12, 0, 0, 51), (-12, 0, 0, 59)]

/-- Decoded word sum of tensorRootD4D0. -/
@[expose] def tensorRootD4D0 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD4D0Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD4D0_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .zero (tensorRootD4)) = eval ρ s tensorRootD4D0 := by
  refine (eval_eq_of_source_split (rawDerivative .zero) (rawDerivative_append .zero) _ _ _ 319 ρ s
    (tensorChunk79_eval ρ s) (tensorChunk82_eval ρ s)).trans ?_
  unfold tensorChunk79 tensorChunk82 tensorRootD4D0
  simp only [← i5C2DecodeTensorTable_append]
  exact I5C2EncodedTensor.eval_decode_eq _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD4D0_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD4D0 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

/-- Compact coefficients of tensorChunk85. -/
@[expose] def tensorChunk85Codes : List I5C2EncodedTensor :=
  [(3, 6, 0, 0), (8, 0, 9, 0), (-12, 0, 0, 9), (-12, 0, 0, 49), (-12, 0, 0, 57), (-8, 0, 17,
   0), (-8, 0, 10, 0), (-8, 0, 25, 0), (-8, 0, 11, 0), (-4, 0, 18, 0), (-4, 0, 26, 0), (-4, 0,
   19, 0), (-4, 0, 27, 0), (-12, 0, 2, 1), (-12, 0, 3, 1), (8, 0, 1, 6), (4, 0, 2, 6), (4, 0,
   3, 6), (12, 0, 0, 14), (8, 0, 1, 7), (-4, 0, 1, 4), (4, 0, 2, 7), (-2, 0, 2, 4), (4, 0, 3,
   7), (-2, 0, 3, 4), (12, 0, 0, 15), (-6, 0, 0, 12), (-2, 0, 0, 30), (-2, 0, 0, 31), (6, 0, 0,
   28), (24, 0, 0, 25), (4, 0, 0, 46), (8, 0, 0, 35), (-12, 0, 0, 27), (-12, 0, 0, 43), (4, 0,
   0, 47), (-2, 0, 0, 44), (10, 0, 0, 19), (-6, 0, 0, 17), (-6, 0, 0, 33), (-2, 0, 0, 21), (4,
   0, 0, 29), (-4, 0, 0, 37), (4, 0, 0, 45), (8, 5, 1, 0), (4, 5, 2, 0), (4, 5, 3, 0), (12, 5,
   0, 1), (-4, 5, 0, 3)]

/-- Decoded word sum of tensorChunk85. -/
@[expose] def tensorChunk85 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk85Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk85_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .one ((tensorRootD4).take 237)) = eval ρ s tensorChunk85 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk86. -/
@[expose] def tensorChunk86Codes : List I5C2EncodedTensor :=
  [(4, 5, 0, 5), (1, 6, 0, 0), (-4, 0, 33, 0), (-4, 0, 12, 0), (-4, 0, 41, 0), (-4, 0, 13, 0),
   (-2, 0, 34, 0), (-2, 0, 20, 0), (-2, 0, 42, 0), (-2, 0, 21, 0), (-2, 0, 35, 0), (-2, 0, 28,
   0), (-2, 0, 43, 0), (-2, 0, 29, 0), (-6, 0, 4, 1), (-6, 0, 5, 1), (2, 0, 4, 3), (2, 0, 5,
   3), (-2, 0, 4, 5), (-2, 0, 5, 5), (-6, 0, 0, 33), (-2, 0, 0, 30), (4, 0, 0, 51), (-4, 0, 0,
   28), (-2, 0, 0, 31), (4, 0, 0, 59), (-8, 0, 0, 19), (-4, 0, 0, 61), (-12, 0, 0, 25), (-4, 0,
   0, 35), (8, 0, 0, 27), (8, 0, 0, 43), (-4, 0, 0, 53)]

/-- Decoded word sum of tensorChunk86. -/
@[expose] def tensorChunk86 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk86Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk86_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .one ((tensorRootD4).drop 237)) = eval ρ s tensorChunk86 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

end QED.ThreeLoopD.I5C2Cert
