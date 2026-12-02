/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertTensor21

/-!
# Tensor arithmetic certificate for the second I5 kernel coefficient

These tables are checked by exact rational arithmetic and weighted
evaluation. The coefficient groups are organized by radial kernels.
-/

public section

open Set

namespace QED.ThreeLoopD.I5C2Cert

open I5C2TensorTerm

/-- Compact coefficients of tensorRootD3D0. -/
@[expose] def tensorRootD3D0Codes : List I5C2EncodedTensor :=
  [(8, 0, 17, 0), (8, 0, 10, 0), (8, 0, 25, 0), (8, 0, 11, 0), (4, 0, 2, 6), (4, 0, 3, 6), (4,
   0, 2, 7), (4, 0, 3, 7), (-8, 0, 9, 0), (24, 0, 0, 49), (32, 0, 1, 6), (24, 0, 0, 57), (32,
   0, 1, 7), (2, 6, 0, 0), (8, 0, 1, 4), (36, 0, 0, 14), (6, 0, 0, 12), (36, 0, 0, 15), (-8, 0,
   18, 0), (-8, 0, 26, 0), (-8, 0, 19, 0), (-8, 0, 27, 0), (-2, 0, 2, 4), (-2, 0, 3, 4), (4, 0,
   0, 46), (-2, 0, 0, 44), (-16, 0, 0, 30), (-4, 0, 0, 28), (4, 0, 0, 47), (-16, 0, 0, 31), (6,
   0, 0, 33), (-6, 0, 0, 37), (8, 0, 0, 29), (-6, 0, 0, 35), (4, 0, 0, 27), (8, 0, 0, 45), (4,
   0, 0, 43), (-4, 0, 0, 21), (-2, 0, 0, 19), (-8, 5, 1, 0), (8, 5, 2, 0), (8, 5, 3, 0), (8, 5,
   0, 5), (4, 5, 0, 3), (8, 0, 33, 0), (8, 0, 12, 0), (8, 0, 41, 0), (8, 0, 13, 0), (-2, 0, 34,
   0), (-2, 0, 20, 0), (-2, 0, 42, 0), (-2, 0, 21, 0), (-2, 0, 35, 0), (-2, 0, 28, 0), (-2, 0,
   43, 0), (-2, 0, 29, 0), (6, 0, 4, 1), (6, 0, 5, 1), (-2, 0, 4, 5), (-2, 0, 5, 5), (-4, 0, 4,
   3), (-4, 0, 5, 3), (-12, 0, 0, 51), (-12, 0, 0, 59)]

/-- Decoded word sum of tensorRootD3D0. -/
@[expose] def tensorRootD3D0 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD3D0Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD3D0_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .zero (tensorRootD3)) = eval ρ s tensorRootD3D0 := by
  refine (eval_eq_of_source_split (rawDerivative .zero) (rawDerivative_append .zero) _ _ _ 318 ρ s
    (tensorChunk63_eval ρ s) (tensorChunk66_eval ρ s)).trans ?_
  unfold tensorChunk63 tensorChunk66 tensorRootD3D0
  simp only [← i5C2DecodeTensorTable_append]
  exact I5C2EncodedTensor.eval_decode_eq _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD3D0_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD3D0 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

/-- Compact coefficients of tensorChunk69. -/
@[expose] def tensorChunk69Codes : List I5C2EncodedTensor :=
  [(3, 6, 0, 0), (8, 0, 9, 0), (-12, 0, 0, 9), (-12, 0, 0, 49), (-12, 0, 0, 57), (-8, 0, 17,
   0), (-8, 0, 10, 0), (-8, 0, 25, 0), (-8, 0, 11, 0), (-4, 0, 18, 0), (-4, 0, 26, 0), (-4, 0,
   19, 0), (-4, 0, 27, 0), (-12, 0, 2, 1), (-12, 0, 3, 1), (8, 0, 1, 6), (-4, 0, 1, 4), (4, 0,
   2, 6), (-2, 0, 2, 4), (4, 0, 3, 6), (-2, 0, 3, 4), (12, 0, 0, 14), (-6, 0, 0, 12), (8, 0, 1,
   7), (4, 0, 2, 7), (4, 0, 3, 7), (12, 0, 0, 15), (-2, 0, 0, 30), (6, 0, 0, 28), (-2, 0, 0,
   31), (24, 0, 0, 25), (4, 0, 0, 46), (-2, 0, 0, 44), (8, 0, 0, 35), (-12, 0, 0, 27), (-12, 0,
   0, 43), (4, 0, 0, 47), (10, 0, 0, 19), (-6, 0, 0, 17), (-6, 0, 0, 33), (-2, 0, 0, 21), (4,
   0, 0, 29), (-4, 0, 0, 37), (4, 0, 0, 45), (8, 5, 1, 0), (4, 5, 2, 0), (4, 5, 3, 0), (12, 5,
   0, 1), (-4, 5, 0, 3)]

/-- Decoded word sum of tensorChunk69. -/
@[expose] def tensorChunk69 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk69Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk69_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .one ((tensorRootD3).take 237)) = eval ρ s tensorChunk69 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk70. -/
@[expose] def tensorChunk70Codes : List I5C2EncodedTensor :=
  [(4, 5, 0, 5), (1, 6, 0, 0), (-4, 0, 33, 0), (-4, 0, 12, 0), (-4, 0, 41, 0), (-4, 0, 13, 0),
   (-2, 0, 34, 0), (-2, 0, 20, 0), (-2, 0, 42, 0), (-2, 0, 21, 0), (-2, 0, 35, 0), (-2, 0, 28,
   0), (-2, 0, 43, 0), (-2, 0, 29, 0), (-6, 0, 4, 1), (-6, 0, 5, 1), (2, 0, 4, 3), (2, 0, 5,
   3), (-2, 0, 4, 5), (-2, 0, 5, 5), (-6, 0, 0, 33), (-4, 0, 0, 28), (-2, 0, 0, 30), (4, 0, 0,
   51), (-2, 0, 0, 31), (4, 0, 0, 59), (-8, 0, 0, 19), (-4, 0, 0, 53), (-12, 0, 0, 25), (-4, 0,
   0, 35), (8, 0, 0, 27), (8, 0, 0, 43), (-4, 0, 0, 61)]

/-- Decoded word sum of tensorChunk70. -/
@[expose] def tensorChunk70 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk70Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk70_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .one ((tensorRootD3).drop 237)) = eval ρ s tensorChunk70 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorRootD3D1. -/
@[expose] def tensorRootD3D1Codes : List I5C2EncodedTensor :=
  [(4, 6, 0, 0), (8, 0, 9, 0), (-12, 0, 0, 9), (-12, 0, 0, 49), (-12, 0, 0, 57), (-8, 0, 17,
   0), (-8, 0, 10, 0), (-8, 0, 25, 0), (-8, 0, 11, 0), (-4, 0, 18, 0), (-4, 0, 26, 0), (-4, 0,
   19, 0), (-4, 0, 27, 0), (-12, 0, 2, 1), (-12, 0, 3, 1), (8, 0, 1, 6), (-4, 0, 1, 4), (4, 0,
   2, 6), (-2, 0, 2, 4), (4, 0, 3, 6), (-2, 0, 3, 4), (12, 0, 0, 14), (-6, 0, 0, 12), (8, 0, 1,
   7), (4, 0, 2, 7), (4, 0, 3, 7), (12, 0, 0, 15), (-4, 0, 0, 30), (2, 0, 0, 28), (-4, 0, 0,
   31), (12, 0, 0, 25), (4, 0, 0, 46), (-2, 0, 0, 44), (4, 0, 0, 35), (-4, 0, 0, 27), (-4, 0,
   0, 43), (4, 0, 0, 47), (2, 0, 0, 19), (-6, 0, 0, 17), (-12, 0, 0, 33), (-2, 0, 0, 21), (4,
   0, 0, 29), (-4, 0, 0, 37), (4, 0, 0, 45), (8, 5, 1, 0), (4, 5, 2, 0), (4, 5, 3, 0), (12, 5,
   0, 1), (-4, 5, 0, 3), (4, 5, 0, 5), (-4, 0, 33, 0), (-4, 0, 12, 0), (-4, 0, 41, 0), (-4, 0,
   13, 0), (-2, 0, 34, 0), (-2, 0, 20, 0), (-2, 0, 42, 0), (-2, 0, 21, 0), (-2, 0, 35, 0), (-2,
   0, 28, 0), (-2, 0, 43, 0), (-2, 0, 29, 0), (-6, 0, 4, 1), (-6, 0, 5, 1), (2, 0, 4, 3), (2,
   0, 5, 3), (-2, 0, 4, 5), (-2, 0, 5, 5), (4, 0, 0, 51), (4, 0, 0, 59), (-4, 0, 0, 53), (-4,
   0, 0, 61)]

/-- Decoded word sum of tensorRootD3D1. -/
@[expose] def tensorRootD3D1 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD3D1Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD3D1_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .one (tensorRootD3)) = eval ρ s tensorRootD3D1 := by
  refine (eval_eq_of_source_split (rawDerivative .one) (rawDerivative_append .one) _ _ _ 237 ρ s
    (tensorChunk69_eval ρ s) (tensorChunk70_eval ρ s)).trans ?_
  unfold tensorChunk69 tensorChunk70 tensorRootD3D1
  simp only [← i5C2DecodeTensorTable_append]
  exact I5C2EncodedTensor.eval_decode_eq _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD3D1_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD3D1 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

end QED.ThreeLoopD.I5C2Cert
