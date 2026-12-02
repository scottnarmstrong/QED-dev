/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertTensor27

/-!
# Tensor arithmetic certificate for the second I5 kernel coefficient

These tables are checked by exact rational arithmetic and weighted
evaluation. The coefficient groups are organized by radial kernels.
-/

public section

open Set

namespace QED.ThreeLoopD.I5C2Cert

open I5C2TensorTerm

/-- Compact coefficients of tensorRootD4D1. -/
@[expose] def tensorRootD4D1Codes : List I5C2EncodedTensor :=
  [(4, 6, 0, 0), (8, 0, 9, 0), (-12, 0, 0, 9), (-12, 0, 0, 49), (-12, 0, 0, 57), (-8, 0, 17,
   0), (-8, 0, 10, 0), (-8, 0, 25, 0), (-8, 0, 11, 0), (-4, 0, 18, 0), (-4, 0, 26, 0), (-4, 0,
   19, 0), (-4, 0, 27, 0), (-12, 0, 2, 1), (-12, 0, 3, 1), (8, 0, 1, 6), (4, 0, 2, 6), (4, 0,
   3, 6), (12, 0, 0, 14), (8, 0, 1, 7), (-4, 0, 1, 4), (4, 0, 2, 7), (-2, 0, 2, 4), (4, 0, 3,
   7), (-2, 0, 3, 4), (12, 0, 0, 15), (-6, 0, 0, 12), (-4, 0, 0, 30), (-4, 0, 0, 31), (2, 0, 0,
   28), (12, 0, 0, 25), (4, 0, 0, 46), (4, 0, 0, 35), (-4, 0, 0, 27), (-4, 0, 0, 43), (4, 0, 0,
   47), (-2, 0, 0, 44), (2, 0, 0, 19), (-6, 0, 0, 17), (-12, 0, 0, 33), (-2, 0, 0, 21), (4, 0,
   0, 29), (-4, 0, 0, 37), (4, 0, 0, 45), (8, 5, 1, 0), (4, 5, 2, 0), (4, 5, 3, 0), (12, 5, 0,
   1), (-4, 5, 0, 3), (4, 5, 0, 5), (-4, 0, 33, 0), (-4, 0, 12, 0), (-4, 0, 41, 0), (-4, 0, 13,
   0), (-2, 0, 34, 0), (-2, 0, 20, 0), (-2, 0, 42, 0), (-2, 0, 21, 0), (-2, 0, 35, 0), (-2, 0,
   28, 0), (-2, 0, 43, 0), (-2, 0, 29, 0), (-6, 0, 4, 1), (-6, 0, 5, 1), (2, 0, 4, 3), (2, 0,
   5, 3), (-2, 0, 4, 5), (-2, 0, 5, 5), (4, 0, 0, 51), (4, 0, 0, 59), (-4, 0, 0, 61), (-4, 0,
   0, 53)]

/-- Decoded word sum of tensorRootD4D1. -/
@[expose] def tensorRootD4D1 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD4D1Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD4D1_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .one (tensorRootD4)) = eval ρ s tensorRootD4D1 := by
  refine (eval_eq_of_source_split (rawDerivative .one) (rawDerivative_append .one) _ _ _ 237 ρ s
    (tensorChunk85_eval ρ s) (tensorChunk86_eval ρ s)).trans ?_
  unfold tensorChunk85 tensorChunk86 tensorRootD4D1
  simp only [← i5C2DecodeTensorTable_append]
  exact I5C2EncodedTensor.eval_decode_eq _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD4D1_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD4D1 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

/-- Compact coefficients of tensorChunk87. -/
@[expose] def tensorChunk87Codes : List I5C2EncodedTensor :=
  [(3, 6, 0, 0), (8, 0, 9, 0), (-12, 0, 0, 9), (-12, 0, 0, 49), (-12, 0, 0, 57), (-8, 0, 17,
   0), (-8, 0, 10, 0), (-8, 0, 25, 0), (-8, 0, 11, 0), (-4, 0, 18, 0), (-4, 0, 26, 0), (-4, 0,
   19, 0), (-4, 0, 27, 0), (-12, 0, 2, 1), (-12, 0, 3, 1), (8, 0, 1, 6), (4, 0, 2, 6), (4, 0,
   3, 6), (12, 0, 0, 14), (8, 0, 1, 7), (-4, 0, 1, 4), (4, 0, 2, 7), (-2, 0, 2, 4), (4, 0, 3,
   7), (-2, 0, 3, 4), (12, 0, 0, 15), (-6, 0, 0, 12), (-2, 0, 0, 30), (-2, 0, 0, 31), (6, 0, 0,
   28), (24, 0, 0, 25), (4, 0, 0, 46), (8, 0, 0, 35), (-12, 0, 0, 27), (-12, 0, 0, 43), (4, 0,
   0, 47), (-2, 0, 0, 44), (10, 0, 0, 19), (-6, 0, 0, 17), (-6, 0, 0, 33), (-2, 0, 0, 21), (4,
   0, 0, 29), (-4, 0, 0, 37), (4, 0, 0, 45), (8, 5, 1, 0), (4, 5, 2, 0), (4, 5, 3, 0), (12, 5,
   0, 1), (-4, 5, 0, 3)]

/-- Decoded word sum of tensorChunk87. -/
@[expose] def tensorChunk87 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk87Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk87_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .negOne ((tensorRootD4).take 237)) = eval ρ s tensorChunk87 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk88. -/
@[expose] def tensorChunk88Codes : List I5C2EncodedTensor :=
  [(4, 5, 0, 5), (1, 6, 0, 0), (-4, 0, 33, 0), (-4, 0, 12, 0), (-4, 0, 41, 0), (-4, 0, 13, 0),
   (-2, 0, 34, 0), (-2, 0, 20, 0), (-2, 0, 42, 0), (-2, 0, 21, 0), (-2, 0, 35, 0), (-2, 0, 28,
   0), (-2, 0, 43, 0), (-2, 0, 29, 0), (-6, 0, 4, 1), (-6, 0, 5, 1), (2, 0, 4, 3), (2, 0, 5,
   3), (-2, 0, 4, 5), (-2, 0, 5, 5), (-6, 0, 0, 33), (-2, 0, 0, 30), (4, 0, 0, 51), (-4, 0, 0,
   28), (-2, 0, 0, 31), (4, 0, 0, 59), (-8, 0, 0, 19), (-4, 0, 0, 61), (-12, 0, 0, 25), (-4, 0,
   0, 35), (8, 0, 0, 27), (8, 0, 0, 43), (-4, 0, 0, 53)]

/-- Decoded word sum of tensorChunk88. -/
@[expose] def tensorChunk88 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk88Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk88_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .negOne ((tensorRootD4).drop 237)) = eval ρ s tensorChunk88 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorRootD4D2. -/
@[expose] def tensorRootD4D2Codes : List I5C2EncodedTensor :=
  [(4, 6, 0, 0), (8, 0, 9, 0), (-12, 0, 0, 9), (-12, 0, 0, 49), (-12, 0, 0, 57), (-8, 0, 17,
   0), (-8, 0, 10, 0), (-8, 0, 25, 0), (-8, 0, 11, 0), (-4, 0, 18, 0), (-4, 0, 26, 0), (-4, 0,
   19, 0), (-4, 0, 27, 0), (-12, 0, 2, 1), (-12, 0, 3, 1), (8, 0, 1, 6), (4, 0, 2, 6), (4, 0,
   3, 6), (12, 0, 0, 14), (8, 0, 1, 7), (-4, 0, 1, 4), (4, 0, 2, 7), (-2, 0, 2, 4), (4, 0, 3,
   7), (-2, 0, 3, 4), (12, 0, 0, 15), (-6, 0, 0, 12), (-4, 0, 0, 30), (-4, 0, 0, 31), (2, 0, 0,
   28), (12, 0, 0, 25), (4, 0, 0, 46), (4, 0, 0, 35), (-4, 0, 0, 27), (-4, 0, 0, 43), (4, 0, 0,
   47), (-2, 0, 0, 44), (2, 0, 0, 19), (-6, 0, 0, 17), (-12, 0, 0, 33), (-2, 0, 0, 21), (4, 0,
   0, 29), (-4, 0, 0, 37), (4, 0, 0, 45), (8, 5, 1, 0), (4, 5, 2, 0), (4, 5, 3, 0), (12, 5, 0,
   1), (-4, 5, 0, 3), (4, 5, 0, 5), (-4, 0, 33, 0), (-4, 0, 12, 0), (-4, 0, 41, 0), (-4, 0, 13,
   0), (-2, 0, 34, 0), (-2, 0, 20, 0), (-2, 0, 42, 0), (-2, 0, 21, 0), (-2, 0, 35, 0), (-2, 0,
   28, 0), (-2, 0, 43, 0), (-2, 0, 29, 0), (-6, 0, 4, 1), (-6, 0, 5, 1), (2, 0, 4, 3), (2, 0,
   5, 3), (-2, 0, 4, 5), (-2, 0, 5, 5), (4, 0, 0, 51), (4, 0, 0, 59), (-4, 0, 0, 61), (-4, 0,
   0, 53)]

/-- Decoded word sum of tensorRootD4D2. -/
@[expose] def tensorRootD4D2 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD4D2Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD4D2_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .negOne (tensorRootD4)) = eval ρ s tensorRootD4D2 := by
  refine (eval_eq_of_source_split (rawDerivative .negOne) (rawDerivative_append .negOne)
      _ _ _ 237 ρ s
    (tensorChunk87_eval ρ s) (tensorChunk88_eval ρ s)).trans ?_
  unfold tensorChunk87 tensorChunk88 tensorRootD4D2
  simp only [← i5C2DecodeTensorTable_append]
  exact I5C2EncodedTensor.eval_decode_eq _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD4D2_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD4D2 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

end QED.ThreeLoopD.I5C2Cert
