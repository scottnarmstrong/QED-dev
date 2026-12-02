/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertTensor16

/-!
# Tensor arithmetic certificate for the second I5 kernel coefficient

These tables are checked by exact rational arithmetic and weighted
evaluation. The coefficient groups are organized by radial kernels.
-/

public section

open Set

namespace QED.ThreeLoopD.I5C2Cert

open I5C2TensorTerm

/-- Compact coefficients of tensorChunk55. -/
@[expose] def tensorChunk55Codes : List I5C2EncodedTensor :=
  [(2, 6, 0, 0), (12, 0, 0, 12), (16, 0, 0, 52), (16, 0, 0, 60), (12, 0, 2, 4), (12, 0, 3, 4),
   (4, 0, 0, 30), (-8, 0, 0, 28), (4, 0, 0, 31), (-4, 0, 0, 44), (-2, 0, 0, 19), (4, 0, 0, 20),
   (-2, 0, 0, 35), (4, 0, 0, 36), (4, 0, 0, 27), (4, 0, 0, 43), (-4, 0, 0, 21), (8, 0, 0, 29),
   (4, 0, 0, 37), (8, 0, 0, 45), (-8, 5, 0, 4), (4, 5, 0, 3), (8, 5, 0, 5), (4, 50, 0, 0), (4,
   0, 4, 3), (4, 0, 5, 3), (8, 0, 4, 5), (8, 0, 5, 5), (-4, 0, 0, 51), (-4, 0, 0, 59), (-2, 0,
   0, 22), (-2, 0, 0, 23)]

/-- Decoded word sum of tensorChunk55. -/
@[expose] def tensorChunk55 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk55Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk55_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .zero ((tensorRootD2).take 118)) = eval ρ s tensorChunk55 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk56. -/
@[expose] def tensorChunk56Codes : List I5C2EncodedTensor :=
  [(-12, 0, 0, 49), (32, 0, 0, 54), (-12, 0, 0, 53), (-20, 0, 0, 30), (-16, 0, 0, 51), (32, 0,
   0, 62), (-12, 0, 0, 57), (32, 0, 0, 55), (-12, 0, 0, 61), (-20, 0, 0, 31), (-16, 0, 0, 59),
   (10, 0, 0, 22), (4, 0, 0, 21), (8, 0, 0, 38), (4, 0, 0, 37), (-8, 0, 0, 29), (4, 0, 0, 35),
   (-16, 0, 0, 46), (-8, 0, 0, 45), (32, 0, 0, 63), (10, 0, 0, 23), (8, 0, 0, 39), (-16, 0, 0,
   47), (-16, 5, 0, 6), (-8, 5, 0, 5), (-16, 5, 0, 7), (8, 0, 0, 44), (-72, 0, 36, 0), (-72, 0,
   44, 0), (-72, 0, 37, 0), (-72, 0, 45, 0), (40, 0, 12, 0), (40, 0, 13, 0), (-16, 0, 20, 0),
   (-16, 0, 28, 0), (-16, 0, 21, 0), (-16, 0, 29, 0), (88, 0, 33, 0), (88, 0, 41, 0), (-8, 0,
   9, 0), (16, 0, 17, 0), (16, 0, 25, 0), (-16, 0, 34, 0), (-16, 0, 42, 0), (-16, 0, 35, 0),
   (-16, 0, 43, 0), (16, 0, 10, 0), (16, 0, 11, 0), (-4, 50, 0, 0), (-8, 5, 1, 0), (24, 5, 4,
   0), (24, 5, 5, 0)]

/-- Decoded word sum of tensorChunk56. -/
@[expose] def tensorChunk56 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk56Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk56_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .zero ((tensorRootD2).drop 118)) = eval ρ s tensorChunk56 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorRootD2D0. -/
@[expose] def tensorRootD2D0Codes : List I5C2EncodedTensor :=
  [(2, 6, 0, 0), (-8, 0, 9, 0), (12, 0, 0, 12), (-12, 0, 0, 49), (16, 0, 0, 52), (-12, 0, 0,
   57), (16, 0, 0, 60), (12, 0, 2, 4), (16, 0, 17, 0), (16, 0, 10, 0), (12, 0, 3, 4), (16, 0,
   25, 0), (16, 0, 11, 0), (-16, 0, 0, 30), (-8, 0, 0, 28), (-16, 0, 0, 31), (-16, 0, 0, 46),
   (4, 0, 0, 44), (-2, 0, 0, 19), (4, 0, 0, 20), (2, 0, 0, 35), (4, 0, 0, 36), (4, 0, 0, 27),
   (4, 0, 0, 43), (-16, 0, 0, 47), (8, 0, 0, 37), (-8, 5, 0, 4), (-8, 5, 1, 0), (4, 5, 0, 3),
   (88, 0, 33, 0), (40, 0, 12, 0), (88, 0, 41, 0), (40, 0, 13, 0), (-16, 0, 34, 0), (-16, 0,
   20, 0), (-16, 0, 42, 0), (-16, 0, 21, 0), (-16, 0, 35, 0), (-16, 0, 28, 0), (-16, 0, 43, 0),
   (-16, 0, 29, 0), (4, 0, 4, 3), (4, 0, 5, 3), (8, 0, 4, 5), (8, 0, 5, 5), (-20, 0, 0, 51),
   (-20, 0, 0, 59), (8, 0, 0, 22), (8, 0, 0, 23), (32, 0, 0, 54), (-12, 0, 0, 53), (32, 0, 0,
   62), (32, 0, 0, 55), (-12, 0, 0, 61), (8, 0, 0, 38), (32, 0, 0, 63), (8, 0, 0, 39), (-16, 5,
   0, 6), (-16, 5, 0, 7), (-72, 0, 36, 0), (-72, 0, 44, 0), (-72, 0, 37, 0), (-72, 0, 45, 0),
   (24, 5, 4, 0), (24, 5, 5, 0)]

/-- Decoded word sum of tensorRootD2D0. -/
@[expose] def tensorRootD2D0 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD2D0Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD2D0_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .zero (tensorRootD2)) = eval ρ s tensorRootD2D0 := by
  refine (eval_eq_of_source_split (rawDerivative .zero) (rawDerivative_append .zero) _ _ _ 118 ρ s
    (tensorChunk55_eval ρ s) (tensorChunk56_eval ρ s)).trans ?_
  unfold tensorChunk55 tensorChunk56 tensorRootD2D0
  simp only [← i5C2DecodeTensorTable_append]
  exact I5C2EncodedTensor.eval_decode_eq _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD2D0_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD2D0 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

/-- Compact coefficients of tensorRootD2D1. -/
@[expose] def tensorRootD2D1Codes : List I5C2EncodedTensor :=
  [(-8, 0, 1, 4), (-4, 0, 2, 4), (-4, 0, 3, 4), (-12, 0, 0, 12), (4, 0, 0, 28), (-4, 0, 0, 44),
   (8, 0, 17, 0), (8, 0, 25, 0), (-8, 0, 10, 0), (-8, 0, 11, 0)]

/-- Decoded word sum of tensorRootD2D1. -/
@[expose] def tensorRootD2D1 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD2D1Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD2D1_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .one (tensorRootD2)) = eval ρ s tensorRootD2D1 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD2D1_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD2D1 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

end QED.ThreeLoopD.I5C2Cert
