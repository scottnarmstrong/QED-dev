/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertTensor08

/-!
# Tensor arithmetic certificate for the second I5 kernel coefficient

These tables are checked by exact rational arithmetic and weighted
evaluation. The coefficient groups are organized by radial kernels.
-/

public section

open Set

namespace QED.ThreeLoopD.I5C2Cert

open I5C2TensorTerm

/-- Compact coefficients of tensorChunk39. -/
@[expose] def tensorChunk39Codes : List I5C2EncodedTensor :=
  [(-8, 0, 17, 0), (-8, 0, 10, 0), (-8, 0, 25, 0), (-8, 0, 11, 0), (-24, 0, 2, 4), (-24, 0, 3,
   4), (4, 0, 2, 6), (4, 0, 3, 6), (4, 0, 2, 7), (4, 0, 3, 7), (-4, 0, 0, 49), (-24, 0, 0, 52),
   (24, 0, 0, 12), (-16, 0, 1, 6), (48, 0, 1, 4), (-4, 0, 0, 57), (-24, 0, 0, 60), (-16, 0, 1,
   7), (-12, 0, 0, 14), (-12, 0, 0, 15), (-8, 0, 18, 0), (-8, 0, 26, 0), (-8, 0, 19, 0), (-8,
   0, 27, 0), (16, 0, 0, 30), (-8, 0, 0, 28), (16, 0, 0, 31), (-20, 0, 0, 46), (-8, 0, 0, 41),
   (-20, 0, 0, 47), (-12, 0, 0, 22), (-12, 0, 0, 20), (8, 0, 0, 36), (12, 0, 0, 21), (12, 0, 0,
   44), (-4, 0, 0, 37), (-8, 0, 0, 29), (-4, 0, 0, 35), (-8, 0, 0, 45), (-12, 0, 0, 23), (8, 5,
   0, 4), (8, 5, 2, 0), (8, 5, 3, 0), (-8, 5, 0, 5), (-64, 0, 33, 0), (-24, 0, 12, 0), (-64, 0,
   41, 0), (-24, 0, 13, 0), (-16, 0, 4, 4), (-16, 0, 5, 4), (-16, 0, 4, 5), (-16, 0, 5, 5)]

/-- Decoded word sum of tensorChunk39. -/
@[expose] def tensorChunk39 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk39Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk39_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .zero ((tensorRootD0).take 218)) = eval ρ s tensorChunk39 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk40. -/
@[expose] def tensorChunk40Codes : List I5C2EncodedTensor :=
  [(-12, 0, 4, 3), (-8, 0, 4, 5), (-12, 0, 5, 3), (-8, 0, 5, 5), (16, 0, 4, 4), (16, 0, 5, 4),
   (-36, 0, 0, 12), (-12, 0, 0, 36), (8, 0, 0, 52), (4, 0, 0, 49), (8, 0, 0, 60), (4, 0, 0,
   57), (-4, 0, 2, 4), (-4, 0, 3, 4), (-8, 0, 0, 38), (-32, 0, 1, 4), (16, 0, 1, 6), (-4, 0, 2,
   6), (-4, 0, 3, 6), (12, 0, 0, 14), (-32, 0, 0, 44), (36, 0, 0, 46), (8, 0, 0, 53), (-24, 0,
   0, 37), (8, 0, 0, 28), (-8, 0, 0, 39), (16, 0, 1, 7), (-4, 0, 2, 7), (-4, 0, 3, 7), (12, 0,
   0, 15), (36, 0, 0, 47), (8, 0, 0, 61), (-8, 0, 33, 0), (-8, 0, 41, 0), (72, 0, 36, 0), (72,
   0, 44, 0), (72, 0, 37, 0), (72, 0, 45, 0), (-24, 5, 4, 0), (-24, 5, 5, 0), (8, 0, 0, 20),
   (4, 0, 0, 22), (4, 0, 0, 23), (-16, 0, 0, 21), (24, 0, 0, 51), (24, 0, 0, 59), (-32, 0, 0,
   54), (-32, 0, 0, 62), (-32, 0, 0, 55), (8, 0, 0, 41), (16, 0, 0, 29), (16, 0, 0, 45), (-32,
   0, 0, 63), (16, 5, 0, 6), (16, 5, 0, 5), (16, 5, 0, 7), (-8, 0, 0, 35)]

/-- Decoded word sum of tensorChunk40. -/
@[expose] def tensorChunk40 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk40Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk40_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .zero ((tensorRootD0).drop 218)) = eval ρ s tensorChunk40 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorRootD0D0. -/
@[expose] def tensorRootD0D0Codes : List I5C2EncodedTensor :=
  [(-8, 0, 17, 0), (-8, 0, 10, 0), (-8, 0, 25, 0), (-8, 0, 11, 0), (-28, 0, 2, 4), (-28, 0, 3,
   4), (-16, 0, 0, 52), (-12, 0, 0, 12), (16, 0, 1, 4), (-16, 0, 0, 60), (-8, 0, 18, 0), (-8,
   0, 26, 0), (-8, 0, 19, 0), (-8, 0, 27, 0), (16, 0, 0, 30), (16, 0, 0, 31), (16, 0, 0, 46),
   (16, 0, 0, 47), (-8, 0, 0, 22), (-4, 0, 0, 20), (-8, 0, 0, 38), (-4, 0, 0, 36), (-4, 0, 0,
   21), (-20, 0, 0, 44), (-28, 0, 0, 37), (8, 0, 0, 29), (-12, 0, 0, 35), (8, 0, 0, 45), (-8,
   0, 0, 23), (-8, 0, 0, 39), (8, 5, 0, 4), (8, 5, 2, 0), (8, 5, 3, 0), (8, 5, 0, 5), (-72, 0,
   33, 0), (-24, 0, 12, 0), (-72, 0, 41, 0), (-24, 0, 13, 0), (-24, 0, 4, 5), (-24, 0, 5, 5),
   (-12, 0, 4, 3), (-12, 0, 5, 3), (8, 0, 0, 53), (8, 0, 0, 61), (72, 0, 36, 0), (72, 0, 44,
   0), (72, 0, 37, 0), (72, 0, 45, 0), (-24, 5, 4, 0), (-24, 5, 5, 0), (24, 0, 0, 51), (24, 0,
   0, 59), (-32, 0, 0, 54), (-32, 0, 0, 62), (-32, 0, 0, 55), (-32, 0, 0, 63), (16, 5, 0, 6),
   (16, 5, 0, 7)]

/-- Decoded word sum of tensorRootD0D0. -/
@[expose] def tensorRootD0D0 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD0D0Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD0D0_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .zero (tensorRootD0)) = eval ρ s tensorRootD0D0 := by
  refine (eval_eq_of_source_split (rawDerivative .zero) (rawDerivative_append .zero) _ _ _ 218 ρ s
    (tensorChunk39_eval ρ s) (tensorChunk40_eval ρ s)).trans ?_
  unfold tensorChunk39 tensorChunk40 tensorRootD0D0
  simp only [← i5C2DecodeTensorTable_append]
  exact I5C2EncodedTensor.eval_decode_eq _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD0D0_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD0D0 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

/-- Compact coefficients of tensorRootD0D1. -/
@[expose] def tensorRootD0D1Codes : List I5C2EncodedTensor :=
  [(8, 0, 9, 0), (12, 0, 0, 12), (12, 0, 0, 49), (12, 0, 0, 57), (12, 0, 2, 4), (-16, 0, 17,
   0), (12, 0, 3, 4), (-16, 0, 25, 0), (8, 0, 18, 0), (8, 0, 26, 0), (8, 0, 19, 0), (8, 0, 27,
   0), (12, 0, 0, 44), (2, 0, 0, 19), (6, 0, 0, 35), (4, 0, 0, 21), (-8, 0, 0, 29), (12, 0, 0,
   37), (-4, 0, 0, 27), (-4, 0, 0, 43), (-8, 0, 0, 45), (8, 5, 1, 0), (-8, 5, 2, 0), (-8, 5, 3,
   0), (-4, 5, 0, 3), (-8, 5, 0, 5), (-2, 6, 0, 0), (-8, 0, 33, 0), (-8, 0, 12, 0), (-8, 0, 41,
   0), (-8, 0, 13, 0), (8, 0, 34, 0), (8, 0, 20, 0), (8, 0, 42, 0), (8, 0, 21, 0), (8, 0, 35,
   0), (8, 0, 28, 0), (8, 0, 43, 0), (8, 0, 29, 0), (4, 0, 4, 3), (4, 0, 5, 3), (8, 0, 4, 5),
   (8, 0, 5, 5), (4, 0, 0, 53), (4, 0, 0, 61), (-4, 0, 0, 51), (-4, 0, 0, 59)]

/-- Decoded word sum of tensorRootD0D1. -/
@[expose] def tensorRootD0D1 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD0D1Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD0D1_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .one (tensorRootD0)) = eval ρ s tensorRootD0D1 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD0D1_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD0D1 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

end QED.ThreeLoopD.I5C2Cert
