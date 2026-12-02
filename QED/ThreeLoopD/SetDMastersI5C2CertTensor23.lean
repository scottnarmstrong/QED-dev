/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertTensor22

/-!
# Tensor arithmetic certificate for the second I5 kernel coefficient

These tables are checked by exact rational arithmetic and weighted
evaluation. The coefficient groups are organized by radial kernels.
-/

public section

open Set

namespace QED.ThreeLoopD.I5C2Cert

open I5C2TensorTerm

/-- Compact coefficients of tensorChunk71. -/
@[expose] def tensorChunk71Codes : List I5C2EncodedTensor :=
  [(3, 6, 0, 0), (8, 0, 9, 0), (-12, 0, 0, 9), (-12, 0, 0, 49), (-12, 0, 0, 57), (-8, 0, 17,
   0), (-8, 0, 10, 0), (-8, 0, 25, 0), (-8, 0, 11, 0), (-4, 0, 18, 0), (-4, 0, 26, 0), (-4, 0,
   19, 0), (-4, 0, 27, 0), (-12, 0, 2, 1), (-12, 0, 3, 1), (8, 0, 1, 6), (-4, 0, 1, 4), (4, 0,
   2, 6), (-2, 0, 2, 4), (4, 0, 3, 6), (-2, 0, 3, 4), (12, 0, 0, 14), (-6, 0, 0, 12), (8, 0, 1,
   7), (4, 0, 2, 7), (4, 0, 3, 7), (12, 0, 0, 15), (-2, 0, 0, 30), (6, 0, 0, 28), (-2, 0, 0,
   31), (24, 0, 0, 25), (4, 0, 0, 46), (-2, 0, 0, 44), (8, 0, 0, 35), (-12, 0, 0, 27), (-12, 0,
   0, 43), (4, 0, 0, 47), (10, 0, 0, 19), (-6, 0, 0, 17), (-6, 0, 0, 33), (-2, 0, 0, 21), (4,
   0, 0, 29), (-4, 0, 0, 37), (4, 0, 0, 45), (8, 5, 1, 0), (4, 5, 2, 0), (4, 5, 3, 0), (12, 5,
   0, 1), (-4, 5, 0, 3)]

/-- Decoded word sum of tensorChunk71. -/
@[expose] def tensorChunk71 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk71Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk71_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .negOne ((tensorRootD3).take 237)) = eval ρ s tensorChunk71 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorChunk72. -/
@[expose] def tensorChunk72Codes : List I5C2EncodedTensor :=
  [(4, 5, 0, 5), (1, 6, 0, 0), (-4, 0, 33, 0), (-4, 0, 12, 0), (-4, 0, 41, 0), (-4, 0, 13, 0),
   (-2, 0, 34, 0), (-2, 0, 20, 0), (-2, 0, 42, 0), (-2, 0, 21, 0), (-2, 0, 35, 0), (-2, 0, 28,
   0), (-2, 0, 43, 0), (-2, 0, 29, 0), (-6, 0, 4, 1), (-6, 0, 5, 1), (2, 0, 4, 3), (2, 0, 5,
   3), (-2, 0, 4, 5), (-2, 0, 5, 5), (-6, 0, 0, 33), (-4, 0, 0, 28), (-2, 0, 0, 30), (4, 0, 0,
   51), (-2, 0, 0, 31), (4, 0, 0, 59), (-8, 0, 0, 19), (-4, 0, 0, 53), (-12, 0, 0, 25), (-4, 0,
   0, 35), (8, 0, 0, 27), (8, 0, 0, 43), (-4, 0, 0, 61)]

/-- Decoded word sum of tensorChunk72. -/
@[expose] def tensorChunk72 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk72Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk72_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .negOne ((tensorRootD3).drop 237)) = eval ρ s tensorChunk72 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Compact coefficients of tensorRootD3D2. -/
@[expose] def tensorRootD3D2Codes : List I5C2EncodedTensor :=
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

/-- Decoded word sum of tensorRootD3D2. -/
@[expose] def tensorRootD3D2 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD3D2Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD3D2_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .negOne (tensorRootD3)) = eval ρ s tensorRootD3D2 := by
  refine (eval_eq_of_source_split (rawDerivative .negOne) (rawDerivative_append .negOne)
      _ _ _ 237 ρ s
    (tensorChunk71_eval ρ s) (tensorChunk72_eval ρ s)).trans ?_
  unfold tensorChunk71 tensorChunk72 tensorRootD3D2
  simp only [← i5C2DecodeTensorTable_append]
  exact I5C2EncodedTensor.eval_decode_eq _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD3D2_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD3D2 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

/-- Compact coefficients of tensorRootD3D3. -/
@[expose] def tensorRootD3D3Codes : List I5C2EncodedTensor :=
  [(-4, 0, 1, 6), (2, 0, 1, 4), (-4, 0, 1, 7), (-6, 0, 0, 14), (3, 0, 0, 12), (-6, 0, 0, 15),
   (-2, 0, 2, 6), (1, 0, 2, 4), (-2, 0, 3, 6), (1, 0, 3, 4), (-2, 0, 0, 46), (1, 0, 0, 44), (2,
   0, 0, 30), (-1, 0, 0, 28), (-2, 0, 2, 7), (-2, 0, 3, 7), (-2, 0, 0, 47), (2, 0, 0, 31), (3,
   0, 0, 33), (1, 0, 0, 37), (-1, 0, 0, 35), (2, 0, 33, 0), (2, 0, 12, 0), (2, 0, 41, 0), (2,
   0, 13, 0), (1, 0, 34, 0), (1, 0, 20, 0), (1, 0, 42, 0), (1, 0, 21, 0), (1, 0, 35, 0), (1, 0,
   28, 0), (1, 0, 43, 0), (1, 0, 29, 0), (3, 0, 4, 1), (3, 0, 5, 1), (1, 0, 4, 5), (1, 0, 5,
   5), (-1, 0, 4, 3), (-1, 0, 5, 3), (-6, 0, 0, 49), (-6, 0, 0, 57), (-2, 0, 0, 53), (2, 0, 0,
   51), (-2, 0, 0, 61), (2, 0, 0, 59)]

/-- Decoded word sum of tensorRootD3D3. -/
@[expose] def tensorRootD3D3 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD3D3Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD3D3_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .posI (tensorRootD3)) = eval ρ s tensorRootD3D3 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD3D3_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD3D3 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

end QED.ThreeLoopD.I5C2Cert
