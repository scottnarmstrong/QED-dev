/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertTensor17

/-!
# Tensor arithmetic certificate for the second I5 kernel coefficient

These tables are checked by exact rational arithmetic and weighted
evaluation. The coefficient groups are organized by radial kernels.
-/

public section

open Set

namespace QED.ThreeLoopD.I5C2Cert

open I5C2TensorTerm

/-- Compact coefficients of tensorRootD2D2. -/
@[expose] def tensorRootD2D2Codes : List I5C2EncodedTensor :=
  [(-8, 0, 1, 4), (-4, 0, 2, 4), (-4, 0, 3, 4), (-12, 0, 0, 12), (4, 0, 0, 28), (-4, 0, 0, 44),
   (8, 0, 17, 0), (8, 0, 25, 0), (-8, 0, 10, 0), (-8, 0, 11, 0)]

/-- Decoded word sum of tensorRootD2D2. -/
@[expose] def tensorRootD2D2 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD2D2Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD2D2_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .negOne (tensorRootD2)) = eval ρ s tensorRootD2D2 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD2D2_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD2D2 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

/-- Compact coefficients of tensorRootD2D3. -/
@[expose] def tensorRootD2D3Codes : List I5C2EncodedTensor :=
  [(4, 6, 0, 0), (8, 0, 9, 0), (-12, 0, 0, 9), (-12, 0, 0, 49), (-12, 0, 0, 57), (-8, 0, 17,
   0), (-8, 0, 10, 0), (-8, 0, 25, 0), (-8, 0, 11, 0), (-4, 0, 18, 0), (-4, 0, 26, 0), (-4, 0,
   19, 0), (-4, 0, 27, 0), (-12, 0, 2, 1), (-12, 0, 3, 1), (8, 0, 1, 6), (-4, 0, 1, 4), (4, 0,
   2, 6), (-2, 0, 2, 4), (4, 0, 3, 6), (-2, 0, 3, 4), (12, 0, 0, 14), (-6, 0, 0, 12), (8, 0, 1,
   7), (4, 0, 2, 7), (4, 0, 3, 7), (12, 0, 0, 15), (-4, 0, 0, 30), (2, 0, 0, 28), (-4, 0, 0,
   31), (12, 0, 0, 25), (4, 0, 0, 46), (-2, 0, 0, 44), (2, 0, 0, 19), (4, 0, 0, 35), (-4, 0, 0,
   27), (-4, 0, 0, 43), (4, 0, 0, 47), (-6, 0, 0, 17), (-12, 0, 0, 33), (-2, 0, 0, 21), (4, 0,
   0, 29), (-4, 0, 0, 37), (4, 0, 0, 45), (8, 5, 1, 0), (4, 5, 2, 0), (4, 5, 3, 0), (12, 5, 0,
   1), (-4, 5, 0, 3), (4, 5, 0, 5), (-4, 0, 33, 0), (-4, 0, 12, 0), (-4, 0, 41, 0), (-4, 0, 13,
   0), (-2, 0, 34, 0), (-2, 0, 20, 0), (-2, 0, 42, 0), (-2, 0, 21, 0), (-2, 0, 35, 0), (-2, 0,
   28, 0), (-2, 0, 43, 0), (-2, 0, 29, 0), (-6, 0, 4, 1), (-6, 0, 5, 1), (2, 0, 4, 3), (2, 0,
   5, 3), (-2, 0, 4, 5), (-2, 0, 5, 5), (4, 0, 0, 51), (4, 0, 0, 59), (-4, 0, 0, 53), (-4, 0,
   0, 61)]

/-- Decoded word sum of tensorRootD2D3. -/
@[expose] def tensorRootD2D3 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD2D3Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD2D3_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .posI (tensorRootD2)) = eval ρ s tensorRootD2D3 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD2D3_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD2D3 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

/-- Compact coefficients of tensorRootD2D4. -/
@[expose] def tensorRootD2D4Codes : List I5C2EncodedTensor :=
  [(4, 6, 0, 0), (8, 0, 9, 0), (-12, 0, 0, 9), (-12, 0, 0, 49), (-12, 0, 0, 57), (-8, 0, 17,
   0), (-8, 0, 10, 0), (-8, 0, 25, 0), (-8, 0, 11, 0), (-4, 0, 18, 0), (-4, 0, 26, 0), (-4, 0,
   19, 0), (-4, 0, 27, 0), (-12, 0, 2, 1), (-12, 0, 3, 1), (8, 0, 1, 6), (4, 0, 2, 6), (4, 0,
   3, 6), (12, 0, 0, 14), (8, 0, 1, 7), (-4, 0, 1, 4), (4, 0, 2, 7), (-2, 0, 2, 4), (4, 0, 3,
   7), (-2, 0, 3, 4), (12, 0, 0, 15), (-6, 0, 0, 12), (-4, 0, 0, 30), (-4, 0, 0, 31), (2, 0, 0,
   28), (12, 0, 0, 25), (4, 0, 0, 46), (2, 0, 0, 19), (4, 0, 0, 35), (-4, 0, 0, 27), (-4, 0, 0,
   43), (4, 0, 0, 47), (-2, 0, 0, 44), (-6, 0, 0, 17), (-12, 0, 0, 33), (-2, 0, 0, 21), (4, 0,
   0, 29), (-4, 0, 0, 37), (4, 0, 0, 45), (8, 5, 1, 0), (4, 5, 2, 0), (4, 5, 3, 0), (12, 5, 0,
   1), (-4, 5, 0, 3), (4, 5, 0, 5), (-4, 0, 33, 0), (-4, 0, 12, 0), (-4, 0, 41, 0), (-4, 0, 13,
   0), (-2, 0, 34, 0), (-2, 0, 20, 0), (-2, 0, 42, 0), (-2, 0, 21, 0), (-2, 0, 35, 0), (-2, 0,
   28, 0), (-2, 0, 43, 0), (-2, 0, 29, 0), (-6, 0, 4, 1), (-6, 0, 5, 1), (2, 0, 4, 3), (2, 0,
   5, 3), (-2, 0, 4, 5), (-2, 0, 5, 5), (4, 0, 0, 51), (4, 0, 0, 59), (-4, 0, 0, 61), (-4, 0,
   0, 53)]

/-- Decoded word sum of tensorRootD2D4. -/
@[expose] def tensorRootD2D4 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD2D4Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD2D4_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .negI (tensorRootD2)) = eval ρ s tensorRootD2D4 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD2D4_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD2D4 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

end QED.ThreeLoopD.I5C2Cert
