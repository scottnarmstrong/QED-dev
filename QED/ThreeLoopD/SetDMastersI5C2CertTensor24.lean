/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertTensor23

/-!
# Tensor arithmetic certificate for the second I5 kernel coefficient

These tables are checked by exact rational arithmetic and weighted
evaluation. The coefficient groups are organized by radial kernels.
-/

public section

open Set

namespace QED.ThreeLoopD.I5C2Cert

open I5C2TensorTerm

/-- Compact coefficients of tensorRootD3D4. -/
@[expose] def tensorRootD3D4Codes : List I5C2EncodedTensor :=
  [(-4, 0, 1, 6), (-4, 0, 1, 7), (2, 0, 1, 4), (-6, 0, 0, 14), (-6, 0, 0, 15), (3, 0, 0, 12),
   (-2, 0, 2, 6), (-2, 0, 3, 6), (-2, 0, 0, 46), (2, 0, 0, 30), (-2, 0, 2, 7), (1, 0, 2, 4),
   (-2, 0, 3, 7), (1, 0, 3, 4), (-2, 0, 0, 47), (1, 0, 0, 44), (2, 0, 0, 31), (-1, 0, 0, 28),
   (3, 0, 0, 33), (1, 0, 0, 37), (-1, 0, 0, 35), (2, 0, 33, 0), (2, 0, 12, 0), (2, 0, 41, 0),
   (2, 0, 13, 0), (1, 0, 34, 0), (1, 0, 20, 0), (1, 0, 42, 0), (1, 0, 21, 0), (1, 0, 35, 0),
   (1, 0, 28, 0), (1, 0, 43, 0), (1, 0, 29, 0), (3, 0, 4, 1), (3, 0, 5, 1), (1, 0, 4, 5), (1,
   0, 5, 5), (-1, 0, 4, 3), (-1, 0, 5, 3), (-6, 0, 0, 49), (-6, 0, 0, 57), (-2, 0, 0, 53), (2,
   0, 0, 51), (-2, 0, 0, 61), (2, 0, 0, 59)]

/-- Decoded word sum of tensorRootD3D4. -/
@[expose] def tensorRootD3D4 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD3D4Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD3D4_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .negI (tensorRootD3)) = eval ρ s tensorRootD3D4 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD3D4_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD3D4 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

/-- Compact coefficients of tensorRootD3D5. -/
@[expose] def tensorRootD3D5Codes : List I5C2EncodedTensor :=
  []

/-- Decoded word sum of tensorRootD3D5. -/
@[expose] def tensorRootD3D5 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD3D5Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD3D5_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .quadPos (tensorRootD3)) = eval ρ s tensorRootD3D5 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD3D5_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD3D5 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

/-- Compact coefficients of tensorRootD3D6. -/
@[expose] def tensorRootD3D6Codes : List I5C2EncodedTensor :=
  []

/-- Decoded word sum of tensorRootD3D6. -/
@[expose] def tensorRootD3D6 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD3D6Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD3D6_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .quadNeg (tensorRootD3)) = eval ρ s tensorRootD3D6 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD3D6_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD3D6 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

end QED.ThreeLoopD.I5C2Cert
