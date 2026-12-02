/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertTensor09

/-!
# Tensor arithmetic certificate for the second I5 kernel coefficient

These tables are checked by exact rational arithmetic and weighted
evaluation. The coefficient groups are organized by radial kernels.
-/

public section

open Set

namespace QED.ThreeLoopD.I5C2Cert

open I5C2TensorTerm

/-- Compact coefficients of tensorRootD0D2. -/
@[expose] def tensorRootD0D2Codes : List I5C2EncodedTensor :=
  [(8, 0, 9, 0), (12, 0, 0, 12), (12, 0, 0, 49), (12, 0, 0, 57), (12, 0, 2, 4), (-16, 0, 17,
   0), (12, 0, 3, 4), (-16, 0, 25, 0), (8, 0, 18, 0), (8, 0, 26, 0), (8, 0, 19, 0), (8, 0, 27,
   0), (12, 0, 0, 44), (2, 0, 0, 19), (6, 0, 0, 35), (4, 0, 0, 21), (-8, 0, 0, 29), (12, 0, 0,
   37), (-4, 0, 0, 27), (-4, 0, 0, 43), (-8, 0, 0, 45), (8, 5, 1, 0), (-8, 5, 2, 0), (-8, 5, 3,
   0), (-4, 5, 0, 3), (-8, 5, 0, 5), (-2, 6, 0, 0), (-8, 0, 33, 0), (-8, 0, 12, 0), (-8, 0, 41,
   0), (-8, 0, 13, 0), (8, 0, 34, 0), (8, 0, 20, 0), (8, 0, 42, 0), (8, 0, 21, 0), (8, 0, 35,
   0), (8, 0, 28, 0), (8, 0, 43, 0), (8, 0, 29, 0), (4, 0, 4, 3), (4, 0, 5, 3), (8, 0, 4, 5),
   (8, 0, 5, 5), (4, 0, 0, 53), (4, 0, 0, 61), (-4, 0, 0, 51), (-4, 0, 0, 59)]

/-- Decoded word sum of tensorRootD0D2. -/
@[expose] def tensorRootD0D2 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD0D2Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD0D2_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .negOne (tensorRootD0)) = eval ρ s tensorRootD0D2 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD0D2_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD0D2 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

/-- Compact coefficients of tensorRootD0D3. -/
@[expose] def tensorRootD0D3Codes : List I5C2EncodedTensor :=
  [(12, 0, 2, 1), (12, 0, 3, 1), (12, 0, 0, 49), (-32, 0, 1, 6), (-16, 0, 1, 4), (12, 0, 0,
   57), (-32, 0, 1, 7), (-8, 6, 0, 0), (12, 0, 0, 9), (-36, 0, 0, 14), (-6, 0, 0, 12), (-36, 0,
   0, 15), (20, 0, 18, 0), (20, 0, 26, 0), (20, 0, 19, 0), (20, 0, 27, 0), (16, 0, 0, 30), (8,
   0, 0, 28), (16, 0, 0, 31), (-12, 0, 0, 25), (6, 0, 0, 17), (10, 0, 0, 21), (20, 0, 0, 37),
   (-20, 0, 0, 29), (2, 0, 0, 19), (10, 0, 0, 35), (-20, 0, 0, 45), (10, 0, 0, 44), (-12, 5, 0,
   1), (-20, 5, 2, 0), (-20, 5, 3, 0), (-20, 5, 0, 5), (8, 0, 9, 0), (-6, 0, 4, 1), (-6, 0, 5,
   1), (10, 0, 34, 0), (10, 0, 2, 4), (10, 0, 20, 0), (-8, 0, 17, 0), (-8, 0, 10, 0), (10, 0,
   42, 0), (10, 0, 21, 0), (10, 0, 35, 0), (10, 0, 3, 4), (10, 0, 28, 0), (-8, 0, 25, 0), (-8,
   0, 11, 0), (10, 0, 43, 0), (10, 0, 29, 0), (-16, 0, 33, 0), (-16, 0, 12, 0), (-16, 0, 41,
   0), (-16, 0, 13, 0), (-4, 0, 2, 6), (-4, 0, 3, 6), (-4, 0, 0, 46), (10, 0, 4, 5), (10, 0, 5,
   5), (8, 0, 4, 3), (8, 0, 5, 3), (-4, 0, 2, 7), (-4, 0, 3, 7), (-4, 0, 0, 47), (-4, 0, 0,
   27), (-4, 0, 0, 43), (12, 0, 0, 53), (12, 0, 0, 61), (8, 5, 1, 0), (-4, 5, 0, 3)]

/-- Decoded word sum of tensorRootD0D3. -/
@[expose] def tensorRootD0D3 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD0D3Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD0D3_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .posI (tensorRootD0)) = eval ρ s tensorRootD0D3 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD0D3_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD0D3 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

/-- Compact coefficients of tensorRootD0D4. -/
@[expose] def tensorRootD0D4Codes : List I5C2EncodedTensor :=
  [(12, 0, 2, 1), (12, 0, 3, 1), (12, 0, 0, 49), (-32, 0, 1, 6), (12, 0, 0, 57), (-32, 0, 1,
   7), (-16, 0, 1, 4), (-8, 6, 0, 0), (12, 0, 0, 9), (-36, 0, 0, 14), (-36, 0, 0, 15), (-6, 0,
   0, 12), (20, 0, 18, 0), (20, 0, 26, 0), (20, 0, 19, 0), (20, 0, 27, 0), (16, 0, 0, 30), (16,
   0, 0, 31), (8, 0, 0, 28), (-12, 0, 0, 25), (6, 0, 0, 17), (10, 0, 0, 21), (20, 0, 0, 37),
   (-20, 0, 0, 29), (2, 0, 0, 19), (-20, 0, 0, 45), (10, 0, 0, 35), (10, 0, 0, 44), (-12, 5, 0,
   1), (-20, 5, 2, 0), (-20, 5, 3, 0), (-20, 5, 0, 5), (8, 0, 9, 0), (-6, 0, 4, 1), (-6, 0, 5,
   1), (10, 0, 34, 0), (10, 0, 20, 0), (10, 0, 42, 0), (10, 0, 2, 4), (10, 0, 21, 0), (-8, 0,
   17, 0), (-8, 0, 10, 0), (10, 0, 35, 0), (10, 0, 28, 0), (10, 0, 43, 0), (10, 0, 3, 4), (10,
   0, 29, 0), (-8, 0, 25, 0), (-8, 0, 11, 0), (-4, 0, 2, 6), (-4, 0, 3, 6), (10, 0, 4, 5), (-4,
   0, 0, 46), (10, 0, 5, 5), (-16, 0, 33, 0), (-16, 0, 12, 0), (-16, 0, 41, 0), (-16, 0, 13,
   0), (-4, 0, 2, 7), (-4, 0, 3, 7), (-4, 0, 0, 47), (8, 0, 4, 3), (8, 0, 5, 3), (-4, 0, 0,
   27), (-4, 0, 0, 43), (12, 0, 0, 53), (12, 0, 0, 61), (8, 5, 1, 0), (-4, 5, 0, 3)]

/-- Decoded word sum of tensorRootD0D4. -/
@[expose] def tensorRootD0D4 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD0D4Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD0D4_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .negI (tensorRootD0)) = eval ρ s tensorRootD0D4 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD0D4_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD0D4 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

end QED.ThreeLoopD.I5C2Cert
