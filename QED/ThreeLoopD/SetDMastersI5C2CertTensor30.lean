/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertTensor29

/-!
# Tensor arithmetic certificate for the second I5 kernel coefficient

These tables are checked by exact rational arithmetic and weighted
evaluation. The coefficient groups are organized by radial kernels.
-/

public section

open Set

namespace QED.ThreeLoopD.I5C2Cert

open I5C2TensorTerm

/-- Compact coefficients of tensorRootD4D6. -/
@[expose] def tensorRootD4D6Codes : List I5C2EncodedTensor :=
  []

/-- Decoded word sum of tensorRootD4D6. -/
@[expose] def tensorRootD4D6 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD4D6Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD4D6_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .quadNeg (tensorRootD4)) = eval ρ s tensorRootD4D6 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD4D6_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD4D6 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

/-- Vanishing of the tensor expression by its derivatives and base. -/
theorem tensorRootD4_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD4 = 0 := by
  apply eval_eq_zero_of_buckets hs ρ _ (by decide +kernel) (by decide +kernel)
  intro a _ x hx
  cases a with
  | zero =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD4D0_eval]
    exact tensorRootD4D0_zero ρ hx
  | one =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD4D1_eval]
    exact tensorRootD4D1_zero ρ hx
  | negOne =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD4D2_eval]
    exact tensorRootD4D2_zero ρ hx
  | posI =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD4D3_eval]
    exact tensorRootD4D3_zero ρ hx
  | negI =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD4D4_eval]
    exact tensorRootD4D4_zero ρ hx
  | quadPos =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD4D5_eval]
    exact tensorRootD4D5_zero ρ hx
  | quadNeg =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD4D6_eval]
    exact tensorRootD4D6_zero ρ hx

/-- Compact coefficients of tensorRootD5. -/
@[expose] def tensorRootD5Codes : List I5C2EncodedTensor :=
  []

/-- Decoded word sum of tensorRootD5. -/
@[expose] def tensorRootD5 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD5Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD5_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .quadPos (tensorRoot)) = eval ρ s tensorRootD5 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD5_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD5 = 0 := by
  exact eval_eq_zero_of_certificate (n := 3) (by decide +kernel) ρ hs

/-- Compact coefficients of tensorRootD6. -/
@[expose] def tensorRootD6Codes : List I5C2EncodedTensor :=
  []

/-- Decoded word sum of tensorRootD6. -/
@[expose] def tensorRootD6 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD6Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD6_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .quadNeg (tensorRoot)) = eval ρ s tensorRootD6 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

end QED.ThreeLoopD.I5C2Cert
