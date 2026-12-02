/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertTensor14

/-!
# Tensor arithmetic certificate for the second I5 kernel coefficient

These tables are checked by exact rational arithmetic and weighted
evaluation. The coefficient groups are organized by radial kernels.
-/

public section

open Set

namespace QED.ThreeLoopD.I5C2Cert

open I5C2TensorTerm

/-- Compact coefficients of tensorRootD1D5. -/
@[expose] def tensorRootD1D5Codes : List I5C2EncodedTensor :=
  []

/-- Decoded word sum of tensorRootD1D5. -/
@[expose] def tensorRootD1D5 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD1D5Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD1D5_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .quadPos (tensorRootD1)) = eval ρ s tensorRootD1D5 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD1D5_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD1D5 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

/-- Compact coefficients of tensorRootD1D6. -/
@[expose] def tensorRootD1D6Codes : List I5C2EncodedTensor :=
  []

/-- Decoded word sum of tensorRootD1D6. -/
@[expose] def tensorRootD1D6 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD1D6Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD1D6_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .quadNeg (tensorRootD1)) = eval ρ s tensorRootD1D6 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD1D6_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD1D6 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

/-- Vanishing of the tensor expression by its derivatives and base. -/
theorem tensorRootD1_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD1 = 0 := by
  apply eval_eq_zero_of_buckets hs ρ _ (by decide +kernel) (by decide +kernel)
  intro a _ x hx
  cases a with
  | zero =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD1D0_eval]
    exact tensorRootD1D0_zero ρ hx
  | one =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD1D1_eval]
    exact tensorRootD1D1_zero ρ hx
  | negOne =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD1D2_eval]
    exact tensorRootD1D2_zero ρ hx
  | posI =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD1D3_eval]
    exact tensorRootD1D3_zero ρ hx
  | negI =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD1D4_eval]
    exact tensorRootD1D4_zero ρ hx
  | quadPos =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD1D5_eval]
    exact tensorRootD1D5_zero ρ hx
  | quadNeg =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD1D6_eval]
    exact tensorRootD1D6_zero ρ hx

/-- Compact coefficients of tensorChunk50. -/
@[expose] def tensorChunk50Codes : List I5C2EncodedTensor :=
  [(4, 6, 0, 4), (8, 0, 9, 4), (-12, 0, 0, 76), (-12, 0, 0, 396), (-12, 0, 0, 460), (-8, 0, 17,
   4), (-8, 0, 10, 4), (-8, 0, 25, 4), (-8, 0, 11, 4), (-4, 0, 18, 4), (-4, 0, 26, 4), (-4, 0,
   19, 4), (-4, 0, 27, 4), (-12, 0, 2, 12), (-12, 0, 3, 12), (8, 0, 1, 52), (4, 0, 2, 52), (4,
   0, 3, 52), (12, 0, 0, 116), (8, 0, 1, 60), (4, 0, 2, 60), (4, 0, 3, 60), (12, 0, 0, 124),
   (-2, 0, 0, 244), (-2, 0, 0, 252), (24, 0, 0, 204), (4, 0, 0, 372), (12, 0, 0, 156), (5, 0,
   0, 284), (-10, 0, 0, 220), (-10, 0, 0, 348), (4, 0, 0, 380), (-6, 0, 0, 140), (-12, 0, 0,
   268), (2, 0, 0, 147), (5, 0, 0, 275), (4, 0, 0, 163), (-4, 0, 0, 172), (4, 0, 0, 236), (-4,
   0, 0, 211), (-4, 0, 0, 339), (-4, 0, 0, 171), (-4, 0, 0, 155), (4, 0, 0, 291), (-4, 0, 0,
   300), (-4, 0, 0, 227), (-4, 0, 0, 355), (-2, 0, 0, 356), (-4, 0, 0, 299), (-4, 0, 0, 283),
   (4, 0, 0, 347), (4, 0, 0, 235), (4, 0, 0, 219), (1, 6, 0, 3), (4, 0, 0, 364), (4, 0, 0,
   363), (8, 5, 1, 4), (4, 5, 2, 4), (4, 5, 3, 4), (12, 5, 0, 12), (-8, 5, 0, 28), (4, 5, 0,
   44), (-4, 5, 0, 19), (-4, 5, 0, 35), (4, 5, 0, 27), (4, 5, 0, 43), (2, 50, 0, 3), (-4, 0,
   33, 4), (-4, 0, 12, 4), (-4, 0, 41, 4), (-4, 0, 13, 4), (-2, 0, 34, 4), (-2, 0, 20, 4), (-2,
   0, 42, 4), (-2, 0, 21, 4), (-2, 0, 35, 4), (-2, 0, 28, 4), (-2, 0, 43, 4), (-2, 0, 29, 4),
   (-6, 0, 4, 12), (-6, 0, 5, 12), (-1, 0, 4, 28), (-1, 0, 5, 28), (-2, 0, 4, 44), (-2, 0, 5,
   44), (3, 0, 4, 19), (3, 0, 5, 19), (2, 0, 4, 35), (2, 0, 5, 35), (-2, 0, 4, 27), (-2, 0, 5,
   27), (-2, 0, 4, 43), (-2, 0, 5, 43), (-4, 0, 1, 36), (-2, 0, 2, 36), (-2, 0, 3, 36), (-6, 0,
   0, 100), (-2, 0, 0, 412), (4, 0, 0, 419), (-2, 0, 0, 476), (4, 0, 0, 483), (-2, 0, 33, 3)]

/-- Decoded word sum of tensorChunk50. -/
@[expose] def tensorChunk50 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk50Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk50_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s
      (rawDerivative .negOne (((tensorRoot).take 861).take 405)) =
      eval ρ s tensorChunk50 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

end QED.ThreeLoopD.I5C2Cert
