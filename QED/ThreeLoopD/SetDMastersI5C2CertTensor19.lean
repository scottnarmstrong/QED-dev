/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertTensor18

/-!
# Tensor arithmetic certificate for the second I5 kernel coefficient

These tables are checked by exact rational arithmetic and weighted
evaluation. The coefficient groups are organized by radial kernels.
-/

public section

open Set

namespace QED.ThreeLoopD.I5C2Cert

open I5C2TensorTerm

/-- Compact coefficients of tensorRootD2D5. -/
@[expose] def tensorRootD2D5Codes : List I5C2EncodedTensor :=
  []

/-- Decoded word sum of tensorRootD2D5. -/
@[expose] def tensorRootD2D5 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD2D5Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD2D5_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .quadPos (tensorRootD2)) = eval ρ s tensorRootD2D5 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD2D5_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD2D5 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

/-- Compact coefficients of tensorRootD2D6. -/
@[expose] def tensorRootD2D6Codes : List I5C2EncodedTensor :=
  []

/-- Decoded word sum of tensorRootD2D6. -/
@[expose] def tensorRootD2D6 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorRootD2D6Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorRootD2D6_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .quadNeg (tensorRootD2)) = eval ρ s tensorRootD2D6 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD2D6_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD2D6 = 0 := by
  exact eval_eq_zero_of_certificate (n := 2) (by decide +kernel) ρ hs

/-- Vanishing of the tensor expression by its derivatives and base. -/
theorem tensorRootD2_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD2 = 0 := by
  apply eval_eq_zero_of_buckets hs ρ _ (by decide +kernel) (by decide +kernel)
  intro a _ x hx
  cases a with
  | zero =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD2D0_eval]
    exact tensorRootD2D0_zero ρ hx
  | one =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD2D1_eval]
    exact tensorRootD2D1_zero ρ hx
  | negOne =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD2D2_eval]
    exact tensorRootD2D2_zero ρ hx
  | posI =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD2D3_eval]
    exact tensorRootD2D3_zero ρ hx
  | negI =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD2D4_eval]
    exact tensorRootD2D4_zero ρ hx
  | quadPos =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD2D5_eval]
    exact tensorRootD2D5_zero ρ hx
  | quadNeg =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD2D6_eval]
    exact tensorRootD2D6_zero ρ hx

/-- Encoded chunk of tensorChunk58. -/
@[expose] def tensorChunk58CodesPart0 : List I5C2EncodedTensor :=
  [(3, 6, 2, 0), (3, 6, 3, 0), (8, 0, 137, 0), (8, 0, 81, 0), (8, 0, 74, 0), (8, 0, 201, 0),
   (8, 0, 89, 0), (8, 0, 75, 0), (-12, 0, 2, 9), (-12, 0, 3, 9), (6, 0, 2, 49), (6, 0, 3, 49),
   (6, 0, 2, 57), (6, 0, 3, 57), (-8, 0, 73, 0), (36, 0, 1, 49), (36, 0, 1, 57), (-2, 6, 0, 4),
   (-4, 0, 9, 4), (6, 0, 0, 76), (42, 0, 0, 113), (-4, 6, 0, 7), (-8, 0, 9, 7), (12, 0, 0, 79),
   (42, 0, 0, 121), (3, 6, 0, 1), (-12, 0, 0, 73), (-8, 0, 1, 52), (-16, 0, 1, 60), (-16, 0, 1,
   55), (-16, 0, 1, 63), (-24, 0, 0, 116), (-24, 0, 0, 124), (-24, 0, 0, 119), (-24, 0, 0,
   127), (11, 7, 0, 0), (-8, 0, 145, 0), (-8, 0, 138, 0), (-8, 0, 82, 0), (-8, 0, 209, 0), (-8,
   0, 202, 0), (-8, 0, 90, 0), (-8, 0, 153, 0), (-8, 0, 139, 0), (-8, 0, 83, 0), (-8, 0, 217,
   0), (-8, 0, 203, 0), (-8, 0, 91, 0), (-4, 0, 146, 0), (-4, 0, 210, 0), (-4, 0, 154, 0), (-4,
   0, 147, 0), (-4, 0, 218, 0), (-4, 0, 211, 0), (-4, 0, 155, 0), (-4, 0, 219, 0), (-12, 0, 18,
   1), (-12, 0, 26, 1), (-12, 0, 19, 1), (-12, 0, 27, 1), (4, 0, 17, 4), (4, 0, 10, 4), (4, 0,
   25, 4), (4, 0, 11, 4), (2, 0, 18, 4), (2, 0, 26, 4), (2, 0, 19, 4), (2, 0, 27, 4), (6, 0, 2,
   12), (6, 0, 3, 12), (8, 0, 17, 7), (8, 0, 10, 7), (8, 0, 25, 7), (8, 0, 11, 7), (4, 0, 18,
   7), (4, 0, 26, 7), (4, 0, 19, 7), (4, 0, 27, 7), (12, 0, 2, 15), (12, 0, 3, 15), (-4, 0, 2,
   52), (-8, 0, 3, 52), (-8, 0, 0, 372), (8, 0, 0, 244), (-8, 0, 2, 60), (-8, 0, 3, 60), (-8,
   0, 0, 380), (8, 0, 0, 252), (-8, 0, 2, 55), (-8, 0, 3, 55), (-8, 0, 0, 375), (8, 0, 0, 247),
   (-12, 0, 0, 204), (18, 0, 0, 369), (-6, 0, 0, 241), (-8, 0, 2, 63), (-8, 0, 3, 63), (-8, 0,
   0, 383), (8, 0, 0, 255), (-12, 0, 0, 207), (18, 0, 0, 377), (-6, 0, 0, 249), (12, 0, 0,
   201), (9, 0, 0, 140), (21, 0, 0, 268), (3, 0, 0, 172), (7, 0, 0, 300), (-4, 0, 0, 236), (-3,
   0, 0, 156), (-7, 0, 0, 284), (4, 0, 0, 220), (-4, 0, 0, 364), (4, 0, 0, 348), (12, 0, 0,
   143), (18, 0, 0, 271), (4, 0, 0, 175), (6, 0, 0, 303), (-4, 0, 0, 239), (-4, 0, 0, 159),
   (-6, 0, 0, 287), (4, 0, 0, 223), (-4, 0, 0, 367), (4, 0, 0, 351), (-12, 0, 0, 137), (-12, 0,
   0, 265), (12, 0, 0, 153), (12, 0, 0, 281), (-12, 0, 0, 217)]

/-- Encoded chunk of tensorChunk58. -/
@[expose] def tensorChunk58CodesPart1 : List I5C2EncodedTensor :=
  [(-12, 0, 0, 345), (-6, 0, 0, 145), (-2, 0, 0, 149), (2, 0, 0, 147), (-15, 0, 0, 273), (-5,
   0, 0, 277), (5, 0, 0, 275), (-12, 0, 0, 161), (-4, 0, 0, 165), (4, 0, 0, 163), (12, 0, 0,
   209), (4, 0, 0, 213), (-4, 0, 0, 211), (-4, 0, 0, 339), (-4, 0, 0, 171), (4, 0, 0, 157),
   (-4, 0, 0, 155), (-12, 0, 0, 289), (-4, 0, 0, 293), (4, 0, 0, 291), (12, 0, 0, 225), (4, 0,
   0, 229), (-4, 0, 0, 227), (-4, 0, 0, 355), (-4, 0, 0, 299), (4, 0, 0, 285), (-4, 0, 0, 283),
   (4, 0, 0, 347), (4, 0, 0, 235), (-4, 0, 0, 221), (4, 0, 0, 219), (1, 6, 0, 3), (-4, 0, 0,
   365), (-4, 0, 0, 237), (-4, 0, 0, 349), (4, 0, 0, 363), (6, 0, 0, 337), (6, 0, 0, 353), (4,
   0, 0, 173), (4, 0, 0, 341), (4, 0, 0, 301), (4, 0, 0, 357), (-4, 59, 0, 0), (-8, 5, 9, 0),
   (12, 5, 0, 9), (8, 5, 17, 0), (8, 5, 10, 0), (8, 5, 25, 0), (8, 5, 11, 0), (4, 5, 18, 0),
   (4, 5, 26, 0), (4, 5, 19, 0), (4, 5, 27, 0), (12, 5, 2, 1), (12, 5, 3, 1), (-8, 5, 1, 4),
   (-4, 5, 2, 4), (-4, 5, 3, 4), (-12, 5, 0, 12), (-4, 5, 0, 44), (4, 5, 0, 28), (-8, 5, 1, 7),
   (-4, 5, 2, 7), (-4, 5, 3, 7), (-12, 5, 0, 15), (-4, 5, 0, 47), (4, 5, 0, 31), (-12, 5, 0,
   25), (12, 5, 0, 17), (12, 5, 0, 33), (4, 5, 0, 21), (4, 5, 0, 37), (-4, 5, 0, 29), (-4, 5,
   0, 19), (-4, 5, 0, 35), (4, 5, 0, 27), (-4, 5, 0, 45), (4, 5, 0, 43), (-4, 50, 1, 0), (-2,
   50, 2, 0), (-2, 50, 3, 0), (-6, 50, 0, 1), (-2, 50, 0, 5), (2, 50, 0, 3), (-1, 6, 0, 5), (2,
   6, 4, 0), (2, 6, 5, 0), (12, 0, 265, 0), (8, 0, 97, 0), (4, 0, 76, 0), (12, 0, 329, 0), (8,
   0, 105, 0), (4, 0, 77, 0), (-6, 0, 4, 9), (-6, 0, 5, 9), (-2, 0, 273, 0), (-2, 0, 266, 0),
   (-4, 0, 98, 0), (-2, 0, 161, 0), (-4, 0, 140, 0), (-4, 0, 84, 0), (-2, 0, 337, 0), (-2, 0,
   330, 0), (-4, 0, 106, 0), (-2, 0, 169, 0), (-4, 0, 141, 0), (-4, 0, 85, 0), (-2, 0, 281, 0),
   (-2, 0, 267, 0), (-4, 0, 99, 0), (-2, 0, 225, 0), (-4, 0, 204, 0), (-4, 0, 92, 0), (-2, 0,
   345, 0), (-2, 0, 331, 0), (-4, 0, 107, 0), (-2, 0, 233, 0), (-4, 0, 205, 0), (-4, 0, 93, 0),
   (-2, 0, 274, 0), (-2, 0, 162, 0), (-2, 0, 148, 0), (-2, 0, 338, 0), (-2, 0, 170, 0), (-2, 0,
   149, 0), (-2, 0, 282, 0), (-2, 0, 275, 0), (-2, 0, 163, 0)]

/-- Encoded chunk of tensorChunk58. -/
@[expose] def tensorChunk58CodesPart2 : List I5C2EncodedTensor :=
  [(-2, 0, 226, 0), (-2, 0, 212, 0), (-2, 0, 156, 0), (-2, 0, 346, 0), (-2, 0, 339, 0), (-2, 0,
   171, 0), (-2, 0, 234, 0), (-2, 0, 213, 0), (-2, 0, 157, 0), (-2, 0, 283, 0), (-2, 0, 227,
   0), (-2, 0, 220, 0), (-2, 0, 347, 0), (-2, 0, 235, 0), (-2, 0, 221, 0), (-6, 0, 34, 1), (-6,
   0, 20, 1), (-6, 0, 42, 1), (-6, 0, 21, 1), (-6, 0, 35, 1), (-6, 0, 28, 1), (-6, 0, 43, 1),
   (-6, 0, 29, 1), (8, 0, 33, 4), (8, 0, 12, 4), (8, 0, 41, 4), (8, 0, 13, 4), (4, 0, 34, 4),
   (4, 0, 20, 4), (4, 0, 42, 4)]

/-- Compact coefficients of tensorChunk58. -/
@[expose] def tensorChunk58Codes : List I5C2EncodedTensor :=
  tensorChunk58CodesPart0 ++
    tensorChunk58CodesPart1 ++
    tensorChunk58CodesPart2

/-- Decoded word sum of tensorChunk58. -/
@[expose] def tensorChunk58 : List I5C2TensorTerm := i5C2DecodeTensorTable tensorChunk58Codes


/-- Weighted evaluation of the corresponding tensor terms. -/
theorem tensorChunk58_eval (ρ : ℂ) (s : ℝ) :
    eval ρ s (rawDerivative .posI (((tensorRoot).take 562).take 286)) = eval ρ s tensorChunk58 := by
  exact eval_eq_of_norm_diff _ _ (by decide +kernel) ρ s

end QED.ThreeLoopD.I5C2Cert
