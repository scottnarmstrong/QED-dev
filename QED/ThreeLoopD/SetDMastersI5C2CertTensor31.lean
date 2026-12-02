/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertTensor30

/-!
# Tensor arithmetic certificate for the second I5 kernel coefficient

These tables are checked by exact rational arithmetic and weighted
evaluation. The coefficient groups are organized by radial kernels.
-/

public section

open Set

namespace QED.ThreeLoopD.I5C2Cert

open I5C2TensorTerm

/-- Vanishing of the certified tensor coefficient. -/
theorem tensorRootD6_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRootD6 = 0 := by
  exact eval_eq_zero_of_certificate (n := 3) (by decide +kernel) ρ hs

private theorem rootReadyPart0 :
    (i5C2DecodeTensorTable tensorRootCodesPart0).all ready = true := by
  decide +kernel

private theorem rootBasePart0 :
    (i5C2DecodeTensorTable tensorRootCodesPart0).flatMap baseTermsSingle = [] := by
  decide +kernel

private theorem rootReadyPart1 :
    (i5C2DecodeTensorTable tensorRootCodesPart1).all ready = true := by
  decide +kernel

private theorem rootBasePart1 :
    (i5C2DecodeTensorTable tensorRootCodesPart1).flatMap baseTermsSingle = [] := by
  decide +kernel

private theorem rootReadyPart2 :
    (i5C2DecodeTensorTable tensorRootCodesPart2).all ready = true := by
  decide +kernel

private theorem rootBasePart2 :
    (i5C2DecodeTensorTable tensorRootCodesPart2).flatMap baseTermsSingle = [] := by
  decide +kernel

private theorem rootReadyPart3 :
    (i5C2DecodeTensorTable tensorRootCodesPart3).all ready = true := by
  decide +kernel

private theorem rootBasePart3 :
    (i5C2DecodeTensorTable tensorRootCodesPart3).flatMap baseTermsSingle = [] := by
  decide +kernel

private theorem rootReadyPart4 :
    (i5C2DecodeTensorTable tensorRootCodesPart4).all ready = true := by
  decide +kernel

private theorem rootBasePart4 :
    (i5C2DecodeTensorTable tensorRootCodesPart4).flatMap baseTermsSingle = [] := by
  decide +kernel

private theorem rootReadyPart5 :
    (i5C2DecodeTensorTable tensorRootCodesPart5).all ready = true := by
  decide +kernel

private theorem rootBasePart5 :
    (i5C2DecodeTensorTable tensorRootCodesPart5).flatMap baseTermsSingle = [] := by
  decide +kernel

private theorem rootReadyPart6 :
    (i5C2DecodeTensorTable tensorRootCodesPart6).all ready = true := by
  decide +kernel

private theorem rootBasePart6 :
    (i5C2DecodeTensorTable tensorRootCodesPart6).flatMap baseTermsSingle = [] := by
  decide +kernel

private theorem rootReadyPart7 :
    (i5C2DecodeTensorTable tensorRootCodesPart7).all ready = true := by
  decide +kernel

private theorem rootBasePart7 :
    (i5C2DecodeTensorTable tensorRootCodesPart7).flatMap baseTermsSingle = [] := by
  decide +kernel

private theorem rootReadyPart8 :
    (i5C2DecodeTensorTable tensorRootCodesPart8).all ready = true := by
  decide +kernel

private theorem rootBasePart8 :
    (i5C2DecodeTensorTable tensorRootCodesPart8).flatMap baseTermsSingle = [] := by
  decide +kernel

private theorem rootReadyPart9 :
    (i5C2DecodeTensorTable tensorRootCodesPart9).all ready = true := by
  decide +kernel

private theorem rootBasePart9 :
    (i5C2DecodeTensorTable tensorRootCodesPart9).flatMap baseTermsSingle = [] := by
  decide +kernel

private theorem rootReadyPart10 :
    (i5C2DecodeTensorTable tensorRootCodesPart10).all ready = true := by
  decide +kernel

private theorem rootBasePart10 :
    (i5C2DecodeTensorTable tensorRootCodesPart10).flatMap baseTermsSingle = [] := by
  decide +kernel

private theorem rootReadyPart11 :
    (i5C2DecodeTensorTable tensorRootCodesPart11).all ready = true := by
  decide +kernel

private theorem rootBasePart11 :
    (i5C2DecodeTensorTable tensorRootCodesPart11).flatMap baseTermsSingle = [] := by
  decide +kernel

private theorem rootReadyPart12 :
    (i5C2DecodeTensorTable tensorRootCodesPart12).all ready = true := by
  decide +kernel

private theorem rootBasePart12 :
    (i5C2DecodeTensorTable tensorRootCodesPart12).flatMap baseTermsSingle = [] := by
  decide +kernel

private theorem rootReady : tensorRoot.all ready = true := by
  simp [tensorRoot, tensorRootCodes, i5C2DecodeTensorTable_append, List.all_append,
    rootReadyPart0, rootReadyPart1, rootReadyPart2, rootReadyPart3,
    rootReadyPart4, rootReadyPart5, rootReadyPart6, rootReadyPart7,
    rootReadyPart8, rootReadyPart9, rootReadyPart10, rootReadyPart11,
    rootReadyPart12]

private theorem rootBase : baseTerms tensorRoot = [] := by
  have he : tensorRoot.flatMap baseTermsSingle = [] := by
    simp [tensorRoot, tensorRootCodes, i5C2DecodeTensorTable_append, List.flatMap_append,
      rootBasePart0, rootBasePart1, rootBasePart2, rootBasePart3,
      rootBasePart4, rootBasePart5, rootBasePart6, rootBasePart7,
      rootBasePart8, rootBasePart9, rootBasePart10, rootBasePart11,
      rootBasePart12]
  rw [baseTerms, he]
  rfl

/-- Vanishing of the tensor expression by its derivatives and base. -/
theorem tensorRoot_zero (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) : eval ρ s tensorRoot = 0 := by
  apply eval_eq_zero_of_buckets hs ρ _ rootReady rootBase
  intro a _ x hx
  cases a with
  | zero =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD0_eval]
    exact tensorRootD0_zero ρ hx
  | one =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD1_eval]
    exact tensorRootD1_zero ρ hx
  | negOne =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD2_eval]
    exact tensorRootD2_zero ρ hx
  | posI =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD3_eval]
    exact tensorRootD3_zero ρ hx
  | negI =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD4_eval]
    exact tensorRootD4_zero ρ hx
  | quadPos =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD5_eval]
    exact tensorRootD5_zero ρ hx
  | quadNeg =>
    rw [eval_derivativeBucket_eq_raw, tensorRootD6_eval]
    exact tensorRootD6_zero ρ hx

end QED.ThreeLoopD.I5C2Cert
