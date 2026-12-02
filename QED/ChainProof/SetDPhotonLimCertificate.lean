/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimPatterns

/-! # The finite checker for the weighted soft-photon bound -/

public section

namespace QED.ChainProof.SetDWard

/-- Two minimizing monomials and the indices of the generating rays of a sector. -/
abbrev SdSoftLeafData := ℕ × ℕ × List (Fin 38)

/-- The rays of the weight cone with the indicated coordinate fixed at zero. -/
@[expose] def sdSoftInitialRays (pivot : Fin 8) : SdSectorRays 8 :=
  fun j i => if j = i ∧ j ≠ pivot then 1 else 0

/-- The projective weight cone has one zero component. -/
theorem sd_softInitialRays_weight {pivot : Fin 8} {w : Fin 8 → ℝ} (h : w pivot = 0) :
    sdSectorWeight (sdSoftInitialRays pivot) w = w := by
  funext i
  rw [sdSectorWeight, Finset.sum_eq_single i]
  · by_cases hi : i = pivot
    · subst i
      simp only [h, zero_mul]
    · simp [sdSoftInitialRays, hi]
  · intro j _ hj
    simp [sdSoftInitialRays, hj]
  · exact fun hi => (hi (Finset.mem_univ _)).elim

/-- Validate the ray indices and the two componentwise minimizing monomials. -/
@[expose] def sdSoftLeafCheck (o : Bool) (R : Fin 38 → SdSoftRay)
    (A : SdSectorRays 8) (d : SdSoftLeafData) : Bool :=
  match (sdSoftUTerms o)[d.1]?, (sdSoftFTerms o)[d.2.1]? with
  | some u, some f =>
    (List.finRange 8).all fun j =>
      let r := R (d.2.2.getD j.val 0)
      (List.finRange 8).all (fun i => (A j i) == r.w i) &&
        sdSoftLineOrder u.2 r.w == r.u && sdSoftLineOrder f.2 r.w == r.f
  | _, _ => false

/-- A passing leaf identifies two monomials and their order on every generating ray. -/
theorem sd_softLeafCheck_sound (o : Bool) (R : Fin 38 → SdSoftRay)
    (A : SdSectorRays 8) (d : SdSoftLeafData) (h : sdSoftLeafCheck o R A d = true) :
    ∃ (u f : ℤ × List (Fin 8)), u ∈ sdSoftUTerms o ∧ f ∈ sdSoftFTerms o ∧
      ∀ j, let r := R (d.2.2.getD j.val 0)
        A j = r.w ∧ sdSoftLineOrder u.2 r.w = r.u ∧ sdSoftLineOrder f.2 r.w = r.f := by
  unfold sdSoftLeafCheck at h
  split at h
  next u f hu hf =>
    refine ⟨u, f, List.mem_of_getElem? hu, List.mem_of_getElem? hf, ?_⟩
    simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    intro j
    have hh := h j (List.mem_finRange j)
    exact ⟨funext fun i => hh.1.1 i (List.mem_finRange i), hh.1.2, hh.2⟩
  next => cases h

/-- Recover each component of the checked polynomial order data. -/
theorem sd_softRayOrderCheck_sound (o : Bool) (R : SdSoftRay)
    (h : sdSoftRayOrderCheck o R = true) :
    R.u = sdSoftOrderAt (sdSoftUTerms o) R.w ∧ R.f = sdSoftOrderAt (sdSoftFTerms o) R.w ∧
      (∀ i, R.h i = sdSoftOrderAt (sdSoftHTerms o i) R.w) ∧
      ∀ i, R.s i = sdSoftOrderAt (sdSoftSTerms o i) R.w := by
  simp only [sdSoftRayOrderCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, fun i => (h.2 i (List.mem_finRange i)).1,
    fun i => (h.2 i (List.mem_finRange i)).2⟩

end QED.ChainProof.SetDWard

end
