/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.WickModel.IsOnePI
import QED.WickModel.ThreePointClassificationBasic
import QED.Wick.ClassificationBasic

/-!
# Cuts for the order-seven cover

A nontrivial cut in a 1PI contraction meets at least two internal lines. When the cut
respects the fermion pairing, these give distinct photon slots on either side. An external
photon slot does not participate in any such crossing.
-/

public section

namespace QED.TotalProof

open QED.WickModel

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

/-- A nontrivial cut of a 1PI contraction has an internal line crossing it. -/
private theorem cover_exists_crossing (hC : IsOnePI C)
    (A : Set (Fin N)) {u v : Fin N} (hu : u ∈ A) (hv : v ∉ A) :
    ∃ f : Line C, ¬ (f.ends.1 ∈ A ↔ f.ends.2 ∈ A) := by
  by_contra! h
  apply hv
  refine Wick.reflTransGen_mem_of_closed ?_ (hC.2.1 u v) hu
  rintro x y ⟨f, -, hf | hf⟩ hx
  · have hf' := h f
    rw [hf] at hf'
    exact hf'.mp hx
  · have hf' := h f
    rw [hf] at hf'
    exact hf'.mpr hx

/-- Two distinct internal lines cross every nontrivial cut of a 1PI contraction. -/
theorem cover_exists_two_crossing (hC : IsOnePI C)
    (A : Set (Fin N)) {u v : Fin N} (hu : u ∈ A) (hv : v ∉ A) :
    ∃ f g : Line C, f ≠ g ∧
      ¬ (f.ends.1 ∈ A ↔ f.ends.2 ∈ A) ∧ ¬ (g.ends.1 ∈ A ↔ g.ends.2 ∈ A) := by
  classical
  obtain ⟨f, hf⟩ := cover_exists_crossing hC A hu hv
  refine ⟨f, ?_⟩
  by_contra h
  apply hC.2.2 f
  refine isBridge_of_closed' A ?_ ?_
  · by_cases h₁ : f.ends.1 ∈ A <;> by_cases h₂ : f.ends.2 ∈ A <;> tauto
  · intro g hg
    by_contra hcross
    exact h ⟨g, hg.symm, hf, hcross⟩

/-- The slots in a photon pair can be read in either direction. -/
theorem cover_photon_pair_symm {s t : Wick.PhotonSlot κ}
    (h : C.1.2 (.inr s) = .inr t) : C.1.2 (.inr t) = .inr s := by
  rw [← h, (C.2 _).1]

/-- Every external photon of a three-point contraction has a vertex partner. -/
theorem cover_exists_external_slot (C : Contraction 1 1 κ) :
    ∃ s : Wick.PhotonSlot κ, C.1.2 (.inl 0) = .inr s := by
  cases h : C.1.2 (.inl 0) with
  | inl i => exact ((C.2 (.inl 0)).2 (h.trans (congrArg Sum.inl (Subsingleton.elim i 0)))).elim
  | inr s => exact ⟨s, rfl⟩

/-- The external partner cannot be paired to a vertex slot. -/
theorem cover_external_slot_ne {s t u : Wick.PhotonSlot κ}
    (he : C.1.2 (.inl 0) = .inr s) (h : C.1.2 (.inr t) = .inr u) : s ≠ t := by
  intro e
  subst t
  rw [← he, (C.2 _).1] at h
  cases h

/-- A photon line crossing a cut has an oriented pair of slots, starting inside the cut. -/
private theorem cover_orient_crossing (A : Set (Fin N)) (f : PhotonLine C)
    (hf : ¬ ((Line.ends (.inr f : Line C)).1 ∈ A ↔ (Line.ends (.inr f : Line C)).2 ∈ A)) :
    ∃ s t : Wick.PhotonSlot κ, s.1 ∈ A ∧ t.1 ∉ A ∧
      C.1.2 (.inr s) = .inr t ∧ (f.1 = s ∨ f.head = s) := by
  change ¬ (f.1.1 ∈ A ↔ f.head.1 ∈ A) at hf
  by_cases hs : f.1.1 ∈ A
  · exact ⟨f.1, f.head, hs, fun ht => hf ⟨fun _ => ht, fun _ => hs⟩,
      f.apply_eq_inr_head, Or.inl rfl⟩
  · have ht : f.head.1 ∈ A := by
      by_contra hn
      exact hf ⟨fun h => (hs h).elim, fun h => (hn h).elim⟩
    exact ⟨f.head, f.1, ht, hs, cover_photon_pair_symm f.apply_eq_inr_head, Or.inr rfl⟩

/-- A cut closed under the fermion pairing exposes two distinct photon slots paired outside. -/
theorem cover_exists_two_photons (hC : IsOnePI C) (A : Set (Fin N))
    {u v : Fin N} (hu : u ∈ A) (hv : v ∉ A)
    (hσ : ∀ a b : Wick.FermionVertex κ, C.1.1 (.inr a) = .inr b → (a.1 ∈ A ↔ b.1 ∈ A)) :
    ∃ s₁ s₂ t₁ t₂ : Wick.PhotonSlot κ, s₁ ≠ s₂ ∧ s₁.1 ∈ A ∧ s₂.1 ∈ A ∧
      t₁.1 ∉ A ∧ t₂.1 ∉ A ∧ C.1.2 (.inr s₁) = .inr t₁ ∧ C.1.2 (.inr s₂) = .inr t₂ := by
  obtain ⟨f, g, hne, hf, hg⟩ := cover_exists_two_crossing hC A hu hv
  cases f with
  | inl f => exact (hf (hσ _ _ f.apply_eq_inr_tail).symm).elim
  | inr f =>
    cases g with
    | inl g => exact (hg (hσ _ _ g.apply_eq_inr_tail).symm).elim
    | inr g =>
      obtain ⟨s₁, t₁, hs₁, ht₁, hp₁, hm₁⟩ := cover_orient_crossing A f hf
      obtain ⟨s₂, t₂, hs₂, ht₂, hp₂, hm₂⟩ := cover_orient_crossing A g hg
      refine ⟨s₁, s₂, t₁, t₂, ?_, hs₁, hs₂, ht₁, ht₂, hp₁, hp₂⟩
      intro e
      subst s₂
      exact hne (congrArg Sum.inr (PhotonLine.eq_of_mem hm₁ hm₂))

/-- If a cut meets a photon pair, the corresponding internal line crosses the cut. -/
theorem cover_crosses_of_photon_pair (A : Set (Fin N)) {s t : Wick.PhotonSlot κ}
    (h : C.1.2 (.inr s) = .inr t) (hs : s.1 ∈ A) (ht : t.1 ∉ A) :
    ∃ f : Line C, ¬ (f.ends.1 ∈ A ↔ f.ends.2 ∈ A) := by
  have hne : s ≠ t := fun e => ht (e ▸ hs)
  refine ⟨.inr (photonLineOfPair h hne), ?_⟩
  rcases ends_photonLineOfPair h hne with e | e <;> rw [e] <;> simp [hs, ht]

end QED.TotalProof

end
