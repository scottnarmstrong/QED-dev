/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertAppendFactors

/-!
# The external spin and Lorentz labels under insertion
-/

@[expose] public section

open QED.WickModel QED.Graded QED.PowerCounting
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable (f : FermionLine C)

private theorem out_match (α : Wick.FermionVertex κ → Fin 4) (i : Fin 4)
    (a : Fin nf → Fin 4) :
    (∀ j t, (appendInsertion C f).1.1 (.inl j) = .inr t →
      appendIndex (fermionAppend κ) α i t = a j) ↔
    (∀ j t, C.1.1 (.inl j) = .inr t → α t = a j) := by
  constructor
  · intro h j t ht
    have he := appendInsertion_spin_other f (.inl j) (by simp)
    rw [spinAppend_external, ht, spinAppend_internal] at he
    exact h j (oldFermion t) he |> fun hh => by
      simpa only [show oldFermion t = fermionAppend κ (.inl t) by rfl, appendIndex_old] using hh
  · intro h j t ht
    obtain ⟨u, rfl⟩ := (fermionAppend κ).surjective t
    rcases u with u | r
    · have he := appendInsertion_spin_other f (.inl j) (by simp)
      rw [spinAppend_external, ht] at he
      change spinAppend nf κ (.inl (.inr u)) = spinAppend nf κ (.inl (C.1.1 (.inl j))) at he
      have hu := (Sum.inl.inj ((spinAppend nf κ).injective he)).symm
      simpa only [appendIndex_old] using h j u hu
    · have hr : r = () := Subsingleton.elim _ _
      subst r
      have he := appendInsertion_spin_other f (.inl j) (by simp)
      rw [spinAppend_external, ht] at he
      change spinAppend nf κ (.inr ()) = spinAppend nf κ (.inl (C.1.1 (.inl j))) at he
      have hx := (spinAppend nf κ).injective he
      cases hx

private theorem in_match (β : Wick.FermionVertex κ → Fin 4) (i : Fin 4)
    (b : Fin nf → Fin 4) :
    (∀ t j, (appendInsertion C f).1.1 (.inr t) = .inl j →
      appendIndex (fermionAppend κ) β i t = b j) ↔
    (∀ t j, C.1.1 (.inr t) = .inl j → β t = b j) := by
  constructor
  · intro h t j ht
    have hn : (.inr t : SpinEnds C) ≠ .inr f.1 := by
      intro h
      rw [Sum.inr.inj h, sigma] at ht
      cases ht
    have he := appendInsertion_spin_other f (.inr t) hn
    rw [spinAppend_internal, ht, spinAppend_external] at he
    have hh := h (oldFermion t) j he
    simpa only [show oldFermion t = fermionAppend κ (.inl t) by rfl, appendIndex_old] using hh
  · intro h t j ht
    obtain ⟨u, rfl⟩ := (fermionAppend κ).surjective t
    rcases u with u | r
    · change (appendInsertion C f).1.1 (.inr (oldFermion u)) = .inl j at ht
      have hn : (.inr u : SpinEnds C) ≠ .inr f.1 := by
        intro he
        rw [Sum.inr.inj he, appendInsertion_at] at ht
        cases ht
      have he := appendInsertion_spin_other f (.inr u) hn
      rw [spinAppend_internal, ht, ← spinAppend_external (κ := κ)] at he
      have hu := (Sum.inl.inj ((spinAppend nf κ).injective he)).symm
      simpa only [appendIndex_old] using h u j hu
    · have hr : r = () := Subsingleton.elim _ _
      subst r
      change (appendInsertion C f).1.1 (.inr (newFermion κ)) = .inl j at ht
      rw [appendInsertion_new] at ht
      cases ht

private theorem photon_match (lor : Wick.PhotonSlot κ → Fin 4) (nu' : Fin 4)
    (μ : Fin na → Fin 4) (ν : Fin 4) :
    (∀ j s, (appendInsertion C f).1.2 (.inl j) = .inr s →
      appendIndex (photonAppend κ) lor nu' s = (Fin.snoc μ ν : Fin (na + 1) → Fin 4) j) ↔
    (∀ j s, C.1.2 (.inl j) = .inr s → lor s = μ j) ∧ nu' = ν := by
  constructor
  · intro h
    constructor
    · intro j s hs
      have he := appendInsertion_light_other f (.inl j)
      rw [lightAppend_external, hs, lightAppend_internal] at he
      have hh := h j.castSucc (oldPhoton s) he
      simpa only [show oldPhoton s = photonAppend κ (.inl s) by rfl,
        appendIndex_old, Fin.snoc_castSucc] using hh
    · have hh := h (Fin.last na) (newPhoton κ) (appendInsertion_photon C f)
      simpa only [show newPhoton κ = photonAppend κ (.inr ()) by rfl,
        appendIndex_new, Fin.snoc_last] using hh
  · rintro ⟨h, hn⟩ j s hs
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
    · have he := appendInsertion_light_other f (.inl j)
      rw [lightAppend_external, hs] at he
      obtain ⟨u, rfl⟩ := (photonAppend κ).surjective s
      rcases u with v | u
      · change lightAppend na κ (.inl (.inr v)) = lightAppend na κ (.inl (C.1.2 (.inl j))) at he
        have hv := (Sum.inl.inj ((lightAppend na κ).injective he)).symm
        simpa only [appendIndex_old, Fin.snoc_castSucc] using h j v hv
      · have hu : u = () := Subsingleton.elim _ _
        subst u
        change lightAppend na κ (.inr (.inr ())) = lightAppend na κ (.inl (C.1.2 (.inl j))) at he
        have hx := (lightAppend na κ).injective he
        cases hx
    · rw [appendInsertion_photon] at hs
      rw [← Sum.inr.inj hs]
      simpa only [show newPhoton κ = photonAppend κ (.inr ()) by rfl,
        appendIndex_new, Fin.snoc_last] using hn

/-- Inserting the final photon adds exactly one Lorentz-index condition, fixing
the index of the new photon slot to the prescribed index of the probe. -/
theorem matchLegs_append (α β : Wick.FermionVertex κ → Fin 4)
    (lor : Wick.PhotonSlot κ → Fin 4) (i j nu' : Fin 4)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (ν : Fin 4) :
    matchLegs (appendIndex (fermionAppend κ) α i) (appendIndex (fermionAppend κ) β j)
      (appendIndex (photonAppend κ) lor nu') a b (Fin.snoc μ ν) (appendInsertion C f) =
      if nu' = ν then matchLegs α β lor a b μ C else 0 := by
  unfold matchLegs
  simp only [out_match f, in_match f, photon_match f]
  by_cases h : nu' = ν <;> simp [h]

end

end QED.Textbook.Insertion

end
