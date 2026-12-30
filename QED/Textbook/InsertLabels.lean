/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertPermutation

/-!
# Labelled insertion at the last vertex
-/

@[expose] public section

open Equiv QED.WickModel QED.Graded QED.PowerCounting
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind}

/-- Add an ordinary gauge vertex after the original vertices. -/
def appendGauge (κ : Fin N → Wick.VertexKind) : Fin (N + 1) → Wick.VertexKind :=
  Fin.snoc κ .gauge

/-- The old fermion vertex retains its label in the enlarged vertex sequence. -/
def oldFermion (t : Wick.FermionVertex κ) : Wick.FermionVertex (appendGauge κ) :=
  ⟨t.1.castSucc, by simpa [appendGauge] using t.2⟩

/-- The new ordinary vertex has one pair of fermion fields. -/
def newFermion (κ : Fin N → Wick.VertexKind) : Wick.FermionVertex (appendGauge κ) :=
  ⟨Fin.last N, by simp [appendGauge]⟩

/-- The enlarged fermion vertices consist of the old fermion vertices and the new one. -/
def fermionAppend (κ : Fin N → Wick.VertexKind) :
    Wick.FermionVertex κ ⊕ Unit ≃ Wick.FermionVertex (appendGauge κ) :=
  Equiv.ofBijective (Sum.elim oldFermion (fun _ => newFermion κ)) (by
    constructor
    · rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (Subtype.ext (Fin.castSucc_inj.mp (congrArg Subtype.val h)))
      · have he : a.1.castSucc = Fin.last N := congrArg Subtype.val h
        exact (Fin.castSucc_ne_last _ he).elim
      · have he : b.1.castSucc = Fin.last N := (congrArg Subtype.val h).symm
        exact (Fin.castSucc_ne_last _ he).elim
      · exact congrArg Sum.inr (Subsingleton.elim _ _)
    · rintro ⟨t, ht⟩
      rcases Fin.eq_castSucc_or_eq_last t with ⟨v, rfl⟩ | rfl
      · exact ⟨.inl ⟨v, by simpa [appendGauge] using ht⟩, rfl⟩
      · exact ⟨.inr (), rfl⟩)

/-- A photon field at an old vertex retains both the vertex and the slot label. -/
def oldPhoton (a : Wick.PhotonSlot κ) : Wick.PhotonSlot (appendGauge κ) :=
  ⟨a.1.castSucc, Fin.cast (by simp [appendGauge]) a.2⟩

/-- The new gauge vertex has one photon field. -/
def newPhoton (κ : Fin N → Wick.VertexKind) : Wick.PhotonSlot (appendGauge κ) :=
  ⟨Fin.last N, ⟨0, by simp [appendGauge, Wick.VertexKind.photonSlots]⟩⟩

/-- The enlarged photon fields consist of the original fields and the new gauge field. -/
def photonAppend (κ : Fin N → Wick.VertexKind) :
    Wick.PhotonSlot κ ⊕ Unit ≃ Wick.PhotonSlot (appendGauge κ) :=
  Equiv.ofBijective (Sum.elim oldPhoton (fun _ => newPhoton κ)) (by
    constructor
    · rintro (a|a) (b|b) h
      · apply congrArg Sum.inl
        have hv : a.1 = b.1 := Fin.castSucc_inj.mp (congrArg Sigma.fst h)
        apply Sigma.ext hv
        apply (Fin.heq_ext_iff (congrArg (fun t => (κ t).photonSlots) hv)).mpr
        exact congrArg (fun x : Wick.PhotonSlot (appendGauge κ) => x.2.val) h
      · have he : a.1.castSucc = Fin.last N := congrArg Sigma.fst h
        exact (Fin.castSucc_ne_last _ he).elim
      · have he : b.1.castSucc = Fin.last N := (congrArg Sigma.fst h).symm
        exact (Fin.castSucc_ne_last _ he).elim
      · exact congrArg Sum.inr (Subsingleton.elim _ _)
    · rintro ⟨t, i⟩
      rcases Fin.eq_castSucc_or_eq_last t with ⟨v, rfl⟩ | rfl
      · let j : Fin (κ v).photonSlots := Fin.cast (by simp [appendGauge]) i
        refine ⟨.inl ⟨v, j⟩, ?_⟩
        apply Sigma.ext rfl
        apply (Fin.heq_ext_iff rfl).mpr
        rfl
      · refine ⟨.inr (), ?_⟩
        change newPhoton κ = ⟨Fin.last N, i⟩
        unfold newPhoton
        apply congrArg (Sigma.mk (Fin.last N))
        apply Fin.ext
        have hi := i.isLt
        simp only [appendGauge, Fin.snoc_last, Wick.VertexKind.photonSlots] at hi
        exact (Nat.eq_zero_of_le_zero (by omega)).symm)

/-- The old external photon labels together with one new final label. -/
def externalAppend (na : ℕ) : Fin na ⊕ Unit ≃ Fin (na + 1) :=
  Equiv.ofBijective (Sum.elim Fin.castSucc (fun _ => Fin.last na)) (by
    constructor
    · rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (Fin.castSucc_inj.mp h)
      · exact (Fin.castSucc_ne_last _ h).elim
      · exact (Fin.castSucc_ne_last _ h.symm).elim
      · exact congrArg Sum.inr (Subsingleton.elim _ _)
    · intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact ⟨.inl j, rfl⟩
      · exact ⟨.inr (), rfl⟩)

/-- The enlarged fermion pairing slots, with unchanged external fermion labels. -/
def spinAppend (nf : ℕ) (κ : Fin N → Wick.VertexKind) :
    (Fin nf ⊕ Wick.FermionVertex κ) ⊕ Unit ≃
      Fin nf ⊕ Wick.FermionVertex (appendGauge κ) :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (fermionAppend κ))

/-- The enlarged photon pairing slots with one additional external field and
one photon field at the added interaction vertex. -/
def lightAppend (na : ℕ) (κ : Fin N → Wick.VertexKind) :
    (Fin na ⊕ Wick.PhotonSlot κ) ⊕ (Unit ⊕ Unit) ≃
      Fin (na + 1) ⊕ Wick.PhotonSlot (appendGauge κ) :=
  (Equiv.sumSumSumComm (Fin na) (Wick.PhotonSlot κ) Unit Unit).trans
    (Equiv.sumCongr (externalAppend na) (photonAppend κ))

/-- The old external fermions are unchanged by appending a gauge vertex. -/
@[simp] theorem spinAppend_external (i : Fin nf) :
    spinAppend nf κ (.inl (.inl i)) = .inl i := rfl

/-- The old internal fermions map to the same vertex numbers. -/
@[simp] theorem spinAppend_internal (t : Wick.FermionVertex κ) :
    spinAppend nf κ (.inl (.inr t)) = .inr (oldFermion t) := rfl

/-- The additional pair of fermion fields maps to the appended vertex. -/
@[simp] theorem spinAppend_new : spinAppend nf κ (.inr ()) = .inr (newFermion κ) := rfl

/-- The old external photon labels retain their order. -/
@[simp] theorem lightAppend_external (j : Fin na) :
    lightAppend na κ (.inl (.inl j)) = .inl j.castSucc := rfl

/-- The old internal photon fields retain both their labels. -/
@[simp] theorem lightAppend_internal (s : Wick.PhotonSlot κ) :
    lightAppend na κ (.inl (.inr s)) = .inr (oldPhoton s) := rfl

/-- The added external photon is the last external photon label. -/
@[simp] theorem lightAppend_new_external :
    lightAppend na κ (.inr (.inl ())) = .inl (Fin.last na) := rfl

/-- The added internal photon is at the last vertex. -/
@[simp] theorem lightAppend_new_internal :
    lightAppend na κ (.inr (.inr ())) = .inr (newPhoton κ) := rfl

/-- Pair the two added photon slots with each other. -/
def extraPhotonPair : Perm (Unit ⊕ Unit) :=
  Equiv.swap (.inl ()) (.inr ())

/-- Keep the old photon pairing and append the two mutually paired new photon slots. -/
def extendLight (τ : Perm (Fin na ⊕ Wick.PhotonSlot κ)) :
    Perm ((Fin na ⊕ Wick.PhotonSlot κ) ⊕ (Unit ⊕ Unit)) :=
  Equiv.sumCongr τ extraPhotonPair

private theorem extendLight_pairing (C : Contraction nf na κ) (x) :
    extendLight C.1.2 (extendLight C.1.2 x) = x ∧ extendLight C.1.2 x ≠ x := by
  rcases x with a | (u|u)
  · simpa [extendLight] using C.2 a
  · have hu : u = () := Subsingleton.elim _ _
    subst u
    simp [extendLight, extraPhotonPair]
  · have hu : u = () := Subsingleton.elim _ _
    subst u
    simp [extendLight, extraPhotonPair]

/-- Insert the final ordinary gauge vertex on a chosen internal fermion line,
pairing its photon field with the final external photon. -/
def appendInsertion (C : Contraction nf na κ) (f : FermionLine C) :
    Contraction nf (na + 1) (appendGauge κ) :=
  ⟨((spinAppend nf κ).permCongr (splicePerm C.1.1 (.inr f.1)),
    (lightAppend na κ).permCongr (extendLight C.1.2)), by
      intro x
      obtain ⟨x, rfl⟩ := (lightAppend na κ).surjective x
      have h := extendLight_pairing C x
      constructor
      · simp [Equiv.permCongr_apply, h.1]
      · simpa [Equiv.permCongr_apply] using h.2⟩

/-- The marked fermion line is split between its old starting vertex and the new vertex. -/
theorem appendInsertion_at (C : Contraction nf na κ) (f : FermionLine C) :
    (appendInsertion C f).1.1 (.inr (oldFermion f.1)) = .inr (newFermion κ) := by
  have he := (spinAppend nf κ).symm_apply_apply (.inl (.inr f.1))
  rw [spinAppend_internal] at he
  change (spinAppend nf κ).permCongr _ _ = _
  rw [Equiv.permCongr_apply, he, splice_at, spinAppend_new]

/-- The new fermion field is paired with the old end of the split line. -/
theorem appendInsertion_new (C : Contraction nf na κ) (f : FermionLine C) :
    (appendInsertion C f).1.1 (.inr (newFermion κ)) = .inr (oldFermion f.tail) := by
  have he := (spinAppend nf κ).symm_apply_apply (.inr ())
  rw [spinAppend_new] at he
  change (spinAppend nf κ).permCongr _ _ = _
  rw [Equiv.permCongr_apply, he, splice_new, sigma, spinAppend_internal]

/-- The final external photon is paired with the new gauge vertex. -/
theorem appendInsertion_photon (C : Contraction nf na κ) (f : FermionLine C) :
    (appendInsertion C f).1.2 (.inl (Fin.last na)) = .inr (newPhoton κ) := by
  have he := (lightAppend na κ).symm_apply_apply (.inr (.inl ()))
  rw [lightAppend_new_external] at he
  change (lightAppend na κ).permCongr _ _ = _
  rw [Equiv.permCongr_apply, he]
  simp [extendLight, extraPhotonPair]

/-- Adding the ordinary gauge vertex leaves the full fermionic Wick sign unchanged:
the permutation sign and the sign of the additional bilinear cancel. -/
theorem appendInsertion_sign (C : Contraction nf na κ) (f : FermionLine C) :
    fermionSign (appendInsertion C f) = fermionSign C := by
  have hc := Fintype.card_congr (fermionAppend κ)
  simp only [Fintype.card_sum, Fintype.card_unit] at hc
  unfold fermionSign appendInsertion
  dsimp only
  rw [← hc, Equiv.Perm.sign_permCongr]
  have hs : (Equiv.Perm.sign (splicePerm C.1.1 (.inr f.1)) : ℤ) =
      -(Equiv.Perm.sign C.1.1 : ℤ) := by
    have h := congrArg (fun u : ℤˣ => (u : ℤ)) (splice_sign C.1.1 (.inr f.1))
    convert h using 2
    all_goals congr
    all_goals exact Subsingleton.elim _ _
  rw [hs]
  simp [pow_succ]

end

end QED.Textbook.Insertion

end
