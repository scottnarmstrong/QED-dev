/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertLabels

/-!
# Replacing a kinetic counterterm by an ordinary vertex
-/

@[expose] public section

open Equiv QED.WickModel QED.Graded QED.PowerCounting
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind}
variable (v : Fin N) (hv : κ v = .fermionCt)

/-- Replace the kinetic counterterm at a fixed vertex by an ordinary gauge vertex. -/
def contactKinds (κ : Fin N → Wick.VertexKind) (v : Fin N) : Fin N → Wick.VertexKind :=
  Function.update κ v .gauge

/-- The replacement has exactly the same fermion vertices. -/
def contactFermion : Wick.FermionVertex κ ≃ Wick.FermionVertex (contactKinds κ v) :=
  Equiv.subtypeEquiv (Equiv.refl _) fun t => by
    by_cases h : t = v
    · subst t
      simp [contactKinds, hv]
    · simp [contactKinds, Function.update_of_ne h]

/-- Each old photon slot keeps its label. -/
def contactOldPhoton (a : Wick.PhotonSlot κ) : Wick.PhotonSlot (contactKinds κ v) :=
  ⟨a.1, Fin.cast (by
    have h : a.1 ≠ v := by
      intro e
      have ha := a.2.isLt
      simp [e, hv, Wick.VertexKind.photonSlots] at ha
    simp [contactKinds, Function.update_of_ne h]) a.2⟩

/-- The additional photon slot is at the replaced vertex. -/
def contactNewPhoton (κ : Fin N → Wick.VertexKind) (v : Fin N) :
    Wick.PhotonSlot (contactKinds κ v) :=
  ⟨v, ⟨0, by simp [contactKinds, Wick.VertexKind.photonSlots]⟩⟩

/-- The replacement adds precisely one new photon slot. -/
def contactPhoton : Wick.PhotonSlot κ ⊕ Unit ≃ Wick.PhotonSlot (contactKinds κ v) :=
  Equiv.ofBijective (Sum.elim (contactOldPhoton v hv) (fun _ => contactNewPhoton κ v)) (by
    constructor
    · rintro (a|a) (b|b) h
      · have he : a.1 = b.1 := congrArg (fun x : Wick.PhotonSlot (contactKinds κ v) => x.1) h
        apply congrArg Sum.inl
        apply Sigma.ext he
        apply (Fin.heq_ext_iff (congrArg (fun t => (κ t).photonSlots) he)).mpr
        exact congrArg (fun x : Wick.PhotonSlot (contactKinds κ v) => x.2.val) h
      · have he : a.1 = v := congrArg (fun x : Wick.PhotonSlot (contactKinds κ v) => x.1) h
        have ha := a.2.isLt
        simp [he, hv, Wick.VertexKind.photonSlots] at ha
      · have he : b.1 = v := (congrArg (fun x : Wick.PhotonSlot (contactKinds κ v) => x.1) h).symm
        have hb := b.2.isLt
        simp [he, hv, Wick.VertexKind.photonSlots] at hb
      · exact congrArg Sum.inr (Subsingleton.elim _ _)
    · rintro ⟨t, i⟩
      by_cases ht : t = v
      · subst t
        refine ⟨.inr (), ?_⟩
        change contactNewPhoton κ v = ⟨v, i⟩
        apply congrArg (Sigma.mk v)
        apply Fin.ext
        have hi := i.isLt
        simp only [contactKinds, Function.update_self, Wick.VertexKind.photonSlots] at hi
        change 0 = i.val
        omega
      · let j : Fin (κ t).photonSlots := Fin.cast
          (by simp [contactKinds, Function.update_of_ne ht]) i
        refine ⟨.inl ⟨t, j⟩, ?_⟩
        apply Sigma.ext rfl
        apply (Fin.heq_ext_iff rfl).mpr
        rfl)

/-- Transport spin pairing labels while fixing the external fermions. -/
def contactSpin (nf : ℕ) :
    Fin nf ⊕ Wick.FermionVertex κ ≃ Fin nf ⊕ Wick.FermionVertex (contactKinds κ v) :=
  Equiv.sumCongr (Equiv.refl _) (contactFermion v hv)

/-- Transport photon pairing labels, with two extra labels for the new paired fields. -/
def contactLight (na : ℕ) :
    (Fin na ⊕ Wick.PhotonSlot κ) ⊕ (Unit ⊕ Unit) ≃
      Fin (na + 1) ⊕ Wick.PhotonSlot (contactKinds κ v) :=
  (Equiv.sumSumSumComm (Fin na) (Wick.PhotonSlot κ) Unit Unit).trans
    (Equiv.sumCongr (externalAppend na) (contactPhoton v hv))

/-- The external fermion labels do not change under the replacement. -/
@[simp] theorem contactSpin_external (i : Fin nf) :
    contactSpin v hv nf (.inl i) = .inl i := rfl

/-- The internal fermion labels keep their vertex numbers. -/
@[simp] theorem contactSpin_internal (t : Wick.FermionVertex κ) :
    contactSpin v hv nf (.inr t) = .inr (contactFermion v hv t) := rfl

/-- All old external photon labels retain their numbers. -/
@[simp] theorem contactLight_external (i : Fin na) :
    contactLight v hv na (.inl (.inl i)) = .inl i.castSucc := rfl

/-- Old internal photon labels keep their vertex and slot numbers. -/
@[simp] theorem contactLight_internal (s : Wick.PhotonSlot κ) :
    contactLight v hv na (.inl (.inr s)) = .inr (contactOldPhoton v hv s) := rfl

/-- The new external photon has the last label. -/
@[simp] theorem contactLight_new_external :
    contactLight v hv na (.inr (.inl ())) = .inl (Fin.last na) := rfl

/-- The new internal photon is at the replaced vertex. -/
@[simp] theorem contactLight_new_internal :
    contactLight v hv na (.inr (.inr ())) = .inr (contactNewPhoton κ v) := rfl

/-- Replace a kinetic counterterm by a gauge vertex whose photon is paired with the
last external photon. All original pairings are retained. -/
def contactGraph (C : Contraction nf na κ) : Contraction nf (na + 1) (contactKinds κ v) :=
  ⟨((contactSpin v hv nf).permCongr C.1.1,
    (contactLight v hv na).permCongr (extendLight C.1.2)), by
      intro x
      obtain ⟨x, rfl⟩ := (contactLight v hv na).surjective x
      have h : extendLight C.1.2 (extendLight C.1.2 x) = x ∧
          extendLight C.1.2 x ≠ x := by
        rcases x with a | (u|u)
        · simpa [extendLight] using C.2 a
        · have hu : u = () := Subsingleton.elim _ _
          subst u
          simp [extendLight, extraPhotonPair]
        · have hu : u = () := Subsingleton.elim _ _
          subst u
          simp [extendLight, extraPhotonPair]
      constructor
      · simp [Equiv.permCongr_apply, h.1]
      · simpa [Equiv.permCongr_apply] using h.2⟩

/-- The fermion permutation is unchanged under transport of the labels. -/
theorem contactGraph_spin (C : Contraction nf na κ) (a : SpinEnds C) :
    (contactGraph v hv C).1.1 (contactSpin v hv nf a) =
      contactSpin v hv nf (C.1.1 a) := by
  simp [contactGraph, Equiv.permCongr_apply]

/-- Every old photon pairing retains its endpoints. -/
theorem contactGraph_light (C : Contraction nf na κ) (a : Fin na ⊕ Wick.PhotonSlot κ) :
    (contactGraph v hv C).1.2 (contactLight v hv na (.inl a)) =
      contactLight v hv na (.inl (C.1.2 a)) := by
  simp [contactGraph, Equiv.permCongr_apply, extendLight]

/-- The final external photon attaches to the converted kinetic vertex. -/
theorem contactGraph_probe (C : Contraction nf na κ) :
    (contactGraph v hv C).1.2 (.inl (Fin.last na)) = .inr (contactNewPhoton κ v) := by
  have he := (contactLight v hv na).symm_apply_apply (.inr (.inl ()))
  rw [contactLight_new_external] at he
  change (contactLight v hv na).permCongr (extendLight C.1.2) _ = _
  rw [Equiv.permCongr_apply, he]
  simp [extendLight, extraPhotonPair]

/-- The fermionic Wick sign is preserved by the replacement. -/
theorem contactGraph_sign (C : Contraction nf na κ) :
    fermionSign (contactGraph v hv C) = fermionSign C := by
  unfold fermionSign contactGraph
  dsimp only
  rw [← Fintype.card_congr (contactFermion v hv), Equiv.Perm.sign_permCongr]

end

end QED.Textbook.Insertion

end
