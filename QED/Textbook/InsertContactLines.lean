/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertContactLabels

/-!
# The internal lines in a kinetic contact insertion
-/

@[expose] public section

open Equiv QED.WickModel QED.Graded QED.PowerCounting
open scoped Classical
open Relation

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind}
variable (v : Fin N) (hv : κ v = .fermionCt) (C : Contraction nf na κ)

/-- Internal fermion lines retain their starting vertices under the contact replacement. -/
def contactFermionLine : FermionLine C ≃ FermionLine (contactGraph v hv C) :=
  Equiv.subtypeEquiv (contactFermion v hv) fun t => by
    rw [← contactSpin_internal (nf := nf) v hv, contactGraph_spin]
    cases C.1.1 (.inr t) <;> rfl

/-- The starting fermion vertex of a transported line has the same label. -/
@[simp] theorem contactFermionLine_val (f : FermionLine C) :
    (contactFermionLine v hv C f).1 = (contactFermion v hv) f.1 := rfl

/-- The ending fermion vertex of a transported line has the same label. -/
@[simp] theorem contactFermionLine_tail (f : FermionLine C) :
    (contactFermionLine v hv C f).tail = (contactFermion v hv) f.tail := by
  have h := contactGraph_spin v hv C (.inr f.1)
  rw [QED.PowerCounting.sigma, contactSpin_internal, contactSpin_internal] at h
  rw [← contactFermionLine_val v hv C f, QED.PowerCounting.sigma] at h
  exact Sum.inr.inj h

/-- The final internal photon slot is paired back with the last external leg. -/
theorem contactGraph_probe_back :
    (contactGraph v hv C).1.2 (.inr (contactNewPhoton κ v)) = .inl (Fin.last na) := by
  have h := (contactGraph v hv C).2 (.inl (Fin.last na))
  rw [contactGraph_probe] at h
  exact h.1

private theorem contactPhoton_key (s : Wick.PhotonSlot κ) :
    Wick.photonKey (contactOldPhoton v hv s) = Wick.photonKey s := rfl

/-- A photon line is transported using its original photon fields. -/
def contactPhotonLineFun (u : PhotonLine C) : PhotonLine (contactGraph v hv C) :=
  ⟨(contactOldPhoton v hv) u.1, by
    obtain ⟨b, hb, hk⟩ := u.2
    refine ⟨(contactOldPhoton v hv) b, ?_, by simpa only [contactPhoton_key] using hk⟩
    simpa only [contactLight_internal, hb] using contactGraph_light v hv C (.inr u.1)⟩

/-- The internal photon lines are exactly the original ones. The new photon
slot pairs with an external leg, and old internal orientations are preserved. -/
def contactPhotonLine : PhotonLine C ≃ PhotonLine (contactGraph v hv C) :=
  Equiv.ofBijective (contactPhotonLineFun v hv C) (by
    constructor
    · intro a b h
      have he : (contactOldPhoton v hv) a.1 = (contactOldPhoton v hv) b.1 := congrArg Subtype.val h
      exact Subtype.ext (Sum.inl.inj ((contactPhoton v hv).injective he))
    · intro a
      obtain ⟨s, hs⟩ := (contactPhoton v hv).surjective a.1
      rcases s with s | _
      · change (contactOldPhoton v hv) s = a.1 at hs
        have hh := contactGraph_light v hv C (.inr s)
        cases he : C.1.2 (.inr s) with
        | inl j =>
          rw [he, contactLight_internal, contactLight_external, hs, photon] at hh
          cases hh
        | inr b =>
          rw [he, contactLight_internal, contactLight_internal, hs, photon] at hh
          have hhead : a.head = (contactOldPhoton v hv) b := Sum.inr.inj hh
          have hk := key_lt a
          rw [← hs, hhead, contactPhoton_key, contactPhoton_key] at hk
          exact ⟨⟨s, b, he, hk⟩, Subtype.ext hs⟩
      · change contactNewPhoton κ v = a.1 at hs
        have hh := photon a
        rw [← hs, contactGraph_probe_back] at hh
        cases hh)

/-- The starting photon slot of a transported internal line is the original slot. -/
@[simp] theorem contactPhotonLine_val (u : PhotonLine C) :
    (contactPhotonLine v hv C u).1 = (contactOldPhoton v hv) u.1 := rfl

/-- The terminating photon slot of a transported internal line is the original slot. -/
@[simp] theorem contactPhotonLine_head (u : PhotonLine C) :
    (contactPhotonLine v hv C u).head = (contactOldPhoton v hv) u.head := by
  have h := contactGraph_light v hv C (.inr u.1)
  rw [contactLight_internal, photon, contactLight_internal,
    ← contactPhotonLine_val v hv C u, photon] at h
  exact Sum.inr.inj h

/-- All internal lines correspond under the contact replacement. -/
def contactLine : Line C ≃ Line (contactGraph v hv C) :=
  Equiv.sumCongr (contactFermionLine v hv C) (contactPhotonLine v hv C)

/-- The oriented endpoints of each internal line are unchanged. -/
@[simp] theorem contactLine_ends (i : Line C) : (contactLine v hv C i).ends = i.ends := by
  rcases i with f | u
  · change ((contactFermionLine v hv C f).tail.val,
      (contactFermionLine v hv C f).val.val) = _
    rw [contactFermionLine_tail, contactFermionLine_val]
    rfl
  · change ((contactPhotonLine v hv C u).val.1,
      (contactPhotonLine v hv C u).head.1) = _
    rw [contactPhotonLine_val, contactPhotonLine_head]
    rfl

/-- Every internal line retains its frozen numerical label. -/
@[simp] theorem contactLine_label (i : Line C) : (contactLine v hv C i).label = i.label := by
  cases i <;> rfl

/-- Connectivity after deleting corresponding sets of internal lines is unchanged. -/
theorem contactJoined (S : Set (Line (contactGraph v hv C))) (a b : Fin N) :
    Joined (contactGraph v hv C) S a b ↔ Joined C (contactLine v hv C ⁻¹' S) a b := by
  constructor
  · rintro ⟨i, hi, he⟩
    obtain ⟨j, rfl⟩ := (contactLine v hv C).surjective i
    exact ⟨j, hi, by simpa only [contactLine_ends] using he⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨contactLine v hv C i, hi, by simpa only [contactLine_ends] using he⟩

private theorem contactPaths (S : Set (Line (contactGraph v hv C))) :
    Joined (contactGraph v hv C) S = Joined C (contactLine v hv C ⁻¹' S) := by
  funext a b
  exact propext (contactJoined v hv C S a b)

/-- All externally attached fields remain attached after the contact replacement. -/
theorem contactAttached (h : ExternalsAttached C) : ExternalsAttached (contactGraph v hv C) := by
  constructor
  · intro i j he
    have he' := contactGraph_spin v hv C (.inl i)
    rw [contactSpin_external, he, ← contactSpin_external v hv j] at he'
    exact h.1 i j ((contactSpin v hv nf).injective he').symm
  · intro i j he
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · have he' := contactGraph_light v hv C (.inl i)
      rw [contactLight_external, he] at he'
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · rw [← contactLight_external v hv j] at he'
        exact h.2 i j (Sum.inl.inj ((contactLight v hv na).injective he')).symm
      · rw [← contactLight_new_external v hv] at he'
        have he'' := (contactLight v hv na).injective he'
        cases he''
    · rw [contactGraph_probe] at he
      cases he

/-- The kinetic contact replacement preserves one-particle irreducibility. -/
theorem contactOnePI (h : IsOnePI C) : IsOnePI (contactGraph v hv C) := by
  refine ⟨contactAttached v hv C h.1, ?_, ?_⟩
  · intro a b
    rw [contactPaths v hv C, Set.preimage_empty]
    exact h.2.1 a b
  · intro i
    obtain ⟨j, rfl⟩ := (contactLine v hv C).surjective i
    unfold IsBridge
    simp only [not_not, contactLine_ends, contactPaths]
    have he : contactLine v hv C ⁻¹' {contactLine v hv C j} = {j} := by
      ext k
      simp [(contactLine v hv C).injective.eq_iff]
    rw [he]
    exact not_not.mp (h.2.2 j)

/-- A line is a chord precisely when its original line is a chord. -/
theorem contactChord (i : Line C) : IsChord (contactLine v hv C i) ↔ IsChord i := by
  unfold IsChord
  simp only [contactPaths, contactLine_ends, contactLine_label]
  have he : contactLine v hv C ⁻¹' {g | g.label ≤ i.label} =
      {g | g.label ≤ i.label} := by
    ext j
    simp [contactLine_label]
  rw [he]

/-- The number of loop coordinates is unchanged by the kinetic contact replacement. -/
theorem contactLoopCount : loopCount (contactGraph v hv C) = loopCount C := by
  unfold loopCount
  rw [← Finset.card_map (contactLine v hv C).toEmbedding]
  congr 1
  apply Finset.ext
  intro i
  obtain ⟨j, rfl⟩ := (contactLine v hv C).surjective i
  simp [contactChord]

end

end QED.Textbook.Insertion

end
