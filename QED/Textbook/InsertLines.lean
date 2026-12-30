/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertLabels

/-!
# The lines of the graph after splitting a fermion propagator
-/

@[expose] public section

open Equiv QED.WickModel QED.Graded QED.PowerCounting
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable (f : FermionLine C)

/-- Every original fermion pairing except the one split by the new gauge vertex
is transported to the enlarged set of labels. -/
theorem appendInsertion_spin_other (a : SpinEnds C) (ha : a ≠ .inr f.1) :
    (appendInsertion C f).1.1 (spinAppend nf κ (.inl a)) =
      spinAppend nf κ (.inl (C.1.1 a)) := by
  change (spinAppend nf κ).permCongr (splicePerm C.1.1 (.inr f.1)) _ = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, splice_other C.1.1 ha]

/-- Every old photon pairing is transported to the enlarged set of labels. -/
theorem appendInsertion_light_other (a : Fin na ⊕ Wick.PhotonSlot κ) :
    (appendInsertion C f).1.2 (lightAppend na κ (.inl a)) =
      lightAppend na κ (.inl (C.1.2 a)) := by
  change (lightAppend na κ).permCongr (extendLight C.1.2) _ = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

private theorem oldFermion_injective : Function.Injective (oldFermion (κ := κ)) := by
  intro a b h
  exact Sum.inl.inj ((fermionAppend κ).injective h)

private theorem oldPhoton_injective : Function.Injective (oldPhoton (κ := κ)) := by
  intro a b h
  exact Sum.inl.inj ((photonAppend κ).injective h)

/-- Each original fermion line is still represented by its original unbarred
fermion field; the split line now ends at the inserted vertex. -/
def oldFermionLine (g : FermionLine C) : FermionLine (appendInsertion C f) :=
  ⟨oldFermion g.1, by
    by_cases h : g = f
    · subst g
      rw [appendInsertion_at]
      rfl
    · have ha : (.inr g.1 : SpinEnds C) ≠ .inr f.1 := fun e => h (Subtype.ext (Sum.inr.inj e))
      rw [← spinAppend_internal (nf := nf), appendInsertion_spin_other f _ ha, sigma,
        spinAppend_internal]
      rfl⟩

/-- The additional fermion line starts at the newly inserted gauge vertex. -/
def newFermionLine : FermionLine (appendInsertion C f) :=
  ⟨newFermion κ, by rw [appendInsertion_new]; rfl⟩

/-- The second endpoint of an unsplit fermion line is the same original vertex. -/
theorem oldFermionLine_tail_other (g : FermionLine C) (hg : g ≠ f) :
    (oldFermionLine f g).tail = oldFermion g.tail := by
  have hs := sigma (oldFermionLine f g)
  have ha : (.inr g.1 : SpinEnds C) ≠ .inr f.1 := fun e => hg (Subtype.ext (Sum.inr.inj e))
  rw [show (oldFermionLine f g).1 = oldFermion g.1 by rfl, ← spinAppend_internal (nf := nf),
    appendInsertion_spin_other f _ ha, sigma, spinAppend_internal] at hs
  exact (Sum.inr.inj hs).symm

/-- The second endpoint of the original split line is the new vertex. -/
theorem oldFermionLine_tail_marked :
    (oldFermionLine f f).tail = newFermion κ := by
  have hs := sigma (oldFermionLine f f)
  rw [show (oldFermionLine f f).1 = oldFermion f.1 by rfl, appendInsertion_at] at hs
  exact (Sum.inr.inj hs).symm

/-- The new fermion line joins the new vertex to the old end of the split line. -/
theorem newFermionLine_tail :
    (newFermionLine f).tail = oldFermion f.tail := by
  have hs := sigma (newFermionLine f)
  rw [show (newFermionLine f).1 = newFermion κ by rfl, appendInsertion_new] at hs
  exact (Sum.inr.inj hs).symm

/-- The fermion lines after insertion consist exactly of the original lines and
one additional line. -/
def fermionLineAppend : FermionLine C ⊕ Unit ≃ FermionLine (appendInsertion C f) :=
  Equiv.ofBijective (Sum.elim (oldFermionLine f) (fun _ => newFermionLine f)) (by
    constructor
    · rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (Subtype.ext (oldFermion_injective (congrArg Subtype.val h)))
      · have he : a.1.1.castSucc = Fin.last N := congrArg (fun t => t.1.1) h
        exact (Fin.castSucc_ne_last _ he).elim
      · have he : b.1.1.castSucc = Fin.last N := (congrArg (fun t => t.1.1) h).symm
        exact (Fin.castSucc_ne_last _ he).elim
      · exact congrArg Sum.inr (Subsingleton.elim _ _)
    · intro g
      obtain ⟨a, ha⟩ := (fermionAppend κ).surjective g.1
      rcases a with t | u
      · change oldFermion t = g.1 at ha
        have ht : (C.1.1 (.inr t)).isRight := by
          by_cases h : t = f.1
          · rw [h]
            exact f.2
          · cases he : C.1.1 (.inr t) with
            | inl i =>
              have hs := appendInsertion_spin_other f (.inr t) (fun hx => h (Sum.inr.inj hx))
              rw [spinAppend_internal, ha, he, spinAppend_external] at hs
              have hright := g.2
              rw [hs] at hright
              contradiction
            | inr t => rfl
        exact ⟨.inl ⟨t, ht⟩, Subtype.ext ha⟩
      · exact ⟨.inr (), Subtype.ext ha⟩)

private theorem photonKey_old (a : Wick.PhotonSlot κ) :
    Wick.photonKey (oldPhoton a) = Wick.photonKey a := rfl

/-- Every internal photon line survives with the same orientation, since appending
the final vertex preserves the order of all old photon slots. -/
def oldPhotonLine (u : PhotonLine C) : PhotonLine (appendInsertion C f) :=
  ⟨oldPhoton u.1, by
    obtain ⟨b, hb, hk⟩ := u.2
    refine ⟨oldPhoton b, ?_, by simpa only [photonKey_old] using hk⟩
    have h := appendInsertion_light_other f (.inr u.1)
    simpa only [lightAppend_internal, hb] using h⟩

/-- The endpoint of an original internal photon line keeps its slot and vertex label. -/
theorem oldPhotonLine_head (u : PhotonLine C) :
    (oldPhotonLine f u).head = oldPhoton u.head := by
  have h := appendInsertion_light_other f (.inr u.1)
  rw [lightAppend_internal, photon, lightAppend_internal] at h
  have e := photon (oldPhotonLine f u)
  exact Sum.inr.inj (e.symm.trans h)

private theorem appendPhoton_back :
    (appendInsertion C f).1.2 (.inr (newPhoton κ)) = .inl (Fin.last na) := by
  have h := (appendInsertion C f).2 (.inl (Fin.last na))
  rw [appendInsertion_photon] at h
  exact h.1

/-- The internal photon lines of the inserted graph are exactly its old photon lines;
the additional photon slot is attached to the external photon. -/
def photonLineAppend : PhotonLine C ≃ PhotonLine (appendInsertion C f) :=
  Equiv.ofBijective (oldPhotonLine f) (by
    constructor
    · intro u v h
      exact Subtype.ext (oldPhoton_injective (congrArg Subtype.val h))
    · intro u
      obtain ⟨x, hx⟩ := (photonAppend κ).surjective u.1
      rcases x with a | r
      · change oldPhoton a = u.1 at hx
        cases he : C.1.2 (.inr a) with
        | inl j =>
          have hh := appendInsertion_light_other f (.inr a)
          rw [lightAppend_internal, hx, he, lightAppend_external, photon] at hh
          cases hh
        | inr b =>
          have hh := appendInsertion_light_other f (.inr a)
          rw [lightAppend_internal, hx, he, lightAppend_internal, photon] at hh
          have hhead : u.head = oldPhoton b := Sum.inr.inj hh
          have hk := key_lt u
          rw [← hx, hhead, photonKey_old, photonKey_old] at hk
          exact ⟨⟨a, b, he, hk⟩, Subtype.ext hx⟩
      · change newPhoton κ = u.1 at hx
        have hh := photon u
        rw [← hx, appendPhoton_back] at hh
        cases hh)

/-- Every old graph line has an old-line representative in the split graph. -/
def oldLine : Line C → Line (appendInsertion C f)
  | .inl g => .inl (oldFermionLine f g)
  | .inr u => .inr (oldPhotonLine f u)

/-- The added graph line is the second segment of the split fermion propagator. -/
def newLine : Line (appendInsertion C f) := .inl (newFermionLine f)

/-- The internal lines of the split graph are in bijection with the old lines
and the additional fermion segment. -/
def lineAppend : Line C ⊕ Unit ≃ Line (appendInsertion C f) :=
  (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
    ((Equiv.sumAssoc _ _ _).symm.trans
      (Equiv.sumCongr (fermionLineAppend f) (photonLineAppend f))))

/-- Under the line bijection an old line maps to its representative. -/
theorem lineAppend_old (i : Line C) : lineAppend f (.inl i) = oldLine f i := by
  cases i <;> rfl

/-- Under the line bijection the last label maps to the added segment. -/
theorem lineAppend_new : lineAppend f (.inr ()) = newLine f := rfl

/-- The ends of every unsplit line are the old vertex labels. -/
theorem oldLine_ends_other (i : Line C) (hi : i ≠ .inl f) :
    (oldLine f i).ends = (i.ends.1.castSucc, i.ends.2.castSucc) := by
  rcases i with g | u
  · have hg : g ≠ f := fun h => hi (congrArg Sum.inl h)
    simp only [oldLine, Line.ends, oldFermionLine_tail_other f g hg, oldFermion]
    rfl
  · simp only [oldLine, Line.ends, oldPhotonLine_head, oldPhoton]
    rfl

/-- The split line has its old head but the newly inserted vertex as its tail. -/
theorem oldLine_ends_marked :
    (oldLine f (.inl f)).ends = (Fin.last N, f.1.1.castSucc) := by
  simp only [oldLine, Line.ends, oldFermionLine_tail_marked, newFermion]
  rfl

/-- The new line has the old tail of the split line and the new vertex as its head. -/
theorem newLine_ends :
    (newLine f).ends = (f.tail.1.castSucc, Fin.last N) := by
  simp only [newLine, Line.ends, newFermionLine_tail, oldFermion]
  rfl

/-- Appending the photon on an internal fermion line preserves attachment of all
external fields. -/
theorem appendInsertion_attached (hc : ExternalsAttached C) :
    ExternalsAttached (appendInsertion C f) := by
  constructor
  · intro i j h
    have he := appendInsertion_spin_other f (.inl i) (by simp)
    rw [spinAppend_external, h, ← spinAppend_external (κ := κ) (i := j)] at he
    exact hc.1 i j (Sum.inl.inj ((spinAppend nf κ).injective he)).symm
  · intro i j h
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · have he := appendInsertion_light_other f (.inl i)
      rw [lightAppend_external, h] at he
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · rw [← lightAppend_external (κ := κ) (j := j)] at he
        exact hc.2 i j (Sum.inl.inj ((lightAppend na κ).injective he)).symm
      · rw [← lightAppend_new_external (κ := κ)] at he
        have hx := (lightAppend na κ).injective he
        cases hx
    · rw [appendInsertion_photon] at h
      cases h

end

end QED.Textbook.Insertion

end
