/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.CoverOpenLine
import QED.WickModel.ThreePointClassificationBasic

/-!
# Photon attachments on the three-vertex open line

The external photon can attach to the open line only at its middle vertex.
The other slots then attach to vertices outside the open line.
-/

public section

namespace QED.TotalProof

open QED.WickModel

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

private theorem no_internal_at_external (f : PhotonLine C) {e : Wick.PhotonSlot κ}
    (he : C.1.2 (.inl 0) = .inr e) (hk : κ e.1 = .gauge) :
    f.1.1 ≠ e.1 ∧ f.head.1 ≠ e.1 := by
  obtain ⟨s, _, hs⟩ := cover_gauge_slot e.1 hk
  have he' := hs e rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact cover_external_slot_ne he f.apply_eq_inr_head (he'.trans (hs _ h).symm)
  · exact cover_external_slot_ne he (cover_photon_pair_symm f.apply_eq_inr_head)
      (he'.trans (hs _ h).symm)

/-- The first vertex cannot carry the external photon when followed by a fermion vertex. -/
theorem cover_first_ne_external (hC : IsOnePI C) {a b : Wick.FermionVertex κ} (hab : a ≠ b)
    (h0 : C.1.1 (.inl 0) = .inr a) (h1 : C.1.1 (.inr a) = .inr b)
    {e : Wick.PhotonSlot κ} (he : C.1.2 (.inl 0) = .inr e) (hk : κ e.1 = .gauge) :
    e.1 ≠ a.1 := by
  intro hea
  have hb : b.1 ≠ a.1 := fun h => hab (Subtype.ext h.symm)
  let f : FermionLine C := ⟨a, by rw [h1]; rfl⟩
  have ht : f.tail = b := by
    apply Sum.inr_injective
    exact f.apply_eq_inr_tail.symm.trans h1
  apply hC.2.2 (.inl f)
  refine isBridge_of_closed' {a.1} ?_ ?_
  · right
    change f.tail.1 ∉ ({a.1} : Set (Fin N)) ∧ a.1 ∈ ({a.1} : Set (Fin N))
    simp [ht, hb]
  · rintro (j | j) hj
    · change j.tail.1 = a.1 ↔ j.1.1 = a.1
      refine iff_of_false (fun h => ?_) (fun h => ?_)
      · have ha : j.tail = a := Subtype.ext h
        have hbad : (.inr j.1 : Fin 1 ⊕ Wick.FermionVertex κ) = .inl 0 :=
          C.1.1.injective (by rw [j.apply_eq_inr_tail, ha, h0])
        cases hbad
      · exact hj (congrArg Sum.inl (Subtype.ext (Subtype.ext h)))
    · obtain ⟨h₁, h₂⟩ := no_internal_at_external j he hk
      change j.1.1 = a.1 ↔ j.head.1 = a.1
      exact iff_of_false (fun h => h₁ (h.trans hea.symm)) (fun h => h₂ (h.trans hea.symm))

/-- The last vertex cannot carry the external photon when preceded by a fermion vertex. -/
theorem cover_last_ne_external (hC : IsOnePI C) {b c : Wick.FermionVertex κ} (hbc : b ≠ c)
    (h1 : C.1.1 (.inr b) = .inr c) (h0 : C.1.1 (.inr c) = .inl 0)
    {e : Wick.PhotonSlot κ} (he : C.1.2 (.inl 0) = .inr e) (hk : κ e.1 = .gauge) :
    e.1 ≠ c.1 := by
  intro hec
  have hb : b.1 ≠ c.1 := fun h => hbc (Subtype.ext h)
  let f : FermionLine C := ⟨b, by rw [h1]; rfl⟩
  have ht : f.tail = c := by
    apply Sum.inr_injective
    exact f.apply_eq_inr_tail.symm.trans h1
  apply hC.2.2 (.inl f)
  refine isBridge_of_closed' {c.1} ?_ ?_
  · left
    change f.tail.1 ∈ ({c.1} : Set (Fin N)) ∧ b.1 ∉ ({c.1} : Set (Fin N))
    simp [ht, hb]
  · rintro (j | j) hj
    · change j.tail.1 = c.1 ↔ j.1.1 = c.1
      refine iff_of_false (fun h => ?_) (fun h => ?_)
      · have hc : j.tail = c := Subtype.ext h
        have hb' : j.1 = b := Sum.inr_injective
          (C.1.1.injective (by rw [j.apply_eq_inr_tail, hc, h1]))
        exact hj (congrArg Sum.inl (Subtype.ext hb'))
      · have hc : j.1 = c := Subtype.ext h
        have hbad : (.inr j.tail : Fin 1 ⊕ Wick.FermionVertex κ) = .inl 0 :=
          j.apply_eq_inr_tail.symm.trans (by rw [hc, h0])
        cases hbad
    · obtain ⟨h₁, h₂⟩ := no_internal_at_external j he hk
      change j.1.1 = c.1 ↔ j.head.1 = c.1
      exact iff_of_false (fun h => h₁ (h.trans hec.symm)) (fun h => h₂ (h.trans hec.symm))

/-- A non-external slot on a three-slot open line has an outside partner. -/
theorem cover_open_slot_partner (hC : IsOnePI C) {A : Set (Fin N)} {v : Fin N}
    (hv : v ∉ A) (hn : ∀ a b : Wick.FermionVertex κ,
      C.1.1 (.inr a) = .inr b → (a.1 ∈ A ↔ b.1 ∈ A))
    (hc : coverPhotonCount κ A = 3) {s e : Wick.PhotonSlot κ} (hs : s.1 ∈ A)
    (hse : s ≠ e) (he : C.1.2 (.inl 0) = .inr e) :
    ∃ t : Wick.PhotonSlot κ, t.1 ∉ A ∧ C.1.2 (.inr s) = .inr t := by
  obtain ⟨i, j, x, y, hij, hi, hj, hx, hy, hix, hjy⟩ :=
    cover_exists_two_photons hC A hs hv hn
  by_cases hsi : s = i
  · exact ⟨x, hx, hsi.symm ▸ hix⟩
  by_cases hsj : s = j
  · exact ⟨y, hy, hsj.symm ▸ hjy⟩
  cases ht : C.1.2 (.inr s) with
  | inl z =>
    rw [Subsingleton.elim z 0] at ht
    have hh := (C.2 (.inr s)).1
    rw [ht, he] at hh
    exact (hse (Sum.inr_injective hh.symm)).elim
  | inr t =>
    refine ⟨t, fun hta => ?_, rfl⟩
    classical
    let liftSlot (a : Wick.PhotonSlot κ) (ha : a.1 ∈ A) :
        {z : Wick.PhotonSlot κ // z.1 ∈ A} := ⟨a, ha⟩
    have hst : s ≠ t := fun h => (C.2 (.inr s)).2 (ht.trans (congrArg Sum.inr h.symm))
    have hti : t ≠ i := fun h => by
      have hh := cover_photon_pair_symm ht
      rw [h, hix] at hh
      exact hx (Sum.inr_injective hh ▸ hs)
    have htj : t ≠ j := fun h => by
      have hh := cover_photon_pair_symm ht
      rw [h, hjy] at hh
      exact hy (Sum.inr_injective hh ▸ hs)
    let I := liftSlot i hi
    let J := liftSlot j hj
    let S := liftSlot s hs
    let T := liftSlot t hta
    have H (a b : {z : Wick.PhotonSlot κ // z.1 ∈ A}) (h : a.1 ≠ b.1) : a ≠ b :=
      fun q => h (congrArg Subtype.val q)
    have hb := Finset.card_le_univ ({I, J, S, T} : Finset _)
    rw [cover_card_photonSlot (κ := κ) A, hc] at hb
    simp [H I J hij, H I S (Ne.symm hsi), H I T hti.symm, H J S (Ne.symm hsj), H J T htj.symm,
      H S T hst] at hb

end QED.TotalProof

end
