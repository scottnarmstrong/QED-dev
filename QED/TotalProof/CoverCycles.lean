/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.CoverCuts
public import QED.TotalProof.CoverOrder
public import QED.Frozen.ThreeLoop.IsOpenLineOnly

/-!
# Fermion cycles in the order-seven cover

The fermion cycles and the individual photon counterterms furnish vertex cuts.
Their graded orders are controlled by the distinct crossing photon slots.
-/

public section

namespace QED.TotalProof

open QED.WickModel

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

/-- The vertices belonging to the fermion cycle of a specified field. -/
@[expose] def coverCycle (C : Contraction 1 1 κ) (z : Fin 1 ⊕ Wick.FermionVertex κ) :
    Set (Fin N) :=
  {v | ∃ w : Wick.FermionVertex κ, w.1 = v ∧ C.1.1.SameCycle z (.inr w)}

/-- The vertices on the open fermion line. -/
abbrev coverOpen (C : Contraction 1 1 κ) : Set (Fin N) := coverCycle C (.inl 0)

/-- At a fermion vertex, cycle membership is the same-cycle relation. -/
theorem cover_mem_cycle {z : Fin 1 ⊕ Wick.FermionVertex κ} {v : Wick.FermionVertex κ} :
    v.1 ∈ coverCycle C z ↔ C.1.1.SameCycle z (.inr v) := by
  constructor
  · rintro ⟨w, hw, h⟩
    rwa [show w = v from Subtype.ext hw] at h
  · exact fun h => ⟨v, rfl, h⟩

/-- Fermion lines preserve cycle membership. -/
theorem cover_cycle_closed (z : Fin 1 ⊕ Wick.FermionVertex κ)
    (a b : Wick.FermionVertex κ) (h : C.1.1 (.inr a) = .inr b) :
    a.1 ∈ coverCycle C z ↔ b.1 ∈ coverCycle C z := by
  rw [cover_mem_cycle, cover_mem_cycle, ← h, Equiv.Perm.sameCycle_apply_right]

/-- Every cycle cut consists exclusively of fermion vertices. -/
theorem cover_cycle_ne_photonCt {z : Fin 1 ⊕ Wick.FermionVertex κ} {v : Fin N}
    (h : v ∈ coverCycle C z) : κ v ≠ .photonCt := by
  obtain ⟨w, rfl, _⟩ := h
  exact w.2

/-- External attachment guarantees a vertex on the open line. -/
theorem cover_open_nonempty (hC : IsOnePI C) : (coverOpen C).Nonempty := by
  cases h : C.1.1 (.inl 0) with
  | inl i => exact (hC.1.1 0 i h).elim
  | inr v =>
    refine ⟨v.1, cover_mem_cycle.mpr ?_⟩
    rw [← h, Equiv.Perm.sameCycle_apply_right]

/-- Distinct fermion cycles give disjoint vertex cuts. -/
theorem cover_cycles_disjoint {z w : Fin 1 ⊕ Wick.FermionVertex κ}
    (h : ¬ C.1.1.SameCycle z w) : Disjoint (coverCycle C z) (coverCycle C w) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, hza⟩ ⟨b, hb, hwb⟩
  have e : a = b := Subtype.ext (ha.trans hb.symm)
  exact h (hza.trans (e ▸ hwb.symm))

/-- The non-open component through a vertex is its closed cycle or its photon counterterm. -/
@[expose] def coverComponent (C : Contraction 1 1 κ) (v : Fin N) : Set (Fin N) :=
  if h : κ v = .photonCt then {v} else coverCycle C (.inr ⟨v, h⟩)

/-- The component contains its defining vertex. -/
theorem cover_mem_component_self (v : Fin N) : v ∈ coverComponent C v := by
  unfold coverComponent
  split
  · rfl
  · exact cover_mem_cycle.mpr .rfl

/-- Every component is closed under internal fermion pairings. -/
theorem cover_component_closed (v : Fin N) (a b : Wick.FermionVertex κ)
    (h : C.1.1 (.inr a) = .inr b) :
    a.1 ∈ coverComponent C v ↔ b.1 ∈ coverComponent C v := by
  unfold coverComponent
  split
  · rename_i hv
    simp only [Set.mem_singleton_iff]
    exact iff_of_false (fun h => a.2 (h.symm ▸ hv)) (fun h => b.2 (h.symm ▸ hv))
  · exact cover_cycle_closed _ a b h

/-- A component through a vertex off the open line lies entirely off the open line. -/
theorem cover_component_subset_compl {v : Fin N} (hv : v ∉ coverOpen C) :
    coverComponent C v ⊆ (coverOpen C)ᶜ := by
  unfold coverComponent
  split
  · simpa only [Set.singleton_subset_iff, Set.mem_compl_iff] using hv
  · rename_i h
    exact Set.disjoint_left.mp (cover_cycles_disjoint
      (fun hc => hv (cover_mem_cycle.mpr hc.symm)))

/-- A component disjoint from the open line must have at least two crossing photons. -/
theorem cover_component_two_photons (hC : IsOnePI C) {v : Fin N} (hv : v ∉ coverOpen C) :
    ∃ s₁ s₂ t₁ t₂ : Wick.PhotonSlot κ, s₁ ≠ s₂ ∧
      s₁.1 ∈ coverComponent C v ∧ s₂.1 ∈ coverComponent C v ∧
      t₁.1 ∉ coverComponent C v ∧ t₂.1 ∉ coverComponent C v ∧
      C.1.2 (.inr s₁) = .inr t₁ ∧ C.1.2 (.inr s₂) = .inr t₂ := by
  obtain ⟨w, hw⟩ := cover_open_nonempty hC
  exact cover_exists_two_photons hC _ (cover_mem_component_self v)
    (fun h => cover_component_subset_compl hv h hw) (cover_component_closed v)

/-- The two crossing photons give a lower bound of two on the component order. -/
theorem cover_component_order_ge_two (hC : IsOnePI C) (g : Graded.Grading κ)
    {v : Fin N} (hv : v ∉ coverOpen C) : 2 ≤ coverOrder g (coverComponent C v) := by
  obtain ⟨s₁, s₂, _, _, hne, h₁, h₂, _, _, _, _⟩ := cover_component_two_photons hC hv
  exact (cover_two_le_photonCount h₁ h₂ hne).trans (cover_photonCount_le_order g _)

/-- The external photon cannot attach to a photon counterterm in a 1PI contraction. -/
theorem cover_external_ne_photonCt (hC : IsOnePI C) {e : Wick.PhotonSlot κ}
    (he : C.1.2 (.inl 0) = .inr e) : κ e.1 ≠ .photonCt := by
  intro hk
  have hn : e.1 ∉ coverOpen C := fun h => cover_cycle_ne_photonCt h hk
  obtain ⟨s, t, u, w, hst, hs, ht, _, _, hsu, htw⟩ := cover_component_two_photons hC hn
  have he' : e.1 ∈ coverComponent C e.1 := cover_mem_component_self _
  have hcount : 3 ≤ coverPhotonCount κ (coverComponent C e.1) :=
    cover_three_le_photonCount he' hs ht (cover_external_slot_ne he hsu)
      (cover_external_slot_ne he htw) hst
  have hvertices : coverVertices (coverComponent C e.1) = {e.1} := by
    ext x
    simp [coverComponent, hk]
  simp [coverPhotonCount, hvertices, hk, Wick.VertexKind.photonSlots] at hcount

/-- The non-open components through two vertices are equal or disjoint. -/
theorem cover_components_eq_or_disjoint (v w : Fin N) :
    coverComponent C v = coverComponent C w ∨
      Disjoint (coverComponent C v) (coverComponent C w) := by
  by_cases hv : κ v = .photonCt
  · rw [coverComponent, dite_eq_left hv]
    by_cases hw : κ w = .photonCt
    · rw [coverComponent, dite_eq_left hw]
      by_cases he : v = w
      · exact Or.inl (congrArg (fun x => ({x} : Set (Fin N))) he)
      · exact Or.inr (Set.disjoint_singleton.mpr he)
    · rw [coverComponent, dite_eq_right hw]
      exact Or.inr (Set.disjoint_singleton_left.mpr
        (fun h => cover_cycle_ne_photonCt h hv))
  · rw [coverComponent, dite_eq_right hv]
    by_cases hw : κ w = .photonCt
    · rw [coverComponent, dite_eq_left hw]
      exact Or.inr (Set.disjoint_singleton_right.mpr
        (fun h => cover_cycle_ne_photonCt h hw))
    · rw [coverComponent, dite_eq_right hw]
      by_cases h : C.1.1.SameCycle (.inr ⟨v, hv⟩) (.inr ⟨w, hw⟩)
      · left
        ext t
        exact ⟨fun ⟨u, hu, hc⟩ => ⟨u, hu, h.symm.trans hc⟩,
          fun ⟨u, hu, hc⟩ => ⟨u, hu, h.trans hc⟩⟩
      · exact Or.inr (cover_cycles_disjoint h)

/-- The closed-fermion photon count plus the open count accounts for all fermion slots. -/
private theorem cover_sum_fermion_slots :
    (∑ v : Wick.FermionVertex κ, (κ v.1).photonSlots) =
      coverPhotonCount κ (coverOpen C) + loopPhotonCount C := by
  classical
  let f : Wick.FermionVertex κ → ℕ := fun v => (κ v.1).photonSlots
  let p : Wick.FermionVertex κ → Prop := fun v => C.1.1.SameCycle (.inl 0) (.inr v)
  let e : Wick.FermionVertex κ ↪ Fin N := ⟨Subtype.val, Subtype.val_injective⟩
  have hm : (Finset.univ.filter p).map e = coverVertices (coverOpen C) := by
    ext v
    rw [Finset.mem_map, cover_mem_vertices]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact exists_congr fun _ => and_comm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p f]
  change (∑ v ∈ Finset.univ.filter p, f v) + loopPhotonCount C = _
  rw [coverPhotonCount, ← hm, Finset.sum_map]
  congr 1

/-- If the closed fermion loops have an even photon count, the open count is odd. -/
theorem cover_odd_open_count (hF : ¬ IsFurry C) :
    Odd (coverPhotonCount κ (coverOpen C)) := by
  classical
  have ht := cover_odd_photonSlot_card C
  rw [Fintype.card_sigma] at ht
  simp only [Fintype.card_fin] at ht
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v => κ v ≠ .photonCt)] at ht
  have he : (∑ v : {v : Fin N // ¬ κ v ≠ .photonCt}, (κ v.1).photonSlots) =
      Fintype.card {v : Fin N // ¬ κ v ≠ .photonCt} * 2 := by
    have h (v : {v : Fin N // ¬ κ v ≠ .photonCt}) : (κ v.1).photonSlots = 2 := by
      rw [not_not.mp v.2]
      rfl
    simp [h]
  rw [he, cover_sum_fermion_slots (C := C)] at ht
  unfold IsFurry at hF
  rw [Nat.odd_iff] at ht hF ⊢
  omega

/-- If any vertex lies outside the open line, the open line has at least three photon slots. -/
theorem cover_open_count_ge_three (hC : IsOnePI C) (hF : ¬ IsFurry C) {v : Fin N}
    (hv : v ∉ coverOpen C) : 3 ≤ coverPhotonCount κ (coverOpen C) := by
  obtain ⟨w, hw⟩ := cover_open_nonempty hC
  obtain ⟨s, t, _, _, hst, hs, ht, _, _, _, _⟩ :=
    cover_exists_two_photons hC _ hw hv (cover_cycle_closed (.inl 0))
  have htwo := cover_two_le_photonCount hs ht hst
  have hodd := cover_odd_open_count hF
  rw [Nat.odd_iff] at hodd
  omega

end QED.TotalProof

end
