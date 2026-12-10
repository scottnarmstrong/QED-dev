/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.CoverCycles
public import QED.Frozen.ThreeLoop.IsSetC

/-!
# Order bounds for the cases of the cover

The open line has graded order three or five if there is another component.
A component of order two is a level-zero photon counterterm or a two-vertex bubble.
-/

public section

namespace QED.TotalProof

open QED.WickModel

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

/-- A component and any other component off the open line have additive order. -/
theorem cover_component_pair_order_le (g : Graded.Grading κ) {v w : Fin N}
    (hv : v ∉ coverOpen C) (hw : w ∉ coverOpen C)
    (hd : Disjoint (coverComponent C v) (coverComponent C w)) :
    coverOrder g (coverComponent C v) + coverOrder g (coverComponent C w) ≤
      coverOrder g (coverOpen C)ᶜ := by
  rw [← cover_order_union g hd]
  exact cover_order_mono g (Set.union_subset
    (cover_component_subset_compl hv) (cover_component_subset_compl hw))

/-- The order on the open line is odd and, off set (e), is either three or five. -/
theorem cover_open_order_cases (hC : IsOnePI C) (hF : ¬ IsFurry C) (g : Graded.Grading κ)
    (hg : Graded.gradedOrder κ g = 7) {v : Fin N} (hv : v ∉ coverOpen C) :
    coverOrder g (coverOpen C) = 3 ∨ coverOrder g (coverOpen C) = 5 := by
  have hc := (cover_component_order_ge_two hC g hv).trans
    (cover_order_mono g (cover_component_subset_compl hv))
  have ho := cover_open_count_ge_three hC hF hv
  have hp := cover_odd_open_count hF
  rw [Nat.odd_iff] at hp
  have ht := cover_order_compl g (coverOpen C)
  obtain ⟨k, hk⟩ := cover_order_eq_slots_add_twice g (coverOpen C)
  omega

/-- A non-gauge, non-photon-counterterm vertex makes the order strictly exceed the slots. -/
theorem cover_all_gauge_of_order_eq_slots (g : Graded.Grading κ) {A : Set (Fin N)}
    (hP : ∀ v ∈ A, κ v ≠ .photonCt) (he : coverOrder g A = coverPhotonCount κ A) :
    ∀ v ∈ A, κ v = .gauge := by
  classical
  intro v hv
  by_contra hn
  have hb (w : Fin N) : (κ w).photonSlots ≤ coverVertexOrder g w := by
    have := cover_photonCount_le_order g ({w} : Set (Fin N))
    have hw : coverVertices ({w} : Set (Fin N)) = {w} := by ext; simp
    simpa [coverPhotonCount, coverOrder, hw] using this
  have hl := cover_slots_add_two_le g hn (hP v hv)
  have hc : coverPhotonCount κ A < coverOrder g A :=
    Finset.sum_lt_sum (fun w _ => hb w) ⟨v, cover_mem_vertices.mpr hv, by omega⟩
  omega

/-- On a gauge-only set, every vertex contributes one photon slot. -/
theorem cover_photonCount_eq_card {A : Set (Fin N)} (h : ∀ v ∈ A, κ v = .gauge) :
    coverPhotonCount κ A = (coverVertices A).card := by
  unfold coverPhotonCount
  calc
    _ = ∑ _v ∈ coverVertices A, (1 : ℕ) :=
      Finset.sum_congr rfl fun v hv => by rw [h v (cover_mem_vertices.mp hv)]; rfl
    _ = _ := by simp

/-- A gauge-only cycle with two slots consists of two distinct paired fermion vertices. -/
private theorem cover_two_gauge_cycle {z : Wick.FermionVertex κ}
    (hz : z.1 ∉ coverOpen C)
    (hG : ∀ v ∈ coverCycle C (.inr z), κ v = .gauge)
    (hc : coverPhotonCount κ (coverCycle C (.inr z)) = 2) :
    ∃ u w : Wick.FermionVertex κ, κ u.1 = .gauge ∧ κ w.1 = .gauge ∧ u ≠ w ∧
      C.1.1 (.inr u) = .inr w ∧ C.1.1 (.inr w) = .inr u ∧
      coverCycle C (.inr z) = {u.1, w.1} := by
  classical
  let A := coverCycle C (.inr z)
  have hcard : (coverVertices A).card = 2 := (cover_photonCount_eq_card hG).symm.trans hc
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp hcard
  have hA : A = {a, b} := by
    ext x
    rw [← cover_mem_vertices, hs]
    simp
  have hza : a ∈ A := by rw [hA]; simp
  have hzb : b ∈ A := by rw [hA]; simp
  let u : Wick.FermionVertex κ := ⟨a, cover_cycle_ne_photonCt hza⟩
  let w : Wick.FermionVertex κ := ⟨b, cover_cycle_ne_photonCt hzb⟩
  have huv : u ≠ w := fun h => hab (congrArg Subtype.val h)
  have hcu := (cover_mem_cycle (v := u)).mp hza
  have hcw := (cover_mem_cycle (v := w)).mp hzb
  have hcuw := hcu.symm.trans hcw
  have hstep (v : Wick.FermionVertex κ) (hv : v.1 ∈ A) :
      C.1.1 (.inr v) = .inr u ∨ C.1.1 (.inr v) = .inr w := by
    have hs := (cover_mem_cycle.mp hv).apply_right
    cases e : C.1.1 (.inr v) with
    | inl i =>
      rw [e, Subsingleton.elim i 0] at hs
      exact (hz (cover_mem_cycle.mpr hs.symm)).elim
    | inr x =>
      rw [e] at hs
      have hmem : x.1 ∈ A := cover_mem_cycle.mpr hs
      rw [hA] at hmem
      rcases (show x.1 = a ∨ x.1 = b from by simpa using hmem) with h | h
      · exact Or.inl (congrArg Sum.inr (Subtype.ext h))
      · exact Or.inr (congrArg Sum.inr (Subtype.ext h))
  have hu : C.1.1 (.inr u) = .inr w :=
    (hstep u hza).resolve_left (fun h => huv (Sum.inr_injective (hcuw.eq_of_left h)))
  have hw : C.1.1 (.inr w) = .inr u :=
    (hstep w hzb).resolve_right (fun h => huv (Sum.inr_injective (hcuw.eq_of_right h)))
  exact ⟨u, w, hG a hza, hG b hzb, huv, hu, hw, hA⟩

/-- The shape of a component of order two. -/
theorem cover_component_order_two (hC : IsOnePI C) (g : Graded.Grading κ)
    {v : Fin N} (hv : v ∉ coverOpen C) (ho : coverOrder g (coverComponent C v) = 2) :
    (∃ h : κ v = .photonCt, g ⟨v, by simp [h]⟩ = 0 ∧ coverComponent C v = {v}) ∨
    (∃ u w : Wick.FermionVertex κ, κ u.1 = .gauge ∧ κ w.1 = .gauge ∧ u ≠ w ∧
      C.1.1 (.inr u) = .inr w ∧ C.1.1 (.inr w) = .inr u ∧
      coverComponent C v = {u.1, w.1}) := by
  classical
  by_cases hk : κ v = .photonCt
  · have he : coverComponent C v = {v} := by simp [coverComponent, hk]
    have hs : coverVertices ({v} : Set (Fin N)) = {v} := by ext; simp
    rw [he, coverOrder, hs, Finset.sum_singleton] at ho
    have hn : κ v ≠ .gauge := by simp [hk]
    rw [coverVertexOrder, dite_eq_right hn, hk] at ho
    change 2 + 2 * g ⟨v, hn⟩ = 2 at ho
    exact Or.inl ⟨hk, by omega, he⟩
  · have he : coverComponent C v = coverCycle C (.inr ⟨v, hk⟩) := by
      simp [coverComponent, hk]
    obtain ⟨s, t, _, _, hne, hs, ht, _, _, _, _⟩ := cover_component_two_photons hC hv
    have hlow := cover_two_le_photonCount hs ht hne
    have hhigh := cover_photonCount_le_order g (coverComponent C v)
    have hcount : coverPhotonCount κ (coverComponent C v) = 2 := by omega
    rw [he] at ho hcount ⊢
    exact Or.inr (cover_two_gauge_cycle hv
      (cover_all_gauge_of_order_eq_slots g (fun _ => cover_cycle_ne_photonCt)
        (ho.trans hcount.symm)) hcount)

/-- An order-two complement puts the contraction in set (c). -/
theorem cover_setC_of_compl_order_two (hC : IsOnePI C) (g : Graded.Grading κ)
    {v : Fin N} (hv : v ∉ coverOpen C) (ho : coverOrder g (coverOpen C)ᶜ = 2) :
    ThreeLoop.IsSetC C g := by
  classical
  have hsub := cover_component_subset_compl hv
  have hc := cover_component_order_ge_two hC g hv
  have hle := cover_order_mono g hsub
  have he : coverOrder g (coverComponent C v) = 2 := by omega
  have hA := cover_eq_of_order_eq g hsub (he.trans ho.symm)
  rcases cover_component_order_two hC g hv he with ⟨hk, hlevel, hs⟩ |
    ⟨u, w, hu, hw, huw, hσu, hσw, hs⟩
  · have hnot (t : Fin N) (ht : t ≠ v) : t ∈ coverOpen C := by
      by_contra hn
      have hmem : t ∈ (coverOpen C)ᶜ := hn
      rw [← hA, hs] at hmem
      exact ht hmem
    refine ⟨?_, Or.inl ⟨v, hk, fun t => ?_⟩⟩
    · intro t ht
      have e : t.1 = v := by
        by_contra hn
        exact cover_cycle_ne_photonCt (hnot t.1 hn) ht
      simpa only [show t = ⟨v, by simp [hk]⟩ from Subtype.ext e] using hlevel
    · by_cases ht : t = v
      · exact Or.inl ht
      · exact Or.inr (hnot t ht)
  · have hshape (t : Fin N) : t = u.1 ∨ t = w.1 ∨ t ∈ coverOpen C := by
      by_cases ht : t ∈ coverOpen C
      · exact Or.inr (Or.inr ht)
      · have hmem : t ∈ (coverOpen C)ᶜ := ht
        rw [← hA, hs] at hmem
        rcases (show t = u.1 ∨ t = w.1 from by simpa using hmem) with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
    refine ⟨?_, Or.inr (Or.inl ⟨u, w, hu, hw, huw, hσu, hσw, hshape⟩)⟩
    intro t ht
    rcases hshape t.1 with h | h | h
    · simp [h, hu] at ht
    · simp [h, hw] at ht
    · exact (cover_cycle_ne_photonCt h ht).elim

end QED.TotalProof

end
