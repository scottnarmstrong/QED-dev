/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.CoverAttachments

/-!
# Photon slots of an order-two insertion

Two distinct slots exhaust either a photon counterterm or a two-vertex bubble.
-/

public section

namespace QED.TotalProof

open QED.WickModel

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

/-- Two distinct slots in a set of photon count at most two exhaust its slots. -/
theorem cover_slot_eq_of_count_le_two {A : Set (Fin N)} (hc : coverPhotonCount κ A ≤ 2)
    {x y s : Wick.PhotonSlot κ} (hx : x.1 ∈ A) (hy : y.1 ∈ A) (hs : s.1 ∈ A) (hne : x ≠ y) :
    s = x ∨ s = y := by
  by_contra! h
  have := cover_three_le_photonCount hs hx hy h.1 h.2 hne
  omega

/-- Two distinct slots of a component of order two give the two insertion witnesses. -/
theorem cover_small_insertion (hC : IsOnePI C) (g : Graded.Grading κ)
    {v : Fin N} (hv : v ∉ coverOpen C) (ho : coverOrder g (coverComponent C v) = 2)
    {x y : Wick.PhotonSlot κ} (hx : x.1 ∈ coverComponent C v)
    (hy : y.1 ∈ coverComponent C v) (hne : x ≠ y) :
    ((κ x.1 = .gauge ∧ κ y.1 = .gauge ∧ x.1 ≠ y.1 ∧
        ∃ u w : Wick.FermionVertex κ, u.1 = x.1 ∧ w.1 = y.1 ∧
          C.1.1 (.inr u) = .inr w ∧ C.1.1 (.inr w) = .inr u) ∨
      (κ x.1 = .photonCt ∧ y.1 = x.1 ∧ y ≠ x)) ∧
    coverComponent C v = {x.1, y.1} := by
  rcases cover_component_order_two hC g hv ho with ⟨hk, _, hA⟩ |
    ⟨u, w, hu, hw, huw, hσu, hσw, hA⟩
  · have hx' : x.1 = v := by simpa [hA] using hx
    have hy' : y.1 = v := by simpa [hA] using hy
    refine ⟨Or.inr ⟨hx' ▸ hk, hy'.trans hx'.symm, hne.symm⟩, ?_⟩
    simp [hA, hx', hy']
  · have gx (s : Wick.PhotonSlot κ) (hs : s.1 ∈ coverComponent C v) :
        κ s.1 = .gauge := by
      rw [hA] at hs
      rcases (show s.1 = u.1 ∨ s.1 = w.1 from by simpa using hs) with h | h
      · exact h.symm ▸ hu
      · exact h.symm ▸ hw
    have hxy : x.1 ≠ y.1 := by
      intro h
      obtain ⟨s, _, hs⟩ := cover_gauge_slot x.1 (gx x hx)
      exact hne ((hs x rfl).trans (hs y h.symm).symm)
    refine ⟨?_, ?_⟩
    · refine Or.inl ⟨gx x hx, gx y hy, hxy, ?_⟩
      rw [hA] at hx hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact (hxy (hx.trans hy.symm)).elim
      · exact ⟨u, w, hx.symm, hy.symm, hσu, hσw⟩
      · exact ⟨w, u, hx.symm, hy.symm, hσw, hσu⟩
      · exact (hxy (hx.trans hy.symm)).elim
    · rw [hA] at hx hy ⊢
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact (hxy (hx.trans hy.symm)).elim
      · rw [hx, hy]
      · rw [hx, hy, Set.pair_comm]
      · exact (hxy (hx.trans hy.symm)).elim

end QED.TotalProof

end
