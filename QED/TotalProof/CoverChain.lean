/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.CoverInsertions

/-!
# The pairing of two order-two insertions

With two insertions, a photon from each end of the open line attaches to a
different insertion. The remaining two insertion slots pair with each other.
-/

public section

namespace QED.TotalProof

open QED.WickModel

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

private theorem other_crossing (hC : IsOnePI C)
    {v : Fin N} (hv : v ∉ coverOpen C) (x : Wick.PhotonSlot κ) :
    ∃ p q : Wick.PhotonSlot κ, p ≠ x ∧ p.1 ∈ coverComponent C v ∧
      q.1 ∉ coverComponent C v ∧ C.1.2 (.inr p) = .inr q := by
  obtain ⟨i, j, s, t, hij, hi, hj, hs, ht, his, hjt⟩ := cover_component_two_photons hC hv
  by_cases h : i = x
  · exact ⟨j, t, fun e => hij (h.trans e.symm), hj, ht, hjt⟩
  · exact ⟨i, s, h, hi, hs, his⟩

/-- Two order-two components force a photon between them and one to each end. -/
theorem cover_chain_slots (hC : IsOnePI C)
    {v w : Fin N} (hv : v ∉ coverOpen C) (hw : w ∉ coverOpen C)
    (hd : Disjoint (coverComponent C v) (coverComponent C w))
    (hall : coverComponent C v ∪ coverComponent C w = (coverOpen C)ᶜ)
    (hcount : coverPhotonCount κ (coverComponent C v) ≤ 2)
    {sa sc e x y : Wick.PhotonSlot κ}
    (hopen : ∀ s : Wick.PhotonSlot κ, s.1 ∈ coverOpen C → s = sa ∨ s = sc ∨ s = e)
    (hsa : sa.1 ∈ coverOpen C) (hsc : sc.1 ∈ coverOpen C)
    (he : C.1.2 (.inl 0) = .inr e)
    (hax : C.1.2 (.inr sa) = .inr x) (hcy : C.1.2 (.inr sc) = .inr y)
    (hxy : x ≠ y) (hx : x.1 ∈ coverComponent C v) (hny : y.1 ∉ coverOpen C) :
    ∃ p q : Wick.PhotonSlot κ, p ≠ x ∧ q ≠ y ∧
      p.1 ∈ coverComponent C v ∧ q.1 ∈ coverComponent C w ∧ y.1 ∈ coverComponent C w ∧
      C.1.2 (.inr p) = .inr q := by
  classical
  let A := coverComponent C v
  let B := coverComponent C w
  have splitOff {t : Fin N} (ht : t ∉ coverOpen C) : t ∈ A ∨ t ∈ B := by
    have hc : t ∈ (coverOpen C)ᶜ := ht
    rw [← hall] at hc
    exact hc
  have disjoint {t : Fin N} : t ∈ A → t ∈ B → False :=
    fun ha hb => Set.disjoint_left.mp hd ha hb
  have nyA : y.1 ∉ A := by
    intro hy
    obtain ⟨i, _, j, _, _, hi, _, hj, _, hij, _⟩ := cover_component_two_photons hC hw
    have hn (r s : Wick.PhotonSlot κ) (hrs : C.1.2 (.inr r) = .inr s) (hns : s.1 ∉ B) :
        j ≠ r := by
      intro h
      have hh := cover_photon_pair_symm hij
      rw [h, hrs] at hh
      exact hns (show s.1 ∈ B from (Sum.inr_injective hh).symm ▸ hi)
    have hnx := hn x sa (cover_photon_pair_symm hax)
      (fun h => cover_component_subset_compl hw h hsa)
    have hny' := hn y sc (cover_photon_pair_symm hcy)
      (fun h => cover_component_subset_compl hw h hsc)
    by_cases hjO : j.1 ∈ coverOpen C
    · rcases hopen j hjO with h | h | h
      · exact hn sa x hax (disjoint hx) h
      · exact hn sc y hcy (disjoint hy) h
      · exact cover_external_slot_ne he (cover_photon_pair_symm hij) h.symm
    · have hjA := (splitOff hjO).resolve_right hj
      exact (cover_slot_eq_of_count_le_two hcount hx hy hjA hxy).elim hnx hny'
  have hyB := (splitOff hny).resolve_left nyA
  obtain ⟨p, q, hpx, hp, hnq, hpq⟩ := other_crossing hC hv x
  have hpO := cover_component_subset_compl hv hp
  have hqO : q.1 ∉ coverOpen C := by
    intro hq
    have hunique {t : Wick.PhotonSlot κ} (ht : C.1.2 (.inr t) = .inr q) : p = t :=
      Sum.inr_injective (C.1.2.injective (hpq.trans ht.symm))
    rcases hopen q hq with rfl | rfl | rfl
    · exact hpx (hunique (cover_photon_pair_symm hax))
    · exact disjoint (show y.1 ∈ A from hunique (cover_photon_pair_symm hcy) ▸ hp) hyB
    · exact cover_external_slot_ne he (cover_photon_pair_symm hpq) rfl
  have hqy : q ≠ y := by
    intro h
    have hh : p = sc := Sum.inr_injective (C.1.2.injective (hpq.trans (h ▸ hcy.symm)))
    exact hpO (hh.symm ▸ hsc)
  exact ⟨p, q, hpx, hqy, hp, (splitOff hqO).resolve_left hnq, hyB, hpq⟩

end QED.TotalProof

end
