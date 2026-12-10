/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.CoverCases
import QED.ChainProof.SetCLinkClassWalk

/-!
# The open line of order three

The line consists of three gauge vertices in their fermion pairing order.
-/

public section

namespace QED.TotalProof

open QED.WickModel

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

/-- A gauge vertex has exactly one photon slot. -/
theorem cover_gauge_slot (v : Fin N) (hv : κ v = .gauge) :
    ∃ s : Wick.PhotonSlot κ, s.1 = v ∧ ∀ t : Wick.PhotonSlot κ, t.1 = v → t = s := by
  let s : Wick.PhotonSlot κ := ⟨v, ⟨0, by simp [hv, Wick.VertexKind.photonSlots]⟩⟩
  refine ⟨s, rfl, ?_⟩
  rintro ⟨w, j⟩ h
  change w = v at h
  subst w
  have hj : (j : ℕ) < (κ v).photonSlots := j.isLt
  have hb : (κ v).photonSlots = 1 := by rw [hv]; rfl
  have he : j = s.2 := Fin.ext (by change j.val = 0; omega)
  cases he
  rfl

/-- At order three the open line is exactly a walk of three gauge vertices. -/
theorem cover_open_three (hC : IsOnePI C) (hF : ¬ IsFurry C) (g : Graded.Grading κ)
    {v : Fin N} (hv : v ∉ coverOpen C) (ho : coverOrder g (coverOpen C) = 3) :
    ∃ a b c : Wick.FermionVertex κ, κ a.1 = .gauge ∧ κ b.1 = .gauge ∧ κ c.1 = .gauge ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      C.1.1 (.inl 0) = .inr a ∧ C.1.1 (.inr a) = .inr b ∧ C.1.1 (.inr b) = .inr c ∧
      C.1.1 (.inr c) = .inl 0 ∧ coverOpen C = {a.1, b.1, c.1} := by
  classical
  have hl := cover_open_count_ge_three hC hF hv
  have hu := cover_photonCount_le_order g (coverOpen C)
  have hp : coverPhotonCount κ (coverOpen C) = 3 := by omega
  have hG := cover_all_gauge_of_order_eq_slots g
    (fun _ => cover_cycle_ne_photonCt) (ho.trans hp.symm)
  obtain ⟨L, ov, H⟩ := ChainProof.SetCLink.exists_openLine (Nat.zero_lt_of_lt v.isLt) C
  have hm : (Finset.univ.image (fun i : Fin L => ov i)) = coverVertices (coverOpen C) := by
    ext x
    rw [Finset.mem_image, cover_mem_vertices]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨ov i, H.isFV i i.isLt⟩, rfl, H.onCycle i i.isLt _ rfl⟩
    · rintro ⟨w, rfl, hw⟩
      obtain ⟨i, hi, he⟩ := H.cover w hw
      exact ⟨⟨i, hi⟩, he.symm⟩
  have hL : L = 3 := by
    have hc := (cover_photonCount_eq_card hG).symm.trans hp
    rw [← hm, Finset.card_image_of_injective _ (fun i j h =>
      Fin.ext (H.inj i j i.isLt j.isLt h)), Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  let a : Wick.FermionVertex κ := ⟨ov 0, H.isFV 0 (by omega)⟩
  let b : Wick.FermionVertex κ := ⟨ov 1, H.isFV 1 (by omega)⟩
  let c : Wick.FermionVertex κ := ⟨ov 2, H.isFV 2 (by omega)⟩
  have ma : a.1 ∈ coverOpen C := cover_mem_cycle.mpr (H.onCycle 0 (by omega) a rfl)
  have mb : b.1 ∈ coverOpen C := cover_mem_cycle.mpr (H.onCycle 1 (by omega) b rfl)
  have mc : c.1 ∈ coverOpen C := cover_mem_cycle.mpr (H.onCycle 2 (by omega) c rfl)
  refine ⟨a, b, c, hG _ ma, hG _ mb, hG _ mc, ?_, ?_, ?_, H.start (by omega) a rfl,
    H.step 0 (by omega) a b rfl rfl, H.step 1 (by omega) b c rfl rfl,
    H.stop 2 (by omega) c rfl, ?_⟩
  · intro h
    have := H.inj 0 1 (by omega) (by omega) (congrArg Subtype.val h)
    omega
  · intro h
    have := H.inj 1 2 (by omega) (by omega) (congrArg Subtype.val h)
    omega
  · intro h
    have := H.inj 0 2 (by omega) (by omega) (congrArg Subtype.val h)
    omega
  · ext t
    rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro ht
      rw [← cover_mem_vertices, ← hm, Finset.mem_image] at ht
      obtain ⟨i, _, rfl⟩ := ht
      have hi := i.isLt
      have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      change ov i = ov 0 ∨ ov i = ov 1 ∨ ov i = ov 2
      rcases this with h | h | h <;> simp [h]
    · rintro (rfl | rfl | rfl)
      · exact ma
      · exact mb
      · exact mc

end QED.TotalProof

end
