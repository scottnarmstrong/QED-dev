/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.Frozen.ThreeLoop.IsOpenLineOnly
public import QED.Frozen.Graded.GradedOrder
public import QED.Frozen.WickModel.IsOnePI
import QED.ChainProof.SetCLinkClassWalk
import QED.WickModel.ThreePointClassificationBasic

/-! # Level-one counterterms on the open line -/

public section

namespace QED.TotalProof

open QED.WickModel
open QED.ChainProof.SetCLink (exists_openLine)
open QED.Graded (Grading CtVertex gradedOrder)

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}

private theorem levels_no_photonCt (C : Contraction 1 1 κ)
    (he : ThreeLoop.IsOpenLineOnly C) (t : Fin N) : κ t ≠ .photonCt := by
  obtain ⟨v, rfl, _⟩ := he t
  exact v.2

private theorem levels_two_counterterms_slot_bound (g : Grading κ)
    (hg : gradedOrder κ g = 7) (hno : ∀ t, κ t ≠ .photonCt)
    {t s : CtVertex κ} (hts : t ≠ s) (ht : g t = 1) :
    Fintype.card (Wick.PhotonSlot κ) ≤ 1 := by
  classical
  let d := fun v : Fin N => (κ v).order - (κ v).photonSlots
  have hsplit (v : Fin N) : (κ v).photonSlots + d v = (κ v).order := by
    cases h : κ v <;> simp [h, d, Wick.VertexKind.photonSlots, Wick.VertexKind.order]
  have hct (v : CtVertex κ) : d v.1 = 2 := by
    have hg' := v.2
    have hp := hno v.1
    cases h : κ v.1 <;> simp_all [d, Wick.VertexKind.photonSlots, Wick.VertexKind.order]
  have hne : t.1 ≠ s.1 := fun e => hts (Subtype.ext e)
  have hd : 4 ≤ ∑ v, d v := by
    calc
      4 = ∑ v ∈ ({t.1, s.1} : Finset (Fin N)), d v := by simp [hne, hct]
      _ ≤ ∑ v, d v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hl : 2 ≤ ∑ v : CtVertex κ, 2 * g v := by
    simpa [ht] using
      (Finset.single_le_sum (f := fun v : CtVertex κ => 2 * g v)
        (fun v _ => Nat.zero_le _) (Finset.mem_univ t))
  have hs : (∑ v, (κ v).photonSlots) + ∑ v, d v = ∑ v, (κ v).order := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => hsplit v
  change Fintype.card (Σ v : Fin N, Fin (κ v).photonSlots) ≤ 1
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  unfold gradedOrder at hg
  omega

private theorem levels_no_internal_photon (C : Contraction 1 1 κ)
    (hC : IsOnePI C) (hcard : Fintype.card (Wick.PhotonSlot κ) ≤ 1) :
    IsEmpty (PhotonLine C) := by
  have : Subsingleton (Wick.PhotonSlot κ) := Fintype.card_le_one_iff_subsingleton.mp hcard
  obtain ⟨s, hs⟩ : ∃ s, C.1.2 (.inl 0) = .inr s := by
    rcases h : C.1.2 (.inl 0) with i | s
    · exact (hC.1.2 0 i h).elim
    · exact ⟨s, rfl⟩
  refine ⟨fun f => ?_⟩
  have e := f.apply_eq_inr_head
  rw [Subsingleton.elim f.1 s, ← hs, (C.2 _).1] at e
  exact Sum.inl_ne_inr e

private theorem levels_first_fermion_bridge (C : Contraction 1 1 κ)
    {a b : Wick.FermionVertex κ} (hab : a ≠ b)
    (hstart : C.1.1 (.inl 0) = .inr a)
    (hstep : C.1.1 (.inr a) = .inr b) [IsEmpty (PhotonLine C)] :
    ∃ f : Line C, IsBridge f := by
  let f : FermionLine C := ⟨a, by rw [hstep]; rfl⟩
  refine ⟨.inl f, isBridge_of_closed' {a.1} ?_ ?_⟩
  · have hb : f.tail = b := FermionLine.tail_eq hstep
    right
    change f.tail.1 ≠ a.1 ∧ a.1 = a.1
    rw [hb]
    exact ⟨fun e => hab (Subtype.ext e.symm), rfl⟩
  · intro l hl
    cases l with
    | inr g => exact isEmptyElim g
    | inl g =>
      change g.tail.1 = a.1 ↔ g.1.1 = a.1
      constructor
      · intro e
        have htail : g.tail = a := Subtype.ext e
        have he := g.apply_eq_inr_tail
        rw [htail] at he
        exact (Sum.inr_ne_inl (C.1.1.injective (he.trans hstart.symm))).elim
      · intro e
        exact (hl (congrArg Sum.inl (Subtype.ext (Subtype.ext e)))).elim

/-- A level-one counterterm in a 1PI set (e) contraction is its only counterterm. -/
theorem level_ne_one_of_isOpenLineOnly {N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction 1 1 κ) (g : Graded.Grading κ) (hg : Graded.gradedOrder κ g = 7)
    (hC : IsOnePI C) (he : ThreeLoop.IsOpenLineOnly C)
    (hne : ¬ ∃ t₀ : Graded.CtVertex κ, g t₀ = 1 ∧ ∀ t : Graded.CtVertex κ, t = t₀) :
    ∀ t : Graded.CtVertex κ, g t ≠ 1 := by
  classical
  intro t ht
  obtain ⟨s, hs⟩ : ∃ s : CtVertex κ, s ≠ t := by
    by_contra! h
    exact hne ⟨t, ht, h⟩
  have hno := levels_no_photonCt C he
  have : IsEmpty (PhotonLine C) :=
    levels_no_internal_photon C hC (levels_two_counterterms_slot_bound g hg hno hs.symm ht)
  obtain ⟨L, ov, hol⟩ := exists_openLine t.1.pos C
  have covered (x : Fin N) : ∃ i < L, x = ov i := by
    obtain ⟨v, hv, hc⟩ := he x
    rw [← hv]
    exact hol.cover v hc
  obtain ⟨i, hi, hit⟩ := covered t.1
  obtain ⟨j, hj, hjs⟩ := covered s.1
  have hneij : i ≠ j := by
    intro e
    exact hs (Subtype.ext (hjs.trans (e ▸ hit.symm)))
  have hL : 1 < L := by omega
  let a : Wick.FermionVertex κ := ⟨ov 0, hno _⟩
  let b : Wick.FermionVertex κ := ⟨ov 1, hno _⟩
  have hab : a ≠ b := fun e => by
    have h := hol.inj 0 1 (by omega) hL (congrArg Subtype.val e)
    omega
  obtain ⟨f, hf⟩ := levels_first_fermion_bridge C hab (hol.start (by omega) a rfl)
    (hol.step 0 hL a b rfl rfl)
  exact hC.2.2 f hf

end QED.TotalProof

end
