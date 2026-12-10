/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.CoverChain
public import QED.TotalProof.CoverSetD
public import QED.Frozen.ThreeLoop.IsSetA
public import QED.Frozen.VPChain.IsVPChain
import Mathlib.Tactic.FinCases

/-!
# The 1PI order-seven cover

The open-line-only case is set (e). An open line of order five leaves an
order-two insertion and hence set (c). At open order three, an external photon
off the open line yields set (d). With the external photon on the open line,
its internal photon carries one component for set (a) or two for set (b).
-/

public section

namespace QED.TotalProof

open QED.WickModel

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}

/-- A three-vertex open line with its external photon in the middle gives set (a) or (b). -/
private theorem cover_setA_or_B (C : Contraction 1 1 κ) (g : Graded.Grading κ)
    (hC : IsOnePI C) (hF : ¬ IsFurry C) (hg : Graded.gradedOrder κ g = 7)
    {v : Fin N} (hv : v ∉ coverOpen C) (ho : coverOrder g (coverOpen C) = 3)
    {e : Wick.PhotonSlot κ} (he : C.1.2 (.inl 0) = .inr e) (heO : e.1 ∈ coverOpen C) :
    ThreeLoop.IsSetA C ∨ VPChain.IsVPChain 2 C := by
  classical
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hac, h0, h1, h2, h3, hop⟩ :=
    cover_open_three hC hF g hv ho
  have open_vertex {t : Fin N} (ht : t ∈ coverOpen C) : t = a.1 ∨ t = b.1 ∨ t = c.1 := by
    simpa only [hop, Set.mem_insert_iff, Set.mem_singleton_iff] using ht
  have amb : a.1 ∈ coverOpen C := by simp [hop]
  have cmb : c.1 ∈ coverOpen C := by simp [hop]
  have heG : κ e.1 = .gauge := by
    rcases open_vertex heO with h | h | h <;> rw [h] <;> assumption
  have heb : e.1 = b.1 := by
    rcases open_vertex heO with h | h | h
    · exact (cover_first_ne_external hC hab h0 h1 he heG h).elim
    · exact h
    · exact (cover_last_ne_external hC hbc h2 h3 he heG h).elim
  obtain ⟨sa, hsa, usa⟩ := cover_gauge_slot a.1 ha
  obtain ⟨sc, hsc, usc⟩ := cover_gauge_slot c.1 hc
  obtain ⟨sb, _, usb⟩ := cover_gauge_slot b.1 hb
  have hopen (s : Wick.PhotonSlot κ) (hs : s.1 ∈ coverOpen C) :
      s = sa ∨ s = sc ∨ s = e := by
    rcases open_vertex hs with h | h | h
    · exact Or.inl (usa s h)
    · exact Or.inr (Or.inr ((usb s h).trans (usb e heb).symm))
    · exact Or.inr (Or.inl (usc s h))
  have hsao : sa.1 ∈ coverOpen C := hsa.symm ▸ amb
  have hsco : sc.1 ∈ coverOpen C := hsc.symm ▸ cmb
  have hsae : sa ≠ e := fun h =>
    hab (Subtype.ext (hsa.symm.trans ((congrArg Sigma.fst h).trans heb)))
  have hsce : sc ≠ e := fun h =>
    hbc (Subtype.ext ((heb.symm.trans (congrArg Sigma.fst h.symm)).trans hsc))
  have hscount : coverPhotonCount κ (coverOpen C) = 3 := by
    have := cover_open_count_ge_three hC hF hv
    have := cover_photonCount_le_order g (coverOpen C)
    omega
  obtain ⟨x, hx, hax⟩ :=
    cover_open_slot_partner hC hv (cover_cycle_closed (.inl 0)) hscount hsao hsae he
  obtain ⟨y, hy, hcy⟩ :=
    cover_open_slot_partner hC hv (cover_cycle_closed (.inl 0)) hscount hsco hsce he
  have hxy : x ≠ y := by
    intro h
    have hh : sa = sc := Sum.inr_injective (C.1.2.injective (hax.trans (h ▸ hcy.symm)))
    exact hac (Subtype.ext (hsa.symm.trans ((congrArg Sigma.fst hh).trans hsc)))
  let A := coverComponent C x.1
  have hxA : x.1 ∈ A := cover_mem_component_self _
  by_cases hA : A = (coverOpen C)ᶜ
  · left
    refine ⟨a, b, c, sa, e, sc, x, y, ha, hb, hc, h0, h1, h2, h3, heb, he,
      hsa, hsc, hax, hcy, ?_⟩
    have hyA : y.1 ∈ A := hA.symm ▸ (show y.1 ∈ (coverOpen C)ᶜ from hy)
    by_cases hP : κ x.1 = .photonCt
    · have hsingle : A = {x.1} := by simp [A, coverComponent, hP]
      refine Or.inl ⟨hP, ?_, hxy.symm, ?_⟩
      · simpa [hsingle] using hyA
      · intro t
        by_cases ht : t ∈ coverOpen C
        · rcases open_vertex ht with h | h | h <;> tauto
        · have hm : t ∈ A := hA.symm ▸ (show t ∈ (coverOpen C)ᶜ from ht)
          exact Or.inr (Or.inr (Or.inr (by simpa [hsingle] using hm)))
    · let u : Wick.FermionVertex κ := ⟨x.1, hP⟩
      have hcyc : A = coverCycle C (.inr u) := by simp [A, coverComponent, hP, u]
      rw [hcyc] at hyA
      obtain ⟨w, hw, hcycle⟩ := hyA
      refine Or.inr ⟨u, w, rfl, hw, ?_, hcycle, ?_⟩
      · intro i h
        rw [Subsingleton.elim i 0] at h
        exact hx (cover_mem_cycle.mpr h)
      · intro t
        by_cases ht : t ∈ coverOpen C
        · rcases open_vertex ht with h | h | h <;> tauto
        · have hm : t ∈ A := hA.symm ▸ (show t ∈ (coverOpen C)ᶜ from ht)
          rw [hcyc] at hm
          exact Or.inr (Or.inr (Or.inr hm))
  · right
    obtain ⟨w, hw, hwA⟩ : ∃ w, w ∉ coverOpen C ∧ w ∉ A := by
      by_contra! h
      exact hA (Set.Subset.antisymm (cover_component_subset_compl hx) h)
    let B := coverComponent C w
    have hd : Disjoint A B := (cover_components_eq_or_disjoint x.1 w).resolve_left
      (fun h => hwA (show w ∈ coverComponent C x.1 from h.symm ▸ cover_mem_component_self w))
    have ht := cover_order_compl g (coverOpen C)
    have hcomp : coverOrder g (coverOpen C)ᶜ = 4 := by omega
    have hlo := cover_component_order_ge_two hC g hx
    have hro := cover_component_order_ge_two hC g hw
    have hle := cover_component_pair_order_le g hx hw hd
    change 2 ≤ coverOrder g A at hlo
    change 2 ≤ coverOrder g B at hro
    change coverOrder g A + coverOrder g B ≤ coverOrder g (coverOpen C)ᶜ at hle
    have hla : coverOrder g A = 2 := by omega
    have hrb : coverOrder g B = 2 := by omega
    have hall : A ∪ B = (coverOpen C)ᶜ := by
      apply cover_eq_of_order_eq g
        (Set.union_subset (cover_component_subset_compl hx) (cover_component_subset_compl hw))
      rw [cover_order_union g hd, hla, hrb, hcomp]
    have hcnt := cover_photonCount_le_order g A
    rw [hla] at hcnt
    obtain ⟨p, q, hpx, hqy, hpA, hqB, hyB, hpq⟩ :=
      cover_chain_slots hC hx hw hd hall hcnt hopen hsao hsco he hax hcy hxy hxA hy
    obtain ⟨hleft, hleftSet⟩ := cover_small_insertion hC g hx hla hxA hpA hpx.symm
    obtain ⟨hright, hrightSet⟩ := cover_small_insertion hC g hw hrb hqB hyB hqy
    let src : Fin 3 → Wick.PhotonSlot κ := ![sa, p, y]
    let dst : Fin 3 → Wick.PhotonSlot κ := ![x, q, sc]
    refine ⟨a, b, c, e, src, dst, ha, hb, hc, h0, h1, h2, h3, heb, he,
      hsa, hsc, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hax
      · exact hpq
      · exact cover_photon_pair_symm hcy
    · intro i
      fin_cases i
      · exact hleft
      · exact hright
    · intro t
      by_cases ht : t ∈ coverOpen C
      · rcases open_vertex ht with h | h | h <;> tauto
      · have hm : t ∈ A ∪ B := hall.symm ▸ (show t ∈ (coverOpen C)ᶜ from ht)
        change t ∈ coverComponent C x.1 ∨ t ∈ coverComponent C w at hm
        rw [hleftSet, hrightSet] at hm
        refine Or.inr (Or.inr (Or.inr ?_))
        rcases hm with hm | hm
        · exact ⟨0, show t = x.1 ∨ t = p.1 from by simpa using hm⟩
        · exact ⟨1, show t = q.1 ∨ t = y.1 from by simpa using hm⟩

/-- Every non-Furry 1PI order-seven contraction belongs to one of the five sets. -/
theorem isOnePI_seven_cover {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
    (g : Graded.Grading κ) (hg : Graded.gradedOrder κ g = 7) (hC : IsOnePI C)
    (hF : ¬ IsFurry C) :
    ThreeLoop.IsSetA C ∨ VPChain.IsVPChain 2 C ∨ ThreeLoop.IsSetC C g ∨ ThreeLoop.IsSetD C ∨
      ThreeLoop.IsOpenLineOnly C := by
  classical
  by_cases he : ThreeLoop.IsOpenLineOnly C
  · exact Or.inr (Or.inr (Or.inr (Or.inr he)))
  obtain ⟨v, hv⟩ : ∃ v, v ∉ coverOpen C := by
    by_contra! h
    exact he h
  rcases cover_open_order_cases hC hF g hg hv with ho | ho
  · obtain ⟨e, he⟩ := cover_exists_external_slot C
    by_cases h : e.1 ∈ coverOpen C
    · rcases cover_setA_or_B C g hC hF hg hv ho he h with ha | hb
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (cover_setD_of_external_off_open hC hF g hg he h))))
  · have hs := cover_order_compl g (coverOpen C)
    exact Or.inr (Or.inr (Or.inl (cover_setC_of_compl_order_two hC g hv (by omega))))

end QED.TotalProof

end
