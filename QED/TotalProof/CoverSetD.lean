/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.CoverAttachments
public import QED.Frozen.ThreeLoop.IsSetD

/-!
# An external photon outside the open line

Its closed cycle must exhaust the complement, with four gauge vertices. The
three open-line slots pair with that cycle.
-/

public section

namespace QED.TotalProof

open QED.WickModel

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

/-- A contraction with its external photon off the open line is in set (d). -/
theorem cover_setD_of_external_off_open (hC : IsOnePI C) (hF : ¬ IsFurry C) (g : Graded.Grading κ)
    (hg : Graded.gradedOrder κ g = 7) {e : Wick.PhotonSlot κ}
    (he : C.1.2 (.inl 0) = .inr e) (hne : e.1 ∉ coverOpen C) : ThreeLoop.IsSetD C := by
  classical
  let O := coverOpen C
  let A := coverComponent C e.1
  have hsub : A ⊆ Oᶜ := cover_component_subset_compl hne
  have hP := cover_external_ne_photonCt hC he
  let u : Wick.FermionVertex κ := ⟨e.1, hP⟩
  have hA : A = coverCycle C (.inr u) := by simp [A, coverComponent, hP, u]
  obtain ⟨s, t, x, y, hst, hs, ht, _, _, hsx, hty⟩ := cover_component_two_photons hC hne
  have hslots : 3 ≤ coverPhotonCount κ A :=
    cover_three_le_photonCount (cover_mem_component_self _) hs ht
      (cover_external_slot_ne he hsx) (cover_external_slot_ne he hty) hst
  have hl := cover_photonCount_le_order g A
  have hu := cover_order_mono g hsub
  have hsum := cover_order_compl g O
  have hcases := cover_open_order_cases hC hF g hg hne
  change coverOrder g O = 3 ∨ coverOrder g O = 5 at hcases
  have ho : coverOrder g O = 3 := by omega
  have hco : coverOrder g Oᶜ = 4 := by omega
  have heq : A = Oᶜ := by
    by_contra hn
    obtain ⟨v, hv, hva⟩ : ∃ v, v ∈ Oᶜ ∧ v ∉ A := by
      by_contra! h
      exact hn (Set.Subset.antisymm hsub h)
    have hv' : v ∉ coverOpen C := hv
    have hd : Disjoint A (coverComponent C v) :=
      (cover_components_eq_or_disjoint e.1 v).resolve_left
        (fun h => hva (show v ∈ coverComponent C e.1 from
          h.symm ▸ cover_mem_component_self v))
    have hpair := cover_component_pair_order_le g hne hv' hd
    change coverOrder g A + coverOrder g (coverComponent C v) ≤ coverOrder g Oᶜ at hpair
    have hv2 := cover_component_order_ge_two hC g hv'
    omega
  have hs4 : coverPhotonCount κ A = 4 := by
    obtain ⟨k, hk⟩ := cover_order_eq_slots_add_twice g A
    have hoa : coverOrder g A = 4 := by rw [heq, hco]
    omega
  have hGA := cover_all_gauge_of_order_eq_slots g (A := A) (fun v hv =>
    cover_cycle_ne_photonCt (v := v) (hA ▸ hv)) (by rw [heq, hco, ← heq, hs4])
  have hosp := cover_open_count_ge_three hC hF hne
  change 3 ≤ coverPhotonCount κ O at hosp
  have hOup := cover_photonCount_le_order g O
  have hO3 : coverPhotonCount κ O = 3 := by omega
  have hGO := cover_all_gauge_of_order_eq_slots g (A := O)
    (fun _ => cover_cycle_ne_photonCt) (ho.trans hO3.symm)
  obtain ⟨a, b, c, ha, hb, hc, _, _, _, h0, h1, h2, h3, hop⟩ :=
    cover_open_three hC hF g hne ho
  have slot (v : Wick.FermionVertex κ) (hv : v.1 ∈ O) (hk : κ v.1 = .gauge) :
      ∃ s t : Wick.PhotonSlot κ, s.1 = v.1 ∧ C.1.2 (.inr s) = .inr t ∧
        ∃ w : Wick.FermionVertex κ, w.1 = t.1 ∧ C.1.1.SameCycle (.inr u) (.inr w) := by
    obtain ⟨s, hsv, _⟩ := cover_gauge_slot v.1 hk
    have hms : s.1 ∈ O := hsv.symm ▸ hv
    obtain ⟨t, hnt, hp⟩ := cover_open_slot_partner (e := e) hC hne
      (cover_cycle_closed (.inl 0)) hO3 hms
      (fun h => hne (show e.1 ∈ O from h ▸ hms)) he
    have hm : t.1 ∈ A := heq.symm ▸ (show t.1 ∈ Oᶜ from hnt)
    rw [hA] at hm
    exact ⟨s, t, hsv, hp, hm⟩
  obtain ⟨sa, xa, hsa, hxa, va, hva, hva'⟩ := slot a (by simp [O, hop]) ha
  obtain ⟨sb, xb, hsb, hxb, vb, hvb, hvb'⟩ := slot b (by simp [O, hop]) hb
  obtain ⟨sc, xc, hsc, hxc, vc, hvc, hvc'⟩ := slot c (by simp [O, hop]) hc
  refine ⟨?_, a, b, c, u, sa, sb, sc, e, xa, xb, xc, h0, h1, h2, h3, ?_, ?_,
    rfl, he, hsa, hsb, hsc, hxa, hxb, hxc, va, vb, vc, hva, hvb, hvc, hva', hvb', hvc'⟩
  · intro v
    by_cases h : v ∈ O
    · exact hGO v h
    · exact hGA v (heq.symm ▸ (show v ∈ Oᶜ from h))
  · intro i h
    rw [Subsingleton.elim i 0] at h
    exact hne (cover_mem_cycle.mpr h)
  · intro v
    by_cases h : v ∈ O
    · change v ∈ coverOpen C at h
      rw [hop, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with ha | hb | hc
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inr (Or.inl hc))
    · have hm : v ∈ A := heq.symm ▸ (show v ∈ Oᶜ from h)
      rw [hA] at hm
      exact Or.inr (Or.inr (Or.inr hm))

end QED.TotalProof

end
