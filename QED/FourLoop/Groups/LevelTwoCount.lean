/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Count
public import QED.FourLoop.Groups.LevelTwo
public import QED.FourLoop.Roster.DonorFive

/-!
# The five graphs with one level-two electron counterterm

* An open-line 1PI graph of order nine that has a vertex of level `2` has no other counterterm, so
  it is an `IsLevelTwoInsertion` (`isLevelTwoInsertion_of_level`).
* There are five such graphs up to the numbering of the vertices (`card_levelTwoInsertion`).
* None of them has a vacuum-polarization element, so they are in none of the shapes I(a), I(b),
  II(a), II(c).
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.SetCLink
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}

/-! ### Relations with the other shapes -/

theorem IsLevelTwoInsertion.isOpenLineOnly (h : IsLevelTwoInsertion C g) :
    ThreeLoop.IsOpenLineOnly C := h.1

/-- **The level-two graphs are not in II(a).** -/
theorem not_isLevelTwoInsertion_and_isSetIIa :
    ¬ (IsLevelTwoInsertion C g ∧ IsSetIIa C g) := fun h => h.2.not_openLineOnly h.1.1

/-- **The level-two graphs are not in II(c).** -/
theorem not_isLevelTwoInsertion_and_isSetIIc :
    ¬ (IsLevelTwoInsertion C g ∧ IsSetIIc C g) := fun h => h.2.not_openLineOnly h.1.1

/-- **The level-two graphs are not in I(b).** -/
theorem not_isLevelTwoInsertion_and_isSetIb :
    ¬ (IsLevelTwoInsertion C g ∧ IsSetIb C g) := fun h => h.2.not_openLineOnly h.1.1

/-- **The level-two graphs of order nine are not in I(a)**, whose counterterms have level `0`. -/
theorem not_isLevelTwoInsertion_and_isVPChain (hg : Graded.gradedOrder κ g = 9) :
    ¬ (IsLevelTwoInsertion C g ∧ VPChain.IsVPChain 3 C) := by
  rintro ⟨⟨-, t₀, h, -⟩, hc⟩
  rw [ChainProof.EG4.grading_eq_zero_of_isVPChain hc hg] at h
  exact absurd h (by simp)

/-! ### Renumbering -/

theorem isOpenLineOnly_iff_onOpenLine :
    ThreeLoop.IsOpenLineOnly C ↔ ∀ t, OnOpenLine C t := Iff.rfl

instance : Decidable (IsLevelTwoInsertion C g) := by
  unfold IsLevelTwoInsertion
  have : Decidable (ThreeLoop.IsOpenLineOnly C) :=
    decidable_of_iff _ isOpenLineOnly_iff_onOpenLine.symm
  infer_instance

theorem isLevelTwoInsertion_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction 1 1 κ) (g : Graded.Grading κ) :
    IsLevelTwoInsertion (relabelK π hκ C) (gradMap π hκ g) ↔ IsLevelTwoInsertion C g := by
  refine and_congr ?_ ?_
  · rw [isOpenLineOnly_iff_onOpenLine, isOpenLineOnly_iff_onOpenLine, ← π.forall_congr_right]
    exact forall_congr' fun t => onOpenLine_relabel π hκ C t
  · rw [← (ctMap π hκ).exists_congr_right]
    refine exists_congr fun t₀ => and_congr ?_ ?_
    · rw [gradMap, Equiv.symm_apply_apply]
    · rw [← (ctMap π hκ).forall_congr_right]
      exact forall_congr' fun t => (ctMap π hκ).injective.eq_iff

/-! ### The list -/

/-- The standard forms of the five graphs, by the number `N` of vertices: three for `N = 3`, two for
`N = 4`. -/
theorem levelTwo_rows (N : ℕ) (r : RepC N) (hr : r ∈ Donor.chosen N) :
    IsLevelTwoInsertion r.rep r.grad := by
  match N with
  | 0 => exact absurd hr (by rw [show Donor.chosen 0 = [] from
      List.length_eq_zero_iff.mp (by decide +kernel)]; exact List.not_mem_nil)
  | 1 => rw [Donor.small.1] at hr; exact absurd hr List.not_mem_nil
  | 2 => rw [Donor.small.2] at hr; exact absurd hr List.not_mem_nil
  | 3 =>
    rw [Donor.charges] at hr
    revert r
    decide +kernel
  | 4 =>
    rw [Donor.lines] at hr
    revert r
    decide +kernel
  | n + 5 => rw [Donor.large (by omega)] at hr; exact absurd hr List.not_mem_nil

/-- An open-line graph of order nine with a vertex of level `2` is one of the five, up to
renumbering. -/
theorem levelTwo_complete (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C)
    (ho : ThreeLoop.IsOpenLineOnly C) {t : Graded.CtVertex κ} (ht : g t = 2) :
    ∃ r ∈ Donor.chosen N, ∃ π : Equiv.Perm (Fin N), ∃ hκ : ∀ t, κ (π t) = r.kinds t,
      C = relabelK π hκ r.rep ∧ g = gradMap π hκ r.grad := by
  obtain ⟨r, hr, π, hκ, hC, hu⟩ := OpenCatalogue.complete (by decide) g hg hi ho
  refine ⟨r, ?_, π, hκ, hC, hu⟩
  obtain ⟨w, hw, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hr
  refine List.mem_flatMap.mpr ⟨w, List.mem_filter.mpr ⟨hw, ?_⟩, List.mem_map_of_mem hD⟩
  rw [hu] at ht
  change w ((ctMap π hκ).symm t).1 / 2 - 1 = 2 at ht
  exact decide_eq_true ⟨((ctMap π hκ).symm t).1, by omega⟩

/-- **A level-`2` vertex excludes every other counterterm**: an open-line 1PI graph of order nine
with a counterterm vertex of level `2` is an `IsLevelTwoInsertion`. -/
theorem isLevelTwoInsertion_of_level (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C)
    (ho : ThreeLoop.IsOpenLineOnly C) {t : Graded.CtVertex κ} (ht : g t = 2) :
    IsLevelTwoInsertion C g := by
  obtain ⟨r, hr, π, hκ, rfl, rfl⟩ := levelTwo_complete hg hi ho ht
  exact (isLevelTwoInsertion_relabel π hκ _ _).mpr (levelTwo_rows N r hr)

theorem chosen_subset {r : RepC N} (hr : r ∈ Donor.chosen N) :
    r ∈ OpenCatalogue.entries 9 N := by
  obtain ⟨w, hw, hr⟩ := List.mem_flatMap.mp hr
  exact List.mem_flatMap.mpr ⟨w, (List.mem_filter.mp hw).1, hr⟩

theorem levelTwo_distinct (N : ℕ) : ((Donor.chosen N).map code).Nodup := by
  match N with
  | 0 => decide +kernel
  | 1 => rw [Donor.small.1]; exact List.nodup_nil
  | 2 => rw [Donor.small.2]; exact List.nodup_nil
  | 3 => rw [Donor.charges]; decide +kernel
  | 4 => rw [Donor.lines]; decide +kernel
  | n + 5 => rw [Donor.large (by omega)]; exact List.nodup_nil

/-- **There are exactly five one-particle-irreducible graphs of order nine with one level-`2`
electron counterterm**, up to the numbering of the vertices. -/
theorem card_levelTwoInsertion :
    Nat.card (Diagrams (InGroup fun C g => IsLevelTwoInsertion C g)) = 5 := by
  rw [card_diagrams [3, 4] (by decide) Donor.chosen levelTwo_distinct (fun G hG => hG.2.1) ?_ ?_]
  · rw [List.map_cons, List.map_cons, Donor.charges, Donor.lines]
    rfl
  · intro N hN r hr
    have hN' : 0 < N := by rcases List.mem_pair.mp hN with rfl | rfl <;> decide
    have h := OpenCatalogue.entry_props (by decide) r (chosen_subset hr)
    exact ⟨h.2.2.1, h.1, levelTwo_rows N r hr⟩
  · rintro N ⟨κ, C, g⟩ ⟨hg, hi, hs⟩
    obtain ⟨t, ht, -⟩ := hs.2
    obtain ⟨r, hr, π, hκ, hC, hu⟩ := levelTwo_complete hg hi hs.1 ht
    refine ⟨?_, List.mem_map.mpr ⟨r, hr, ?_⟩⟩
    · match N with
      | 0 => exact t.1.elim0
      | 1 => rw [Donor.small.1] at hr; exact absurd hr List.not_mem_nil
      | 2 => rw [Donor.small.2] at hr; exact absurd hr List.not_mem_nil
      | 3 => decide
      | 4 => decide
      | n + 5 => rw [Donor.large (Nat.le_add_left 5 n)] at hr; exact absurd hr List.not_mem_nil
    · change signature r.rep r.grad = signature C g
      change C = _ at hC
      change g = _ at hu
      rw [hC, hu, signature_relabel]

end QED.FourLoop

end
