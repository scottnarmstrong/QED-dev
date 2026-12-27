/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.ShapesThree
public import QED.FourLoop.Groups.LevelTwoCount

/-!
# The open-line graphs with one level-one electron counterterm

* An open-line 1PI graph of order nine has at most one counterterm vertex of level `1`, and if it
  has one then it has none of level `2` or more (`IsOpenLevelOneInsertion.unique`).
* There are 78 such graphs up to the numbering of the vertices: 54 without another counterterm and
  24 with one more counterterm, of level `0` (`card_openLevelOneInsertion`).
* Together with the five graphs of `Groups/LevelTwoCount.lean` they are the 83 graphs
  `IsDressedLineInsertion` (`card_dressedLineInsertion`).
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.SetCLink
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}

instance : Decidable (IsOpenLevelOneInsertion C g) := by
  unfold IsOpenLevelOneInsertion
  have : Decidable (ThreeLoop.IsOpenLineOnly C) :=
    decidable_of_iff _ isOpenLineOnly_iff_onOpenLine.symm
  infer_instance

theorem isOpenLineOnly_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction 1 1 κ) :
    ThreeLoop.IsOpenLineOnly (relabelK π hκ C) ↔ ThreeLoop.IsOpenLineOnly C := by
  rw [isOpenLineOnly_iff_onOpenLine, isOpenLineOnly_iff_onOpenLine, ← π.forall_congr_right]
  exact forall_congr' fun t => onOpenLine_relabel π hκ C t

/-- A statement about the levels only is the same after renumbering. -/
theorem exists_level_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (g : Graded.Grading κ) (Q : ℕ → Prop) :
    (∃ t, Q (gradMap π hκ g t)) ↔ ∃ t, Q (g t) := by
  rw [← (ctMap π hκ).exists_congr_right]
  refine exists_congr fun t => ?_
  rw [gradMap, Equiv.symm_apply_apply]

theorem isOpenLevelOneInsertion_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction 1 1 κ) (g : Graded.Grading κ) :
    IsOpenLevelOneInsertion (relabelK π hκ C) (gradMap π hκ g) ↔ IsOpenLevelOneInsertion C g :=
  and_congr (isOpenLineOnly_relabel π hκ C) (exists_level_relabel π hκ g (· = 1))

/-! ### The list -/

/-- The weight of some vertex is `4` or `5`, the order of a counterterm of level `1`. -/
def middle (w : Fin N → ℕ) : Bool := decide (∃ t, w t = 4 ∨ w t = 5)

/-- The standard forms of the open-line graphs of order nine with a vertex of level `1`. -/
def levelOneRows (N : ℕ) : List (RepC N) :=
  ((OpenCatalogue.codes N 9).filter middle).flatMap Donor.group

theorem levelOneRows_large (hN : 10 ≤ N) : levelOneRows N = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun r hr => ?_
  obtain ⟨w, hw, -⟩ := List.mem_flatMap.mp hr
  obtain ⟨hp, hs⟩ := (OpenCatalogue.mem_codes _).mp (List.mem_filter.mp hw).1
  have h : N ≤ ∑ i, w i := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun _ => 1) (g := w) fun i _ => hp i
  omega

theorem levelOneRows_subset {r : RepC N} (hr : r ∈ levelOneRows N) :
    r ∈ OpenCatalogue.entries 9 N := by
  obtain ⟨w, hw, hr⟩ := List.mem_flatMap.mp hr
  exact List.mem_flatMap.mpr ⟨w, (List.mem_filter.mp hw).1, hr⟩

/-- An open-line graph of order nine with a vertex of level `1` is in the list, up to
renumbering. -/
theorem levelOne_complete (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C)
    (h : IsOpenLevelOneInsertion C g) :
    ∃ r ∈ levelOneRows N, ∃ π : Equiv.Perm (Fin N), ∃ hκ : ∀ t, κ (π t) = r.kinds t,
      C = relabelK π hκ r.rep ∧ g = gradMap π hκ r.grad := by
  obtain ⟨ho, t, ht⟩ := h
  obtain ⟨r, hr, π, hκ, hC, hu⟩ := OpenCatalogue.complete (by decide) g hg hi ho
  refine ⟨r, ?_, π, hκ, hC, hu⟩
  obtain ⟨w, hw, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hr
  refine List.mem_flatMap.mpr ⟨w, List.mem_filter.mpr ⟨hw, ?_⟩, List.mem_map_of_mem hD⟩
  rw [hu] at ht
  change w ((ctMap π hκ).symm t).1 / 2 - 1 = 1 at ht
  exact decide_eq_true ⟨((ctMap π hκ).symm t).1, by omega⟩

/-- In each graph of the list exactly one vertex has level `1`, all others have level `0`. -/
theorem levelOne_unique : ∀ n : Fin 10, ∀ r ∈ levelOneRows n.val,
    ∃ t : Graded.CtVertex r.kinds, r.grad t = 1 ∧ ∀ u, u ≠ t → r.grad u = 0 := by
  decide +kernel

theorem levelOneRows_shape {r : RepC N} (hr : r ∈ levelOneRows N) :
    InGroup (fun C g => IsOpenLevelOneInsertion C g) ⟨N, r⟩ := by
  have hm := levelOneRows_subset hr
  have h := OpenCatalogue.entry_props (by decide) r hm
  obtain ⟨t, ht, -⟩ := levelOne_unique ⟨N, size_lt h.2.2.1⟩ r hr
  exact ⟨h.2.2.1, h.1, (open_good hm).2, t, ht⟩

/-- **One vertex of level `1`**: an open-line 1PI graph of order nine with a counterterm vertex of
level `1` has exactly one, and every other counterterm vertex has level `0`. -/
theorem IsOpenLevelOneInsertion.unique (h : IsOpenLevelOneInsertion C g)
    (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    ∃ t : Graded.CtVertex κ, g t = 1 ∧ ∀ u, u ≠ t → g u = 0 := by
  obtain ⟨r, hr, π, hκ, rfl, rfl⟩ := levelOne_complete hg hi h
  have hs := (levelOneRows_shape hr).1
  obtain ⟨t, ht, hu⟩ := levelOne_unique ⟨N, size_lt hs⟩ r hr
  refine ⟨ctMap π hκ t, by rw [gradMap, Equiv.symm_apply_apply]; exact ht, fun u hn => ?_⟩
  obtain ⟨u, rfl⟩ := (ctMap π hκ).surjective u
  rw [gradMap, Equiv.symm_apply_apply]
  exact hu u fun e => hn (e ▸ rfl)

/-- **Level `1` and level `2` do not occur together** in an open-line 1PI graph of order nine. -/
theorem not_openLevelOne_and_levelTwo (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    ¬ (IsOpenLevelOneInsertion C g ∧ IsLevelTwoInsertion C g) := by
  rintro ⟨h, -, t₀, h₀, -⟩
  obtain ⟨t, ht, hu⟩ := h.unique hg hi
  by_cases he : t₀ = t
  · rw [he, ht] at h₀
    exact absurd h₀ (by decide)
  · rw [hu t₀ he] at h₀
    exact absurd h₀ (by decide)

/-- The counterterm insertions of group III are the graphs with level `1` and those with
level `2`. -/
theorem isDressedLineInsertion_iff (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    IsDressedLineInsertion C g ↔ IsOpenLevelOneInsertion C g ∨ IsLevelTwoInsertion C g := by
  constructor
  · rintro ⟨ho, t, ht | ht⟩
    · exact .inl ⟨ho, t, ht⟩
    · exact .inr (isLevelTwoInsertion_of_level hg hi ho ht)
  · rintro (⟨ho, t, ht⟩ | ⟨ho, t, ht, -⟩)
    exacts [⟨ho, t, .inl ht⟩, ⟨ho, t, .inr ht⟩]

/-! ### Counts -/

/-- The number of graphs with a level-`1` counterterm and one more property `Q` of the levels. -/
theorem card_levelOne (Q : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Graded.Grading κ → Prop)
    [∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (g : Graded.Grading κ), Decidable (Q g)]
    (hQ : ∀ {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t) (g : Graded.Grading κ), Q (gradMap π hκ g) ↔ Q g) :
    Nat.card (Diagrams (InGroup fun C g => IsOpenLevelOneInsertion C g ∧ Q g)) =
      ((List.range 10).map fun N => ((levelOneRows N).filter fun r => decide (Q r.grad)).length).sum
    := by
  refine card_diagrams (List.range 10) List.nodup_range
    (fun N => (levelOneRows N).filter fun r => decide (Q r.grad)) (fun N => ?_)
    (fun G hG => hG.2.1) (fun N _ r hr => ?_) fun N r hr =>
      ⟨List.mem_range.mpr (size_lt hr.1), ?_⟩
  · have h : (levelOneRows N).Sublist (OpenCatalogue.entries 9 N) :=
      List.filter_sublist.flatMap Donor.group
    exact open_distinct.sublist ((List.filter_sublist.trans h).map _)
  · obtain ⟨hr, hq⟩ := List.mem_filter.mp hr
    have h := levelOneRows_shape hr
    exact ⟨h.1, h.2.1, h.2.2, of_decide_eq_true hq⟩
  · obtain ⟨hg, hi, hs, hq⟩ := hr
    obtain ⟨q, hr, π, hκ, hC, hu⟩ := levelOne_complete hg hi hs
    rw [hu, hQ] at hq
    refine List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hr, decide_eq_true hq⟩, ?_⟩
    change signature q.rep q.grad = signature r.rep r.grad
    rw [hC, hu, signature_relabel]

/-- **There are 78 open-line graphs of order nine with a level-`1` electron counterterm**, up to the
numbering of the vertices: 54 with no other counterterm, and 24 with one more, of level `0`. -/
theorem card_openLevelOneInsertion :
    Nat.card (Diagrams (InGroup fun C g => IsOpenLevelOneInsertion C g)) = 78 ∧
    Nat.card (Diagrams (InGroup fun C g => IsOpenLevelOneInsertion C g ∧ ¬ ∃ t, g t = 0)) = 54 ∧
    Nat.card (Diagrams (InGroup fun C g => IsOpenLevelOneInsertion C g ∧ ∃ t, g t = 0)) = 24 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := card_levelOne (fun _ => True) fun _ _ _ => Iff.rfl
    simp only [and_true] at h
    exact h.trans (by decide +kernel)
  · exact (card_levelOne (fun g => ¬ ∃ t, g t = 0) fun π hκ g =>
      not_congr (exists_level_relabel π hκ g (· = 0))).trans (by decide +kernel)
  · exact (card_levelOne (fun g => ∃ t, g t = 0) fun π hκ g =>
      exists_level_relabel π hκ g (· = 0)).trans (by decide +kernel)

/-- Of the 54 graphs with one level-`1` counterterm and no other, 30 have it at a vertex (`gaugeCt`)
and 24 on a line (`fermionCt`). -/
theorem split_openLevelOne :
    ((List.range 10).map fun N => ((levelOneRows N).filter fun r =>
      decide ((¬ ∃ t, r.grad t = 0) ∧ ∃ t : Graded.CtVertex r.kinds, r.kinds t.1 = .gaugeCt)
      ).length).sum = 30 ∧
    ((List.range 10).map fun N => ((levelOneRows N).filter fun r =>
      decide ((¬ ∃ t, r.grad t = 0) ∧ ∃ t : Graded.CtVertex r.kinds, r.kinds t.1 = .fermionCt)
      ).length).sum = 24 := by
  constructor <;> decide +kernel

end QED.FourLoop

end
