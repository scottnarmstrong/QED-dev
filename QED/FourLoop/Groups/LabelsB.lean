/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Shapes
public import QED.FourLoop.Groups.CheckB0
public import QED.FourLoop.Groups.CheckB1
public import QED.FourLoop.Groups.CheckB2
public import QED.FourLoop.Groups.CheckB3
public import QED.FourLoop.Groups.CheckB4
public import QED.FourLoop.Groups.CheckB5
public import QED.FourLoop.Groups.CheckB6
public import QED.FourLoop.Groups.CheckB7
public import QED.FourLoop.Groups.ShareBridge
public import QED.FourLoop.SetTwo.SolitaryFixed

/-!
# The label II(b) is the shape II(b), and the insertions are the level-one rows of group III

As `Groups/Labels.lean` for the other groups, and the numbers of diagrams as in
`Groups/Count.lean`.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign QED.ChainPilot
open QED.OrderNine.Campaign.Ledger (roster)
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.SetCLink
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}

/-! ### The rows -/

theorem labelledB : ∀ N, ∀ E ∈ roster.rows N, LabelledB E := by
  intro N E hE
  change E ∈ Ledger.rows N at hE
  unfold Ledger.rows at hE
  split at hE
  · exact CheckB.rows4_0 E hE
  · simp only [Ledger.joined5, List.mem_append] at hE
    rcases hE with h | h
    exacts [CheckB.rows5_0 E h, CheckB.rows5_1 E h]
  · simp only [Ledger.joined6, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h
    exacts [CheckB.rows6_0 E h, CheckB.rows6_1 E h, CheckB.rows6_2 E h, CheckB.rows6_3 E h,
      CheckB.rows6_4 E h, CheckB.rows6_5 E h]
  · simp only [Ledger.joined7, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h | h | h | h | h
    exacts [CheckB.rows7_0 E h, CheckB.rows7_1 E h, CheckB.rows7_2 E h, CheckB.rows7_3 E h,
      CheckB.rows7_4 E h, CheckB.rows7_5 E h, CheckB.rows7_6 E h, CheckB.rows7_7 E h,
      CheckB.rows7_8 E h, CheckB.rows7_9 E h]
  · simp only [Ledger.joined8, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    exacts [CheckB.rows8_0 E h, CheckB.rows8_1 E h, CheckB.rows8_2 E h, CheckB.rows8_3 E h,
      CheckB.rows8_4 E h, CheckB.rows8_5 E h, CheckB.rows8_6 E h, CheckB.rows8_7 E h,
      CheckB.rows8_8 E h, CheckB.rows8_9 E h, CheckB.rows8_10 E h, CheckB.rows8_11 E h,
      CheckB.rows8_12 E h, CheckB.rows8_13 E h, CheckB.rows8_14 E h, CheckB.rows8_15 E h]
  · simp only [Ledger.joined9, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h | h | h | h | h | h
    exacts [CheckB.rows9_0 E h, CheckB.rows9_1 E h, CheckB.rows9_2 E h, CheckB.rows9_3 E h,
      CheckB.rows9_4 E h, CheckB.rows9_5 E h, CheckB.rows9_6 E h, CheckB.rows9_7 E h,
      CheckB.rows9_8 E h, CheckB.rows9_9 E h, CheckB.rows9_10 E h]
  · exact absurd hE List.not_mem_nil

/-- No row of the table for I(a) has one of the two shapes. -/
theorem chain_rowsB : ∀ n : Fin 10, ∀ R ∈ Eight.table.entries n.val,
    ¬ IsSetIIb R.rep 0 ∧ ¬ IsLevelOneVPInsertion R.rep 0 := by decide +kernel

/-- No row of the table for I(b) is an insertion. -/
theorem mixed_rowsB : ∀ n : Fin 10, ∀ E ∈ Mixed.table.rows n.val,
    ¬ IsLevelOneVPInsertion E.row.rep E.row.grad := by decide +kernel

/-- Every counterterm vertex of a row with the label II(b) is a `photonCt` of level `0`. -/
theorem photon_rowsB : ∀ n : Fin 10, ∀ E ∈ (only roster .IIb).rows n.val,
    ∀ t : Graded.CtVertex E.row.kinds, E.row.kinds t.1 = .photonCt ∧ E.row.grad t = 0 := by
  decide +kernel

theorem not_shapeB_of_isVPChain (hg : Graded.gradedOrder κ g = 9) (h : VPChain.IsVPChain 3 C) :
    ¬ IsSetIIb C g ∧ ¬ IsLevelOneVPInsertion C g := by
  have he : g = 0 := ChainProof.EG4.grading_eq_zero_of_isVPChain h hg
  obtain ⟨R, hR, π, hκ, rfl⟩ := Words.complete Eight.table h
  have hr := chain_rowsB ⟨N, size_lt hg⟩ R hR
  subst he
  rw [← gradMap_zero π hκ, isSetIIb_relabel, isLevelOneVPInsertion_relabel]
  exact hr

/-- **II(b) and I(a) are disjoint** at order nine. -/
theorem not_isSetIIb_and_isVPChain (hg : Graded.gradedOrder κ g = 9) :
    ¬ (IsSetIIb C g ∧ VPChain.IsVPChain 3 C) := fun h => (not_shapeB_of_isVPChain hg h.2).1 h.1

theorem not_insertion_of_mixed (h : Mixed.selects Mixed.table C g) :
    ¬ IsLevelOneVPInsertion C g := by
  obtain ⟨E, hE, π, hκ, rfl, rfl⟩ := h
  rw [isLevelOneVPInsertion_relabel]
  exact mixed_rowsB ⟨N, size_lt E.degree⟩ E hE

/-! ### Labels and shapes -/

/-- Some vertex on an electron line has level `1`. -/
def Touched (g : Graded.Grading κ) : Prop :=
  ∃ t : Graded.CtVertex κ, g t = 1 ∧ κ t.1 ≠ .photonCt

theorem touched_relabel {κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
    (hκ : ∀ t, κ' (π t) = κ t) (g : Graded.Grading κ) :
    Touched (gradMap π hκ g) ↔ Touched g := by
  unfold Touched
  rw [← (ctMap π hκ).exists_congr_right]
  refine exists_congr fun t => and_congr ?_ ?_
  · rw [gradMap, Equiv.symm_apply_apply]
  · exact not_congr (Eq.congr (hκ t.1) rfl)

theorem shapeB_of_selects {j : Job} (h : selects (only roster j) C g) :
    (IsSetIIb C g ↔ j = .IIb) ∧ (IsLevelOneVPInsertion C g ↔ j = .III ∧ Touched g) := by
  obtain ⟨E, hE, π, hκ, rfl, rfl⟩ := h
  obtain ⟨hE, hj⟩ := List.mem_filter.mp hE
  rw [isSetIIb_relabel, isLevelOneVPInsertion_relabel, touched_relabel, ← of_decide_eq_true hj]
  have h := labelledB N E hE
  exact ⟨h.1, h.2.trans (and_congr_right fun _ => decide_eq_true_iff)⟩

/-- **The label II(b) is the shape II(b)**, for all one-particle-irreducible graded contractions of
order nine. -/
theorem lookup_eq_IIb_iff (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    lookup roster C g = .IIb ↔ IsSetIIb C g := by
  constructor
  · exact fun h => (shapeB_of_selects (row_of_lookup hi (by decide) h)).1.mpr rfl
  · intro h
    refine (shapeB_of_selects (label_of_complement hg ⟨⟨⟨⟨hi, h.not_odd⟩, fun hv => ?_⟩,
      fun hm => ?_⟩, h.not_openLineOnly⟩)).1.mp h
    · exact not_isSetIIb_and_isVPChain hg ⟨h, hv⟩
    · exact not_isSetIIb_and_isSetIb ⟨h, isSetIb_of_selects hm⟩

/-- **The insertions are the graphs with the label III that have an electron counterterm of level
`1`**, for all one-particle-irreducible graded contractions of order nine. -/
theorem lookup_eq_III_iff (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    lookup roster C g = .III ∧ Touched g ↔ IsLevelOneVPInsertion C g := by
  constructor
  · exact fun h => (shapeB_of_selects (row_of_lookup hi (by decide) h.1)).2.mpr ⟨rfl, h.2⟩
  · intro h
    refine (shapeB_of_selects (label_of_complement hg ⟨⟨⟨⟨hi, h.not_odd⟩, fun hv => ?_⟩,
      fun hm => ?_⟩, h.not_openLineOnly⟩)).2.mp h
    · exact (not_shapeB_of_isVPChain hg hv).2 h
    · exact not_insertion_of_mixed hm h

/-- **II(b) and II(c) are disjoint** at order nine. -/
theorem not_isSetIIb_and_isSetIIc (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    ¬ (IsSetIIb C g ∧ IsSetIIc C g) := by
  rintro ⟨h, h'⟩
  have := ((lookup_eq_IIb_iff hg hi).mpr h).symm.trans ((lookup_eq_IIc_iff hg hi).mpr h')
  exact absurd this (by decide)

/-- **The graphs of II(b) have no electron counterterm**: every counterterm vertex is a `photonCt`
of level `0`. -/
theorem IsSetIIb.counterterm (h : IsSetIIb C g) (hg : Graded.gradedOrder κ g = 9)
    (hi : IsOnePI C) (t : Graded.CtVertex κ) : κ t.1 = .photonCt ∧ g t = 0 := by
  obtain ⟨E, hE, π, hκ, rfl, rfl⟩ :=
    row_of_lookup hi (by decide) ((lookup_eq_IIb_iff hg hi).mpr h)
  obtain ⟨t, rfl⟩ := (ctMap π hκ).surjective t
  have h := photon_rowsB ⟨N, size_lt E.degree⟩ E hE t
  refine ⟨(hκ t.1).trans h.1, ?_⟩
  rw [gradMap, Equiv.symm_apply_apply]
  exact h.2

/-- **The amplitude with the label II(b) is the sum of all one-particle-irreducible graphs of the
shape II(b)** at order nine. -/
theorem raw_IIb : raw (lookup roster) .IIb = shapeAmplitude fun C g => IsSetIIb C g :=
  raw_eq (by decide) (by decide) fun _ _ => lookup_eq_IIb_iff

/-! ### Counts -/

/-- **Group II(b) has 6 diagrams**, and 54 with the counterterm graphs. -/
theorem card_IIb : Nat.card (Diagrams (InGroupBare fun C g => IsSetIIb C g)) = 6 ∧
    Nat.card (Diagrams (InGroup fun C g => IsSetIIb C g)) = 54 := by
  obtain ⟨a, b⟩ := card_label (j := .IIb) (by decide) fun _ _ => lookup_eq_IIb_iff
  exact ⟨a.trans (by decide +kernel), b.trans (by decide +kernel)⟩

/-- **There are 15 graphs of order nine with one second-order vacuum-polarization element on the
photon of the one-loop vertex and one level-`1` electron counterterm**, up to the numbering of the
vertices: 5 places of the counterterm and 3 forms of the element. -/
theorem card_levelOneVPInsertion :
    Nat.card (Diagrams (InGroup fun C g => IsLevelOneVPInsertion C g)) = 15 := by
  have hrow {N : ℕ} (r : RepC N) (hr : r ∈ Spectator.picked N) :
      InGroup (fun C g => IsLevelOneVPInsertion C g) ⟨N, r⟩ := by
    obtain ⟨hr, ht⟩ := List.mem_filter.mp hr
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hE, hj⟩ := List.mem_filter.mp hE
    exact ⟨E.degree, E.irreducible, (labelledB N E hE).2.mpr ⟨of_decide_eq_true hj, ht⟩⟩
  have hcode {N : ℕ} (r : RepC N) (hr : InGroup (fun C g => IsLevelOneVPInsertion C g) ⟨N, r⟩) :
      code r ∈ (Spectator.picked N).map code := by
    obtain ⟨hg, hi, hs⟩ := hr
    obtain ⟨hl, ht⟩ := (lookup_eq_III_iff hg hi).mpr hs
    obtain ⟨E, hE, π, hκ, h₁, h₂⟩ := row_of_lookup hi (by decide) hl
    refine List.mem_map.mpr ⟨E.row, List.mem_filter.mpr ⟨List.mem_map_of_mem hE, ?_⟩, ?_⟩
    · rw [h₂, touched_relabel] at ht
      exact decide_eq_true ht
    · change signature E.row.rep E.row.grad = signature r.rep r.grad
      rw [h₁, h₂, signature_relabel]
  have hd (N : ℕ) : ((Spectator.picked N).map code).Nodup :=
    ((only roster .III).checked N).distinct.sublist (List.filter_sublist.map _)
  rw [card_diagrams (List.range 7) List.nodup_range Spectator.picked hd (fun G hG => hG.2.1)
    (fun N _ r hr => hrow r hr) fun N r hr => ⟨List.mem_range.mpr ?_, hcode r hr⟩]
  · decide +kernel
  · by_contra h
    have hc := hcode r hr
    rw [Spectator.large (by omega)] at hc
    exact List.not_mem_nil hc

end QED.FourLoop

end
