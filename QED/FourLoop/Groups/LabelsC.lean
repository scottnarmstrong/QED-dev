/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.LabelsB
public import QED.FourLoop.Groups.CheckC0
public import QED.FourLoop.Groups.CheckC1
public import QED.FourLoop.Groups.CheckC2
public import QED.FourLoop.Groups.CheckC3
public import QED.FourLoop.Groups.CheckC4
public import QED.FourLoop.Groups.CheckC5
public import QED.FourLoop.Groups.CheckC6
public import QED.FourLoop.Groups.CheckC7

/-!
# The label I(c) is the shape I(c), and the insertions are the raised rows of group I(d)

As `Groups/LabelsB.lean` for II(b): the label of the generated table and the shape agree for all
one-particle-irreducible graphs of order nine, and the numbers of diagrams. A row of the table is
called raised if one of its counterterm vertices has level at least `1`. The raised rows with the
label I(d) are the graphs `IsDressedLoopInsertion`.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign QED.ChainPilot
open QED.OrderNine.Campaign.Ledger (roster)
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.SetCLink
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}

/-! ### The rows -/

theorem labelledC : ∀ N, ∀ E ∈ roster.rows N, LabelledC E := by
  intro N E hE
  change E ∈ Ledger.rows N at hE
  unfold Ledger.rows at hE
  split at hE
  · exact CheckC.rows4_0 E hE
  · simp only [Ledger.joined5, List.mem_append] at hE
    rcases hE with h | h
    exacts [CheckC.rows5_0 E h, CheckC.rows5_1 E h]
  · simp only [Ledger.joined6, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h
    exacts [CheckC.rows6_0 E h, CheckC.rows6_1 E h, CheckC.rows6_2 E h, CheckC.rows6_3 E h,
      CheckC.rows6_4 E h, CheckC.rows6_5 E h]
  · simp only [Ledger.joined7, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h | h | h | h | h
    exacts [CheckC.rows7_0 E h, CheckC.rows7_1 E h, CheckC.rows7_2 E h, CheckC.rows7_3 E h,
      CheckC.rows7_4 E h, CheckC.rows7_5 E h, CheckC.rows7_6 E h, CheckC.rows7_7 E h,
      CheckC.rows7_8 E h, CheckC.rows7_9 E h]
  · simp only [Ledger.joined8, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    exacts [CheckC.rows8_0 E h, CheckC.rows8_1 E h, CheckC.rows8_2 E h, CheckC.rows8_3 E h,
      CheckC.rows8_4 E h, CheckC.rows8_5 E h, CheckC.rows8_6 E h, CheckC.rows8_7 E h,
      CheckC.rows8_8 E h, CheckC.rows8_9 E h, CheckC.rows8_10 E h, CheckC.rows8_11 E h,
      CheckC.rows8_12 E h, CheckC.rows8_13 E h, CheckC.rows8_14 E h, CheckC.rows8_15 E h]
  · simp only [Ledger.joined9, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h | h | h | h | h | h
    exacts [CheckC.rows9_0 E h, CheckC.rows9_1 E h, CheckC.rows9_2 E h, CheckC.rows9_3 E h,
      CheckC.rows9_4 E h, CheckC.rows9_5 E h, CheckC.rows9_6 E h, CheckC.rows9_7 E h,
      CheckC.rows9_8 E h, CheckC.rows9_9 E h, CheckC.rows9_10 E h]
  · exact absurd hE List.not_mem_nil

/-- No row of the table for I(a) has one of the two shapes. -/
theorem chain_rowsC : ∀ n : Fin 10, ∀ R ∈ Eight.table.entries n.val,
    ¬ IsSetIc R.rep 0 ∧ ¬ IsDressedLoopInsertion R.rep 0 := by decide +kernel

/-- No row of the table for I(b) has one of the two shapes. -/
theorem mixed_rowsC : ∀ n : Fin 10, ∀ E ∈ Mixed.table.rows n.val,
    ¬ IsSetIc E.row.rep E.row.grad ∧ ¬ IsDressedLoopInsertion E.row.rep E.row.grad := by
  decide +kernel

/-- Every counterterm vertex of a row with the label I(c) is a `photonCt` of level `0`. -/
theorem photon_rowsC : ∀ n : Fin 10, ∀ E ∈ (only roster .Ic).rows n.val,
    ∀ t : Graded.CtVertex E.row.kinds, E.row.kinds t.1 = .photonCt ∧ E.row.grad t = 0 := by
  decide +kernel

theorem not_shapeC_of_isVPChain (hg : Graded.gradedOrder κ g = 9) (h : VPChain.IsVPChain 3 C) :
    ¬ IsSetIc C g ∧ ¬ IsDressedLoopInsertion C g := by
  have he : g = 0 := ChainProof.EG4.grading_eq_zero_of_isVPChain h hg
  obtain ⟨R, hR, π, hκ, rfl⟩ := Words.complete Eight.table h
  have hr := chain_rowsC ⟨N, size_lt hg⟩ R hR
  subst he
  rw [← gradMap_zero π hκ, isSetIc_relabel, isDressedLoopInsertion_relabel]
  exact hr

theorem not_shapeC_of_mixed (h : Mixed.selects Mixed.table C g) :
    ¬ IsSetIc C g ∧ ¬ IsDressedLoopInsertion C g := by
  obtain ⟨E, hE, π, hκ, rfl, rfl⟩ := h
  rw [isSetIc_relabel, isDressedLoopInsertion_relabel]
  exact mixed_rowsC ⟨N, size_lt E.degree⟩ E hE

/-! ### Labels and shapes -/

theorem raised_relabel {κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
    (hκ : ∀ t, κ' (π t) = κ t) (g : Graded.Grading κ) :
    Raised (gradMap π hκ g) ↔ Raised g := by
  unfold Raised
  rw [← (ctMap π hκ).exists_congr_right]
  exact exists_congr fun t => by rw [gradMap, Equiv.symm_apply_apply]

theorem shapeC_of_selects {j : Job} (h : selects (only roster j) C g) :
    (IsSetIc C g ↔ j = .Ic) ∧ (IsDressedLoopInsertion C g ↔ j = .Id ∧ Raised g) := by
  obtain ⟨E, hE, π, hκ, rfl, rfl⟩ := h
  obtain ⟨hE, hj⟩ := List.mem_filter.mp hE
  rw [isSetIc_relabel, isDressedLoopInsertion_relabel, raised_relabel, ← of_decide_eq_true hj]
  exact labelledC N E hE

/-- **The label I(c) is the shape I(c)**, for all one-particle-irreducible graded contractions of
order nine. -/
theorem lookup_eq_Ic_iff (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    lookup roster C g = .Ic ↔ IsSetIc C g := by
  constructor
  · exact fun h => (shapeC_of_selects (row_of_lookup hi (by decide) h)).1.mpr rfl
  · intro h
    exact (shapeC_of_selects (label_of_complement hg ⟨⟨⟨⟨hi, h.not_odd⟩,
      fun hv => (not_shapeC_of_isVPChain hg hv).1 h⟩, fun hm => (not_shapeC_of_mixed hm).1 h⟩,
      h.not_openLineOnly⟩)).1.mp h

/-- **The insertions are the graphs with the label I(d) that have a counterterm of level at least
`1`**, for all one-particle-irreducible graded contractions of order nine. -/
theorem lookup_eq_Id_iff (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    lookup roster C g = .Id ∧ Raised g ↔ IsDressedLoopInsertion C g := by
  constructor
  · exact fun h => (shapeC_of_selects (row_of_lookup hi (by decide) h.1)).2.mpr ⟨rfl, h.2⟩
  · intro h
    exact (shapeC_of_selects (label_of_complement hg ⟨⟨⟨⟨hi, h.not_odd⟩,
      fun hv => (not_shapeC_of_isVPChain hg hv).2 h⟩, fun hm => (not_shapeC_of_mixed hm).2 h⟩,
      h.not_openLineOnly⟩)).2.mp h

/-- **The graphs of I(c) have no electron counterterm**: every counterterm vertex is a `photonCt`
of level `0`. -/
theorem IsSetIc.counterterm (h : IsSetIc C g) (hg : Graded.gradedOrder κ g = 9)
    (hi : IsOnePI C) (t : Graded.CtVertex κ) : κ t.1 = .photonCt ∧ g t = 0 := by
  obtain ⟨E, hE, π, hκ, rfl, rfl⟩ :=
    row_of_lookup hi (by decide) ((lookup_eq_Ic_iff hg hi).mpr h)
  obtain ⟨t, rfl⟩ := (ctMap π hκ).surjective t
  have h := photon_rowsC ⟨N, size_lt E.degree⟩ E hE t
  refine ⟨(hκ t.1).trans h.1, ?_⟩
  rw [gradMap, Equiv.symm_apply_apply]
  exact h.2

/-- **I(c) is disjoint from I(b), II(a), II(b) and II(c)** at order nine. -/
theorem IsSetIc.disjoint (h : IsSetIc C g) (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    ¬ IsSetIb C g ∧ ¬ IsSetIIa C g ∧ ¬ IsSetIIb C g ∧ ¬ IsSetIIc C g := by
  have hl := (lookup_eq_Ic_iff hg hi).mpr h
  refine ⟨fun h' => (not_shapeC_of_mixed ((mixed_selects_iff hg hi).mpr h')).1 h, fun h' => ?_,
    fun h' => ?_, fun h' => ?_⟩
  · exact absurd (hl.symm.trans ((lookup_eq_IIa_iff hg hi).mpr h')) (by decide)
  · exact absurd (hl.symm.trans ((lookup_eq_IIb_iff hg hi).mpr h')) (by decide)
  · exact absurd (hl.symm.trans ((lookup_eq_IIc_iff hg hi).mpr h')) (by decide)

/-- **The amplitude with the label I(c) is the sum of all one-particle-irreducible graphs of the
shape I(c)** at order nine. -/
theorem raw_Ic : raw (lookup roster) .Ic = shapeAmplitude fun C g => IsSetIc C g :=
  raw_eq (by decide) (by decide) fun _ _ => lookup_eq_Ic_iff

/-! ### Counts -/

/-- **Group I(c) has 3 diagrams**, and 9 with the counterterm graphs of the inner element. The 6
insertions are not in this number; `card_dressedLoopInsertion` counts them. -/
theorem card_Ic : Nat.card (Diagrams (InGroupBare fun C g => IsSetIc C g)) = 3 ∧
    Nat.card (Diagrams (InGroup fun C g => IsSetIc C g)) = 9 := by
  obtain ⟨a, b⟩ := card_label (j := .Ic) (by decide) fun _ _ => lookup_eq_Ic_iff
  exact ⟨a.trans (by decide +kernel), b.trans (by decide +kernel)⟩

/-- The rows of group I(d) with a counterterm of level at least `1`. -/
def raisedRows (N : ℕ) : List (RepC N) :=
  (((only roster .Id).rows N).map Entry.row).filter fun r => decide (Raised r.grad)

/-- **There are 6 graphs of order nine with one element of order `e⁶` that contains a counterterm of
level at least `1`, on the photon of the one-loop vertex**, up to the numbering of the vertices:
2 with a `fermionCt`, 2 with a `gaugeCt` and 2 with a `photonCt`. -/
theorem card_dressedLoopInsertion :
    Nat.card (Diagrams (InGroup fun C g => IsDressedLoopInsertion C g)) = 6 := by
  have hrow {N : ℕ} (r : RepC N) (hr : r ∈ raisedRows N) :
      InGroup (fun C g => IsDressedLoopInsertion C g) ⟨N, r⟩ := by
    obtain ⟨hr, ht⟩ := List.mem_filter.mp hr
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hE, hj⟩ := List.mem_filter.mp hE
    exact ⟨E.degree, E.irreducible,
      (labelledC N E hE).2.mpr ⟨of_decide_eq_true hj, of_decide_eq_true ht⟩⟩
  have hcode {N : ℕ} (r : RepC N)
      (hr : InGroup (fun C g => IsDressedLoopInsertion C g) ⟨N, r⟩) :
      code r ∈ (raisedRows N).map code := by
    obtain ⟨hg, hi, hs⟩ := hr
    obtain ⟨hl, ht⟩ := (lookup_eq_Id_iff hg hi).mpr hs
    obtain ⟨E, hE, π, hκ, h₁, h₂⟩ := row_of_lookup hi (by decide) hl
    refine List.mem_map.mpr ⟨E.row, List.mem_filter.mpr ⟨List.mem_map_of_mem hE, ?_⟩, ?_⟩
    · rw [h₂, raised_relabel] at ht
      exact decide_eq_true ht
    · change signature E.row.rep E.row.grad = signature r.rep r.grad
      rw [h₁, h₂, signature_relabel]
  have hd (N : ℕ) : ((raisedRows N).map code).Nodup :=
    ((only roster .Id).checked N).distinct.sublist (List.filter_sublist.map _)
  rw [card_diagrams (List.range 10) List.nodup_range raisedRows hd (fun G hG => hG.2.1)
    (fun N _ r hr => hrow r hr) fun N r hr => ⟨List.mem_range.mpr (size_lt hr.1), hcode r hr⟩]
  decide +kernel

end QED.FourLoop

end
