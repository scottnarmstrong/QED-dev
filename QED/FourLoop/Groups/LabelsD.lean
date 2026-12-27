/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.LabelsC
public import QED.FourLoop.Groups.CheckD0
public import QED.FourLoop.Groups.CheckD1
public import QED.FourLoop.Groups.CheckD2
public import QED.FourLoop.Groups.CheckD3
public import QED.FourLoop.Groups.CheckD4
public import QED.FourLoop.Groups.CheckD5
public import QED.FourLoop.Groups.CheckD6
public import QED.FourLoop.Groups.CheckD7

/-!
# The label I(d) is the shape I(d)

As `Groups/LabelsC.lean` for I(c): the label of the generated table and the shape agree for all
one-particle-irreducible graphs of order nine, and the numbers of diagrams. The six insertions
`IsDressedLoopInsertion` are the graphs of the shape I(d) with a counterterm of level at least `1`.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign QED.ChainPilot
open QED.OrderNine.Campaign.Ledger (roster)
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.SetCLink
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}

/-! ### The rows -/

theorem labelledD : ∀ N, ∀ E ∈ roster.rows N, LabelledD E := by
  intro N E hE
  change E ∈ Ledger.rows N at hE
  unfold Ledger.rows at hE
  split at hE
  · exact CheckD.rows4_0 E hE
  · simp only [Ledger.joined5, List.mem_append] at hE
    rcases hE with h | h
    exacts [CheckD.rows5_0 E h, CheckD.rows5_1 E h]
  · simp only [Ledger.joined6, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h
    exacts [CheckD.rows6_0 E h, CheckD.rows6_1 E h, CheckD.rows6_2 E h, CheckD.rows6_3 E h,
      CheckD.rows6_4 E h, CheckD.rows6_5 E h]
  · simp only [Ledger.joined7, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h | h | h | h | h
    exacts [CheckD.rows7_0 E h, CheckD.rows7_1 E h, CheckD.rows7_2 E h, CheckD.rows7_3 E h,
      CheckD.rows7_4 E h, CheckD.rows7_5 E h, CheckD.rows7_6 E h, CheckD.rows7_7 E h,
      CheckD.rows7_8 E h, CheckD.rows7_9 E h]
  · simp only [Ledger.joined8, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    exacts [CheckD.rows8_0 E h, CheckD.rows8_1 E h, CheckD.rows8_2 E h, CheckD.rows8_3 E h,
      CheckD.rows8_4 E h, CheckD.rows8_5 E h, CheckD.rows8_6 E h, CheckD.rows8_7 E h,
      CheckD.rows8_8 E h, CheckD.rows8_9 E h, CheckD.rows8_10 E h, CheckD.rows8_11 E h,
      CheckD.rows8_12 E h, CheckD.rows8_13 E h, CheckD.rows8_14 E h, CheckD.rows8_15 E h]
  · simp only [Ledger.joined9, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h | h | h | h | h | h
    exacts [CheckD.rows9_0 E h, CheckD.rows9_1 E h, CheckD.rows9_2 E h, CheckD.rows9_3 E h,
      CheckD.rows9_4 E h, CheckD.rows9_5 E h, CheckD.rows9_6 E h, CheckD.rows9_7 E h,
      CheckD.rows9_8 E h, CheckD.rows9_9 E h, CheckD.rows9_10 E h]
  · exact absurd hE List.not_mem_nil

/-- No row of the table for I(a) has the shape I(d). -/
theorem chain_rowsD : ∀ n : Fin 10, ∀ R ∈ Eight.table.entries n.val, ¬ IsSetId R.rep 0 := by
  decide +kernel

/-- No row of the table for I(b) has the shape I(d). -/
theorem mixed_rowsD : ∀ n : Fin 10, ∀ E ∈ Mixed.table.rows n.val,
    ¬ IsSetId E.row.rep E.row.grad := by
  decide +kernel

/-- **I(a) and I(d) are disjoint** at order nine. -/
theorem not_isVPChain_and_isSetId (hg : Graded.gradedOrder κ g = 9) :
    ¬ (VPChain.IsVPChain 3 C ∧ IsSetId C g) := by
  rintro ⟨h, h'⟩
  have he : g = 0 := ChainProof.EG4.grading_eq_zero_of_isVPChain h hg
  obtain ⟨R, hR, π, hκ, rfl⟩ := Words.complete Eight.table h
  subst he
  rw [← gradMap_zero π hκ, isSetId_relabel] at h'
  exact chain_rowsD ⟨N, size_lt hg⟩ R hR h'

theorem not_isSetId_of_mixed (h : Mixed.selects Mixed.table C g) : ¬ IsSetId C g := by
  obtain ⟨E, hE, π, hκ, rfl, rfl⟩ := h
  rw [isSetId_relabel]
  exact mixed_rowsD ⟨N, size_lt E.degree⟩ E hE

/-! ### The label and the shape -/

/-- **The label I(d) is the shape I(d)**, for all one-particle-irreducible graded contractions of
order nine. -/
theorem lookup_eq_Id_iff_isSetId (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    lookup roster C g = .Id ↔ IsSetId C g := by
  have key {j : Job} (h : selects (only roster j) C g) : IsSetId C g ↔ j = .Id := by
    obtain ⟨E, hE, π, hκ, rfl, rfl⟩ := h
    obtain ⟨hE, hj⟩ := List.mem_filter.mp hE
    rw [isSetId_relabel, ← of_decide_eq_true hj]
    exact labelledD N E hE
  constructor
  · exact fun h => (key (row_of_lookup hi (by decide) h)).mpr rfl
  · intro h
    exact (key (label_of_complement hg ⟨⟨⟨⟨hi, h.not_odd⟩,
      fun hv => not_isVPChain_and_isSetId hg ⟨hv, h⟩⟩, fun hm => not_isSetId_of_mixed hm h⟩,
      h.not_openLineOnly⟩)).mp h

/-- **The insertions are the graphs of I(d) with a counterterm of level at least `1`**, for all
one-particle-irreducible graded contractions of order nine. -/
theorem isDressedLoopInsertion_iff_raised (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    IsDressedLoopInsertion C g ↔ IsSetId C g ∧ Raised g := by
  rw [← lookup_eq_Id_iff hg hi, lookup_eq_Id_iff_isSetId hg hi]

/-- **I(d) is disjoint from I(b), II(a), II(b) and II(c)** at order nine. It is disjoint from I(a)
by `not_isVPChain_and_isSetId` and from I(c) by `not_isSetIc_and_isSetId`. -/
theorem IsSetId.disjoint (h : IsSetId C g) (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    ¬ IsSetIb C g ∧ ¬ IsSetIIa C g ∧ ¬ IsSetIIb C g ∧ ¬ IsSetIIc C g := by
  have hl := (lookup_eq_Id_iff_isSetId hg hi).mpr h
  refine ⟨fun h' => not_isSetId_of_mixed ((mixed_selects_iff hg hi).mpr h') h, fun h' => ?_,
    fun h' => ?_, fun h' => ?_⟩
  · exact absurd (hl.symm.trans ((lookup_eq_IIa_iff hg hi).mpr h')) (by decide)
  · exact absurd (hl.symm.trans ((lookup_eq_IIb_iff hg hi).mpr h')) (by decide)
  · exact absurd (hl.symm.trans ((lookup_eq_IIc_iff hg hi).mpr h')) (by decide)

/-- **The amplitude with the label I(d) is the sum of all one-particle-irreducible graphs of the
shape I(d)** at order nine. -/
theorem raw_Id_eq_shape : raw (lookup roster) .Id = shapeAmplitude fun C g => IsSetId C g :=
  raw_eq (by decide) (by decide) fun _ _ => lookup_eq_Id_iff_isSetId

/-! ### Counts -/

/-- **Group I(d) has 15 diagrams**, and 53 with the counterterm graphs, up to the numbering of the
vertices. The 53 include the six graphs `IsDressedLoopInsertion`. -/
theorem card_Id : Nat.card (Diagrams (InGroupBare fun C g => IsSetId C g)) = 15 ∧
    Nat.card (Diagrams (InGroup fun C g => IsSetId C g)) = 53 := by
  obtain ⟨a, b⟩ := card_label (j := .Id) (by decide) fun _ _ => lookup_eq_Id_iff_isSetId
  exact ⟨a.trans (by decide +kernel), b.trans (by decide +kernel)⟩

/-- The kinds of the counterterm vertices and their levels in a row. -/
def counterterms {N : ℕ} (E : Entry N) : Multiset (Wick.VertexKind × ℕ) :=
  (Finset.univ : Finset (Graded.CtVertex E.row.kinds)).val.map fun t =>
    (E.row.kinds t.1, E.row.grad t)

/-- **The counterterms of the 53 rows of I(d)**: none in 15 rows, one of level `0` in 24, two of
level `0` in 8, one electron counterterm of level `1` in 4, and one `photonCt` of level `2` in 2. -/
theorem rowsD_counterterms :
    let rows := (List.range 10).flatMap fun n => ((only roster .Id).rows n).map counterterms
    rows.count 0 = 15 ∧ rows.count {(.gaugeCt, 0)} = 12 ∧ rows.count {(.fermionCt, 0)} = 12 ∧
      rows.count {(.gaugeCt, 0), (.gaugeCt, 0)} = 1 ∧
      rows.count {(.fermionCt, 0), (.gaugeCt, 0)} = 4 ∧
      rows.count {(.fermionCt, 0), (.fermionCt, 0)} = 3 ∧
      rows.count {(.gaugeCt, 1)} = 2 ∧ rows.count {(.fermionCt, 1)} = 2 ∧
      rows.count {(.photonCt, 2)} = 2 ∧ rows.length = 53 := by
  decide +kernel

end QED.FourLoop

end
