/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.CheckThree0
public import QED.FourLoop.Groups.CheckThree1
public import QED.FourLoop.Groups.CheckThree2
public import QED.FourLoop.Groups.CheckThree3
public import QED.FourLoop.Groups.CheckThree4
public import QED.FourLoop.Groups.CheckThree5
public import QED.FourLoop.Groups.CheckThree6
public import QED.FourLoop.Groups.CheckThree7
public import QED.FourLoop.Groups.LabelsB
public import QED.FourLoop.Groups.LabelsC

/-!
# The label III is the shape III

As `Groups/LabelsB.lean` and `Groups/LabelsC.lean` for the groups II(b) and I(c), with the numbers
of diagrams.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign QED.ChainPilot
open QED.OrderNine.Campaign.Ledger (roster)
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.SetCLink
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}

/-! ### The rows -/

theorem labelledThree : ∀ N, ∀ E ∈ roster.rows N, LabelledThree E := by
  intro N E hE
  change E ∈ Ledger.rows N at hE
  unfold Ledger.rows at hE
  split at hE
  · exact CheckThree.rows4_0 E hE
  · simp only [Ledger.joined5, List.mem_append] at hE
    rcases hE with h | h
    exacts [CheckThree.rows5_0 E h, CheckThree.rows5_1 E h]
  · simp only [Ledger.joined6, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h
    exacts [CheckThree.rows6_0 E h, CheckThree.rows6_1 E h, CheckThree.rows6_2 E h,
      CheckThree.rows6_3 E h, CheckThree.rows6_4 E h, CheckThree.rows6_5 E h]
  · simp only [Ledger.joined7, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h | h | h | h | h
    exacts [CheckThree.rows7_0 E h, CheckThree.rows7_1 E h, CheckThree.rows7_2 E h,
      CheckThree.rows7_3 E h, CheckThree.rows7_4 E h, CheckThree.rows7_5 E h,
      CheckThree.rows7_6 E h, CheckThree.rows7_7 E h, CheckThree.rows7_8 E h,
      CheckThree.rows7_9 E h]
  · simp only [Ledger.joined8, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    exacts [CheckThree.rows8_0 E h, CheckThree.rows8_1 E h, CheckThree.rows8_2 E h,
      CheckThree.rows8_3 E h, CheckThree.rows8_4 E h, CheckThree.rows8_5 E h,
      CheckThree.rows8_6 E h, CheckThree.rows8_7 E h, CheckThree.rows8_8 E h,
      CheckThree.rows8_9 E h, CheckThree.rows8_10 E h, CheckThree.rows8_11 E h,
      CheckThree.rows8_12 E h, CheckThree.rows8_13 E h, CheckThree.rows8_14 E h,
      CheckThree.rows8_15 E h]
  · simp only [Ledger.joined9, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h | h | h | h | h | h
    exacts [CheckThree.rows9_0 E h, CheckThree.rows9_1 E h, CheckThree.rows9_2 E h,
      CheckThree.rows9_3 E h, CheckThree.rows9_4 E h, CheckThree.rows9_5 E h,
      CheckThree.rows9_6 E h, CheckThree.rows9_7 E h, CheckThree.rows9_8 E h,
      CheckThree.rows9_9 E h, CheckThree.rows9_10 E h]
  · exact absurd hE List.not_mem_nil

/-- No row of the table for I(a) has the shape III. -/
theorem chain_rowsThree : ∀ n : Fin 10, ∀ R ∈ Eight.table.entries n.val, ¬ IsSetIII R.rep 0 := by
  decide +kernel

/-- Every counterterm vertex of a row with the label III is a `photonCt` of level `0` or an electron
counterterm of level at most `1`. -/
theorem level_rowsThree : ∀ n : Fin 10, ∀ E ∈ (only roster .III).rows n.val,
    ∀ t : Graded.CtVertex E.row.kinds,
      E.row.grad t = 0 ∨ E.row.grad t = 1 ∧ E.row.kinds t.1 ≠ .photonCt := by
  decide +kernel

/-- **III and I(a) are disjoint** at order nine. -/
theorem not_isSetIII_and_isVPChain (hg : Graded.gradedOrder κ g = 9) :
    ¬ (IsSetIII C g ∧ VPChain.IsVPChain 3 C) := by
  rintro ⟨hs, h⟩
  have he : g = 0 := ChainProof.EG4.grading_eq_zero_of_isVPChain h hg
  obtain ⟨R, hR, π, hκ, rfl⟩ := Words.complete Eight.table h
  subst he
  rw [← gradMap_zero π hκ, isSetIII_relabel] at hs
  exact chain_rowsThree ⟨N, size_lt hg⟩ R hR hs

/-! ### Labels and shapes -/

theorem shapeThree_of_selects {j : Job} (h : selects (only roster j) C g) :
    IsSetIII C g ↔ j = .III := by
  obtain ⟨E, hE, π, hκ, rfl, rfl⟩ := h
  obtain ⟨hE, hj⟩ := List.mem_filter.mp hE
  rw [isSetIII_relabel, ← of_decide_eq_true hj]
  exact labelledThree N E hE

/-- **The label III is the shape III**, for all one-particle-irreducible graded contractions of
order nine. -/
theorem lookup_eq_III_iff_isSetIII (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    lookup roster C g = .III ↔ IsSetIII C g := by
  constructor
  · exact fun h => (shapeThree_of_selects (row_of_lookup hi (by decide) h)).mpr rfl
  · intro h
    refine (shapeThree_of_selects (label_of_complement hg ⟨⟨⟨⟨hi, h.not_odd⟩, fun hv => ?_⟩,
      fun hm => ?_⟩, h.not_openLineOnly⟩)).mp h
    · exact not_isSetIII_and_isVPChain hg ⟨h, hv⟩
    · exact not_isSetIII_and_isSetIb ⟨h, isSetIb_of_selects hm⟩

/-- **The 15 insertions of group II(b) are the graphs of group III with an electron counterterm of
level `1`** at order nine. -/
theorem isLevelOneVPInsertion_iff_touched (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    IsLevelOneVPInsertion C g ↔ IsSetIII C g ∧ Touched g := by
  rw [← lookup_eq_III_iff hg hi, lookup_eq_III_iff_isSetIII hg hi]

/-- **III and I(c) are disjoint** at order nine, and III has none of the six insertions of I(c). -/
theorem not_isSetIII_and_isSetIc (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    ¬ (IsSetIII C g ∧ IsSetIc C g) ∧ ¬ (IsSetIII C g ∧ IsDressedLoopInsertion C g) := by
  constructor
  · rintro ⟨h, h'⟩
    exact absurd (((lookup_eq_III_iff_isSetIII hg hi).mpr h).symm.trans
      ((lookup_eq_Ic_iff hg hi).mpr h')) (by decide)
  · rintro ⟨h, h'⟩
    exact absurd (((lookup_eq_III_iff_isSetIII hg hi).mpr h).symm.trans
      ((lookup_eq_Id_iff hg hi).mpr h').1) (by decide)

/-- **The counterterms of group III**: at order nine every counterterm vertex has level `0`, or it
is an electron counterterm of level `1`. -/
theorem IsSetIII.level (h : IsSetIII C g) (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C)
    (t : Graded.CtVertex κ) : g t = 0 ∨ g t = 1 ∧ κ t.1 ≠ .photonCt := by
  obtain ⟨E, hE, π, hκ, rfl, rfl⟩ :=
    row_of_lookup hi (by decide) ((lookup_eq_III_iff_isSetIII hg hi).mpr h)
  obtain ⟨t, rfl⟩ := (ctMap π hκ).surjective t
  have h := level_rowsThree ⟨N, size_lt E.degree⟩ E hE t
  rw [gradMap, Equiv.symm_apply_apply]
  exact h.imp_right fun h => ⟨h.1, fun he => h.2 ((hκ t.1).symm.trans he)⟩

/-- **The amplitude with the label III is the sum of all one-particle-irreducible graphs of the
shape III** at order nine. -/
theorem raw_III_shape : raw (lookup roster) .III = shapeAmplitude fun C g => IsSetIII C g :=
  raw_eq (by decide) (by decide) fun _ _ => lookup_eq_III_iff_isSetIII

/-! ### Counts -/

/-- **Group III has 150 diagrams**, and 825 with the counterterm graphs. -/
theorem card_III : Nat.card (Diagrams (InGroupBare fun C g => IsSetIII C g)) = 150 ∧
    Nat.card (Diagrams (InGroup fun C g => IsSetIII C g)) = 825 := by
  obtain ⟨a, b⟩ := card_label (j := .III) (by decide) fun _ _ => lookup_eq_III_iff_isSetIII
  exact ⟨a.trans (by decide +kernel), b.trans (by decide +kernel)⟩

end QED.FourLoop

end
