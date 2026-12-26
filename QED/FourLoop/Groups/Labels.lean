/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Check0
public import QED.FourLoop.Groups.Check1
public import QED.FourLoop.Groups.Check2
public import QED.FourLoop.Groups.Check3
public import QED.FourLoop.Groups.Check4
public import QED.FourLoop.Groups.Check5
public import QED.FourLoop.Groups.Check6
public import QED.FourLoop.Groups.Check7
public import QED.FourLoop.Roster.RosterComplete
public import QED.FourLoop.Statement.OrderNinePair

/-!
# The labels II(a), II(c), I(b) are the shapes, and the amplitudes are those of the shapes

The generated table lists every one-particle-irreducible contraction of order nine without an odd
loop, except the groups I(a), I(b) and V, which have their own definitions. So a statement on labels
follows from the check of the rows and from the invariance of the shapes under relabelling. All
theorems assume the 1PI property and total graded order nine, because the table lists only such
graphs.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign QED.ChainPilot
open QED.OrderNine.Campaign.Ledger (roster)
open QED.TwoLoop.Relabel QED.GradedProof.VP2
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}

/-! ### The rows -/

theorem labelled : ∀ N, ∀ E ∈ roster.rows N, Labelled E := by
  intro N E hE
  change E ∈ Ledger.rows N at hE
  unfold Ledger.rows at hE
  split at hE
  · exact Check.rows4_0 E hE
  · simp only [Ledger.joined5, List.mem_append] at hE
    rcases hE with h | h
    exacts [Check.rows5_0 E h, Check.rows5_1 E h]
  · simp only [Ledger.joined6, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h
    exacts [Check.rows6_0 E h, Check.rows6_1 E h, Check.rows6_2 E h, Check.rows6_3 E h,
      Check.rows6_4 E h, Check.rows6_5 E h]
  · simp only [Ledger.joined7, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h | h | h | h | h
    exacts [Check.rows7_0 E h, Check.rows7_1 E h, Check.rows7_2 E h, Check.rows7_3 E h,
      Check.rows7_4 E h, Check.rows7_5 E h, Check.rows7_6 E h, Check.rows7_7 E h,
      Check.rows7_8 E h, Check.rows7_9 E h]
  · simp only [Ledger.joined8, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    exacts [Check.rows8_0 E h, Check.rows8_1 E h, Check.rows8_2 E h, Check.rows8_3 E h,
      Check.rows8_4 E h, Check.rows8_5 E h, Check.rows8_6 E h, Check.rows8_7 E h,
      Check.rows8_8 E h, Check.rows8_9 E h, Check.rows8_10 E h, Check.rows8_11 E h,
      Check.rows8_12 E h, Check.rows8_13 E h, Check.rows8_14 E h, Check.rows8_15 E h]
  · simp only [Ledger.joined9, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h | h | h | h | h | h
    exacts [Check.rows9_0 E h, Check.rows9_1 E h, Check.rows9_2 E h, Check.rows9_3 E h,
      Check.rows9_4 E h, Check.rows9_5 E h, Check.rows9_6 E h, Check.rows9_7 E h,
      Check.rows9_8 E h, Check.rows9_9 E h, Check.rows9_10 E h]
  · exact absurd hE List.not_mem_nil

/-- No row of the table for I(a) has one of the three shapes. -/
theorem chain_rows : ∀ n : Fin 10, ∀ R ∈ Eight.table.entries n.val,
    ¬ IsSetIIa R.rep 0 ∧ ¬ IsSetIIc R.rep 0 ∧ ¬ IsSetIb R.rep 0 := by decide +kernel

/-- Every row of the table for I(b) has the shape I(b). -/
theorem mixed_rows : ∀ n : Fin 10, ∀ E ∈ Mixed.table.rows n.val,
    IsSetIb E.row.rep E.row.grad := by decide +kernel

theorem size_lt (hg : Graded.gradedOrder κ g = 9) : N < 10 := by
  have h : ∑ _t : Fin N, 1 ≤ ∑ t, OpenCatalogue.cost g t :=
    Finset.sum_le_sum fun t _ => by
      have : 1 ≤ (κ t).order := by cases κ t <;> decide
      exact this.trans (Nat.le_add_right _ _)
  rw [OpenCatalogue.sum_cost, hg] at h
  simp at h
  omega

/-! ### Disjointness from I(a) -/

theorem not_shape_of_isVPChain (hg : Graded.gradedOrder κ g = 9) (h : VPChain.IsVPChain 3 C) :
    ¬ IsSetIIa C g ∧ ¬ IsSetIIc C g ∧ ¬ IsSetIb C g := by
  have he : g = 0 := ChainProof.EG4.grading_eq_zero_of_isVPChain h hg
  obtain ⟨R, hR, π, hκ, rfl⟩ := Words.complete Eight.table h
  have hr := chain_rows ⟨N, size_lt hg⟩ R hR
  subst he
  rw [← gradMap_zero π hκ, isSetIIa_relabel, isSetIIc_relabel, isSetIb_relabel]
  exact hr

/-- **II(a) and I(a) are disjoint** at order nine. -/
theorem not_isSetIIa_and_isVPChain (hg : Graded.gradedOrder κ g = 9) :
    ¬ (IsSetIIa C g ∧ VPChain.IsVPChain 3 C) := fun h => (not_shape_of_isVPChain hg h.2).1 h.1

/-- **II(c) and I(a) are disjoint** at order nine. -/
theorem not_isSetIIc_and_isVPChain (hg : Graded.gradedOrder κ g = 9) :
    ¬ (IsSetIIc C g ∧ VPChain.IsVPChain 3 C) := fun h => (not_shape_of_isVPChain hg h.2).2.1 h.1

/-- **I(b) and I(a) are disjoint** at order nine. -/
theorem not_isSetIb_and_isVPChain (hg : Graded.gradedOrder κ g = 9) :
    ¬ (IsSetIb C g ∧ VPChain.IsVPChain 3 C) := fun h => (not_shape_of_isVPChain hg h.2).2.2 h.1

/-! ### Labels and shapes -/

theorem isSetIb_of_selects (h : Mixed.selects Mixed.table C g) : IsSetIb C g := by
  obtain ⟨E, hE, π, hκ, rfl, rfl⟩ := h
  have hN : N < 10 := size_lt E.degree
  exact (isSetIb_relabel π hκ _ _).mpr (mixed_rows ⟨N, hN⟩ E hE)

/-- A contraction with a label is a relabelling of a row with this label. -/
theorem row_of_lookup (hi : IsOnePI C) {j : Job} (hj : j ≠ .unassigned)
    (hl : lookup roster C g = j) : selects (only roster j) C g := by
  have h : ¬ ∀ r ∈ roster.rows N, signature C g ≠ code r.row :=
    fun h => hj (hl.symm.trans ((missing roster).mpr h))
  push Not at h
  obtain ⟨r, hr, he⟩ := h
  obtain ⟨π, hκ, h₁, h₂⟩ := (identifies r.irreducible hi).mp he.symm
  have hs : selects (only roster r.job) C g :=
    ⟨r, List.mem_filter.mpr ⟨hr, by simp⟩, π, hκ, h₁, h₂⟩
  rwa [← (matched roster hs).symm.trans hl]

theorem shape_of_selects {j : Job} (h : selects (only roster j) C g) :
    (IsSetIIa C g ↔ j = .IIa) ∧ (IsSetIIc C g ↔ j = .IIc) ∧ ¬ IsSetIb C g := by
  obtain ⟨E, hE, π, hκ, rfl, rfl⟩ := h
  obtain ⟨hE, hj⟩ := List.mem_filter.mp hE
  rw [isSetIIa_relabel, isSetIIc_relabel, isSetIb_relabel, ← of_decide_eq_true hj]
  exact labelled N E hE

/-- A graph without odd loop that is not in I(a), I(b) or V has a row. -/
theorem label_of_complement (hg : Graded.gradedOrder κ g = 9) (hc : complement C g) :
    selects (only roster (lookup roster C g)) C g :=
  (by_job roster (Ledger.exhaustive C g hg hc)).mp ⟨hc, rfl⟩

/-- **The label II(a) is the shape II(a)**, for all one-particle-irreducible graded contractions of
order nine. -/
theorem lookup_eq_IIa_iff (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    lookup roster C g = .IIa ↔ IsSetIIa C g := by
  constructor
  · exact fun h => (shape_of_selects (row_of_lookup hi (by decide) h)).1.mpr rfl
  · intro h
    refine (shape_of_selects (label_of_complement hg ⟨⟨⟨⟨hi, h.not_odd⟩, fun hv => ?_⟩,
      fun hm => ?_⟩, h.not_openLineOnly⟩)).1.mp h
    · exact not_isSetIIa_and_isVPChain hg ⟨h, hv⟩
    · exact not_isSetIIa_and_isSetIb ⟨h, isSetIb_of_selects hm⟩

/-- **The label II(c) is the shape II(c)**, for all one-particle-irreducible graded contractions of
order nine. -/
theorem lookup_eq_IIc_iff (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    lookup roster C g = .IIc ↔ IsSetIIc C g := by
  constructor
  · exact fun h => (shape_of_selects (row_of_lookup hi (by decide) h)).2.1.mpr rfl
  · intro h
    refine (shape_of_selects (label_of_complement hg ⟨⟨⟨⟨hi, h.not_odd⟩, fun hv => ?_⟩,
      fun hm => ?_⟩, h.not_openLineOnly⟩)).2.1.mp h
    · exact not_isSetIIc_and_isVPChain hg ⟨h, hv⟩
    · exact not_isSetIIc_and_isSetIb ⟨h, isSetIb_of_selects hm⟩

/-- **The table of I(b) is the shape I(b)**, for all one-particle-irreducible graded contractions of
order nine. -/
theorem mixed_selects_iff (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    Mixed.selects Mixed.table C g ↔ IsSetIb C g := by
  refine ⟨isSetIb_of_selects, fun h => ?_⟩
  by_contra hm
  exact (shape_of_selects (label_of_complement hg ⟨⟨⟨⟨hi, h.not_odd⟩,
    fun hv => not_isSetIb_and_isVPChain hg ⟨h, hv⟩⟩, hm⟩, h.not_openLineOnly⟩)).2.2 h

/-! ### Amplitudes -/

/-- Two selections that agree on all graphs of order nine have the same sum of graphs. -/
theorem selected_congr {S T : Selection}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ),
      Graded.gradedOrder κ g = 9 → (S C g ↔ T C g)) :
    Campaign.selected S = Campaign.selected T := by
  classical
  funext P D p' p ε μ
  ext i j
  simp only [Campaign.selected, Graded.familyVertex, Matrix.of_apply, Graded.selectedPart]
  refine congrArg _ (Finset.sum_congr rfl fun n _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun g hg => ?_))
  refine Finset.sum_congr (Finset.filter_congr fun C _ => ?_) fun _ _ => rfl
  exact h C g (Finset.mem_filter.mp hg).2

theorem raw_eq {j : Job} (hj : j ≠ .unassigned) (hv : j ≠ .V) {S : Selection}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ),
      Graded.gradedOrder κ g = 9 → IsOnePI C → (lookup roster C g = j ↔ S C g)) :
    raw (lookup roster) j = Campaign.selected fun C g => IsOnePI C ∧ S C g := by
  rw [raw, ite_eq_right hv, add_zero]
  refine selected_congr fun C g hg => ?_
  constructor
  · exact fun ⟨hc, hl⟩ => ⟨hc.1.1.1.1, (h C g hg hc.1.1.1.1).mp hl⟩
  · rintro ⟨hi, hs⟩
    have hl := (h C g hg hi).mpr hs
    exact (by_job roster hj).mpr (row_of_lookup hi hj hl)

/-- **The amplitude with the label II(a) is the sum of all one-particle-irreducible graphs of the
shape II(a)** at order nine. -/
theorem raw_IIa : raw (lookup roster) .IIa = fun P D p' p ε =>
    Graded.familyVertex { P with ε } (flavors P) D
      (fun C g => IsOnePI C ∧ IsSetIIa C g) 9 p' p :=
  raw_eq (by decide) (by decide) fun _ _ => lookup_eq_IIa_iff

/-- **The amplitude with the label II(c) is the sum of all one-particle-irreducible graphs of the
shape II(c)** at order nine. -/
theorem raw_IIc : raw (lookup roster) .IIc = fun P D p' p ε =>
    Graded.familyVertex { P with ε } (flavors P) D
      (fun C g => IsOnePI C ∧ IsSetIIc C g) 9 p' p :=
  raw_eq (by decide) (by decide) fun _ _ => lookup_eq_IIc_iff

/-- **The amplitude of the table I(b) is the sum of all one-particle-irreducible graphs of the shape
I(b)** at order nine. -/
theorem mixed_selected : Mixed.selected = fun P D p' p ε =>
    Graded.familyVertex { P with ε } (flavors P) D
      (fun C g => IsOnePI C ∧ IsSetIb C g) 9 p' p := by
  refine selected_congr (S := Mixed.selects Mixed.table) fun C g hg => ?_
  constructor
  · intro h
    have hi := (Mixed.subset Mixed.table h).1.1
    exact ⟨hi, (mixed_selects_iff hg hi).mp h⟩
  · exact fun h => (mixed_selects_iff hg h.1).mpr h.2

/-- `knownPart` is the sum of the groups I(a) and I(b), both given by their shapes. -/
theorem knownPart_eq : knownPart =
    (fun P D p' p ε => Graded.familyVertex { P with ε } (flavors P) D
      (fun C _ => IsOnePI C ∧ VPChain.IsVPChain 3 C) 9 p' p) +
    fun P D p' p ε => Graded.familyVertex { P with ε } (flavors P) D
      (fun C g => IsOnePI C ∧ IsSetIb C g) 9 p' p := by
  rw [knownPart, mixed_selected]
  rfl

end QED.FourLoop

end
