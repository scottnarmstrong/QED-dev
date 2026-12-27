/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.CheckL0
public import QED.FourLoop.Groups.CheckL1
public import QED.FourLoop.Groups.CheckL2
public import QED.FourLoop.Groups.CheckL3
public import QED.FourLoop.Groups.CheckL4
public import QED.FourLoop.Groups.CheckL5
public import QED.FourLoop.Groups.CheckL6
public import QED.FourLoop.Groups.CheckL7
public import QED.FourLoop.Groups.LabelsB

/-!
# The labels IV(a), IV(b), IV(c), IV(d) are the shapes, and the numbers of diagrams

As `Groups/Labels.lean` for the other groups, and the numbers of diagrams as in
`Groups/Count.lean`. In particular the four light-by-light groups, and all groups before them, have
no graph in common.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign QED.ChainPilot
open QED.OrderNine.Campaign.Ledger (roster)
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.SetCLink
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}

/-! ### The rows -/

theorem labelledL : ∀ N, ∀ E ∈ roster.rows N, LabelledL E := by
  intro N E hE
  change E ∈ Ledger.rows N at hE
  unfold Ledger.rows at hE
  split at hE
  · exact CheckL.rows4_0 E hE
  · simp only [Ledger.joined5, List.mem_append] at hE
    rcases hE with h | h
    exacts [CheckL.rows5_0 E h, CheckL.rows5_1 E h]
  · simp only [Ledger.joined6, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h
    exacts [CheckL.rows6_0 E h, CheckL.rows6_1 E h, CheckL.rows6_2 E h, CheckL.rows6_3 E h,
      CheckL.rows6_4 E h, CheckL.rows6_5 E h]
  · simp only [Ledger.joined7, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h | h | h | h | h
    exacts [CheckL.rows7_0 E h, CheckL.rows7_1 E h, CheckL.rows7_2 E h, CheckL.rows7_3 E h,
      CheckL.rows7_4 E h, CheckL.rows7_5 E h, CheckL.rows7_6 E h, CheckL.rows7_7 E h,
      CheckL.rows7_8 E h, CheckL.rows7_9 E h]
  · simp only [Ledger.joined8, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    exacts [CheckL.rows8_0 E h, CheckL.rows8_1 E h, CheckL.rows8_2 E h, CheckL.rows8_3 E h,
      CheckL.rows8_4 E h, CheckL.rows8_5 E h, CheckL.rows8_6 E h, CheckL.rows8_7 E h,
      CheckL.rows8_8 E h, CheckL.rows8_9 E h, CheckL.rows8_10 E h, CheckL.rows8_11 E h,
      CheckL.rows8_12 E h, CheckL.rows8_13 E h, CheckL.rows8_14 E h, CheckL.rows8_15 E h]
  · simp only [Ledger.joined9, List.mem_append, or_assoc] at hE
    rcases hE with h | h | h | h | h | h | h | h | h | h | h
    exacts [CheckL.rows9_0 E h, CheckL.rows9_1 E h, CheckL.rows9_2 E h, CheckL.rows9_3 E h,
      CheckL.rows9_4 E h, CheckL.rows9_5 E h, CheckL.rows9_6 E h, CheckL.rows9_7 E h,
      CheckL.rows9_8 E h, CheckL.rows9_9 E h, CheckL.rows9_10 E h]
  · exact absurd hE List.not_mem_nil

/-- No row of the table for I(a) has the shape IV(d). -/
theorem chain_rowsL : ∀ n : Fin 10, ∀ R ∈ Eight.table.entries n.val, ¬ IsSetIVd R.rep 0 := by
  decide +kernel

/-- Every counterterm vertex of a row with the label IV(a) is a `photonCt` of level `0`. -/
theorem photon_rowsL : ∀ n : Fin 10, ∀ E ∈ (only roster .IVa).rows n.val,
    ∀ t : Graded.CtVertex E.row.kinds, E.row.kinds t.1 = .photonCt ∧ E.row.grad t = 0 := by
  decide +kernel

/-- **IV(d) and I(a) are disjoint** at order nine. -/
theorem not_isSetIVd_and_isVPChain (hg : Graded.gradedOrder κ g = 9) :
    ¬ (IsSetIVd C g ∧ VPChain.IsVPChain 3 C) := by
  rintro ⟨h', h⟩
  have he : g = 0 := ChainProof.EG4.grading_eq_zero_of_isVPChain h hg
  obtain ⟨R, hR, π, hκ, rfl⟩ := Words.complete Eight.table h
  have hr := chain_rowsL ⟨N, size_lt hg⟩ R hR
  subst he
  rw [← gradMap_zero π hκ, isSetIVd_relabel] at h'
  exact hr h'

/-! ### Labels and shapes -/

theorem shapeL_of_selects {j : Job} (h : selects (only roster j) C g) :
    (IsSetIVa C g ↔ j = .IVa) ∧ (IsSetIVb C g ↔ j = .IVb) ∧ (IsSetIVc C g ↔ j = .IVc) ∧
      (IsSetIVd C g ↔ j = .IVd) := by
  obtain ⟨E, hE, π, hκ, rfl, rfl⟩ := h
  obtain ⟨hE, hj⟩ := List.mem_filter.mp hE
  rw [isSetIVa_relabel, isSetIVb_relabel, isSetIVc_relabel, isSetIVd_relabel,
    ← of_decide_eq_true hj]
  exact labelledL N E hE

/-- A graph without odd loop whose external photon ends on a closed loop has a row. -/
theorem label_of_not_probe (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C)
    (ho : ¬ CyclePilot.HasOddCycle C) (hp : ¬ ProbeOnOpenLine C) :
    selects (only roster (lookup roster C g)) C g := by
  obtain ⟨h₁, h₂, -, -, -, -, h₃⟩ := not_other_of_not_probe (g := g) hp
  exact label_of_complement hg ⟨⟨⟨⟨hi, ho⟩, h₁⟩, fun hm => h₂ (isSetIb_of_selects hm)⟩, h₃⟩

/-- **The label IV(a) is the shape IV(a)**, for all one-particle-irreducible graded contractions of
order nine. -/
theorem lookup_eq_IVa_iff (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    lookup roster C g = .IVa ↔ IsSetIVa C g :=
  ⟨fun h => (shapeL_of_selects (row_of_lookup hi (by decide) h)).1.mpr rfl, fun h =>
    (shapeL_of_selects (label_of_not_probe hg hi (h.not_odd hg) h.not_probe)).1.mp h⟩

/-- **The label IV(b) is the shape IV(b)**, for all one-particle-irreducible graded contractions of
order nine. -/
theorem lookup_eq_IVb_iff (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    lookup roster C g = .IVb ↔ IsSetIVb C g :=
  ⟨fun h => (shapeL_of_selects (row_of_lookup hi (by decide) h)).2.1.mpr rfl, fun h =>
    (shapeL_of_selects (label_of_not_probe hg hi (h.not_odd hg)
      (IsLightByLightVertex.not_probe h))).2.1.mp h⟩

/-- **The label IV(c) is the shape IV(c)**, for all one-particle-irreducible graded contractions of
order nine. -/
theorem lookup_eq_IVc_iff (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    lookup roster C g = .IVc ↔ IsSetIVc C g :=
  ⟨fun h => (shapeL_of_selects (row_of_lookup hi (by decide) h)).2.2.1.mpr rfl, fun h =>
    (shapeL_of_selects (label_of_not_probe hg hi h.not_odd
      (IsLightByLightVertex.not_probe h))).2.2.1.mp h⟩

/-- **The label IV(d) is the shape IV(d)**, for all one-particle-irreducible graded contractions of
order nine. -/
theorem lookup_eq_IVd_iff (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C) :
    lookup roster C g = .IVd ↔ IsSetIVd C g := by
  constructor
  · exact fun h => (shapeL_of_selects (row_of_lookup hi (by decide) h)).2.2.2.mpr rfl
  · intro h
    refine (shapeL_of_selects (label_of_complement hg ⟨⟨⟨⟨hi, h.not_odd⟩, fun hv => ?_⟩,
      fun hm => ?_⟩, h.not_element.2.2.2.2.2⟩)).2.2.2.mp h
    · exact not_isSetIVd_and_isVPChain hg ⟨h, hv⟩
    · exact h.not_element.1 (isSetIb_of_selects hm)

/-- **The graphs of IV(a) have no electron counterterm**: every counterterm vertex is a `photonCt`
of level `0`. -/
theorem IsSetIVa.counterterm (h : IsSetIVa C g) (hg : Graded.gradedOrder κ g = 9)
    (hi : IsOnePI C) (t : Graded.CtVertex κ) : κ t.1 = .photonCt ∧ g t = 0 := by
  obtain ⟨E, hE, π, hκ, rfl, rfl⟩ :=
    row_of_lookup hi (by decide) ((lookup_eq_IVa_iff hg hi).mpr h)
  obtain ⟨t, rfl⟩ := (ctMap π hκ).surjective t
  have h := photon_rowsL ⟨N, size_lt E.degree⟩ E hE t
  refine ⟨(hκ t.1).trans h.1, ?_⟩
  rw [gradMap, Equiv.symm_apply_apply]
  exact h.2

/-- **The amplitude with the label IV(a) is the sum of all one-particle-irreducible graphs of the
shape IV(a)** at order nine. -/
theorem raw_IVa : raw (lookup roster) .IVa = shapeAmplitude fun C g => IsSetIVa C g :=
  raw_eq (by decide) (by decide) fun _ _ => lookup_eq_IVa_iff

/-! ### Counts -/

/-- **Group IV(a) has 18 diagrams**, and 54 with the counterterm graphs. -/
theorem card_IVa : Nat.card (Diagrams (InGroupBare fun C g => IsSetIVa C g)) = 18 ∧
    Nat.card (Diagrams (InGroup fun C g => IsSetIVa C g)) = 54 := by
  obtain ⟨a, b⟩ := card_label (j := .IVa) (by decide) fun _ _ => lookup_eq_IVa_iff
  exact ⟨a.trans (by decide +kernel), b.trans (by decide +kernel)⟩

/-- **Group IV(b) has 60 diagrams**, and 108 with the counterterm graphs. -/
theorem card_IVb : Nat.card (Diagrams (InGroupBare fun C g => IsSetIVb C g)) = 60 ∧
    Nat.card (Diagrams (InGroup fun C g => IsSetIVb C g)) = 108 := by
  obtain ⟨a, b⟩ := card_label (j := .IVb) (by decide) fun _ _ => lookup_eq_IVb_iff
  exact ⟨a.trans (by decide +kernel), b.trans (by decide +kernel)⟩

/-- **Group IV(c) has 48 diagrams**, and 78 with the counterterm graphs. -/
theorem card_IVc : Nat.card (Diagrams (InGroupBare fun C g => IsSetIVc C g)) = 48 ∧
    Nat.card (Diagrams (InGroup fun C g => IsSetIVc C g)) = 78 := by
  obtain ⟨a, b⟩ := card_label (j := .IVc) (by decide) fun _ _ => lookup_eq_IVc_iff
  exact ⟨a.trans (by decide +kernel), b.trans (by decide +kernel)⟩

/-- **Group IV(d) has 18 diagrams**, and no counterterm graph. -/
theorem card_IVd : Nat.card (Diagrams (InGroupBare fun C g => IsSetIVd C g)) = 18 ∧
    Nat.card (Diagrams (InGroup fun C g => IsSetIVd C g)) = 18 := by
  obtain ⟨a, b⟩ := card_label (j := .IVd) (by decide) fun _ _ => lookup_eq_IVd_iff
  exact ⟨a.trans (by decide +kernel), b.trans (by decide +kernel)⟩

/-! ### The external photon on a closed loop -/

/-- The external photon ends on a closed loop. -/
def OnLoop (C : Contraction 1 1 κ) : Prop :=
  ∃ r, C.1.2 (.inl 0) = .inr r ∧ ¬ OnOpenLine C r.1

instance : Decidable (OnLoop C) := by unfold OnLoop; infer_instance

theorem onLoop_iff : OnLoop C ↔ ¬ ProbeOnOpenLine C := by
  unfold OnLoop ProbeOnOpenLine
  push Not
  rfl

theorem onLoop_rows : ∀ n : Fin 10, ∀ E ∈ roster.rows n.val, OnLoop E.row.rep →
    E.job = .IVa ∨ E.job = .IVb ∨ E.job = .IVc := by decide +kernel

/-- **All graphs whose external photon ends on a closed loop are in IV(a), IV(b) or IV(c)**, for the
one-particle-irreducible graphs of order nine without odd loop. (The graphs with an odd loop cancel
in pairs.) -/
theorem onLoop_groups (hg : Graded.gradedOrder κ g = 9) (hi : IsOnePI C)
    (ho : ¬ CyclePilot.HasOddCycle C) :
    OnLoop C ↔ IsSetIVa C g ∨ IsSetIVb C g ∨ IsSetIVc C g := by
  constructor
  · intro h
    rw [← lookup_eq_IVa_iff hg hi, ← lookup_eq_IVb_iff hg hi, ← lookup_eq_IVc_iff hg hi]
    obtain ⟨E, hE, π, hκ, h₁, -⟩ := label_of_not_probe hg hi ho (onLoop_iff.mp h)
    obtain ⟨hE, hj⟩ := List.mem_filter.mp hE
    rw [← of_decide_eq_true hj]
    refine onLoop_rows ⟨N, size_lt E.degree⟩ E hE ?_
    subst h₁
    obtain ⟨r, hr, hn⟩ := h
    obtain ⟨r, rfl⟩ := (psMap π hκ).surjective r
    exact ⟨r, (probe_relabel π hκ _ r).mp hr, fun h => hn ((onOpenLine_relabel π hκ _ r.1).mpr h)⟩
  · rw [onLoop_iff]
    rintro (h | h | h)
    exacts [h.not_probe, IsLightByLightVertex.not_probe h, IsLightByLightVertex.not_probe h]

end QED.FourLoop

end
