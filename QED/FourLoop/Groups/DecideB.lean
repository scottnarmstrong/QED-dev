/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Shapes
public import QED.FourLoop.Groups.Decide
public import QED.FourLoop.Groups.ShapesB
public import QED.FourLoop.Roster.SpectatorBase

/-!
# The shapes of group II(b): renumbering, parity, disjointness, and the finite search

As `Groups/Relabel.lean` and `Groups/Decide.lean` for the other shapes. `LabelledB` is the property
that is checked for each row of the generated table.
-/

@[expose] public section

open QED.WickModel QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainPilot
open QED.OrderNine.Campaign
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}

/-! ### Renumbering -/

section Relabel

variable (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)

theorem isSetIIb_relabel (C : Contraction 1 1 κ) (g : Graded.Grading κ) :
    IsSetIIb (relabelK π hκ C) (gradMap π hκ g) ↔ IsSetIIb C g := by
  unfold IsSetIIb
  iterate 8
    rw [← (psMap π hκ).exists_congr_right]
    refine exists_congr fun _ => ?_
  rw [← π.forall_congr_right]
  simp only [psMap_fst, onOpenLine_relabel, sameElement_relabel, photon_relabel,
    isVPElement_relabel]

theorem isLevelOneVPInsertion_relabel (C : Contraction 1 1 κ) (g : Graded.Grading κ) :
    IsLevelOneVPInsertion (relabelK π hκ C) (gradMap π hκ g) ↔ IsLevelOneVPInsertion C g := by
  refine and_congr ?_ ?_
  · iterate 4
      rw [← (psMap π hκ).exists_congr_right]
      refine exists_congr fun _ => ?_
    rw [← π.forall_congr_right]
    simp only [psMap_fst, onOpenLine_relabel, sameElement_relabel, photon_relabel,
      isVPElement_relabel]
  · rw [← (ctMap π hκ).exists_congr_right]
    refine exists_congr fun t₀ => and_congr (onOpenLine_relabel π hκ C t₀.1) (and_congr ?_ ?_)
    · rw [gradMap, Equiv.symm_apply_apply]
    · rw [← (ctMap π hκ).forall_congr_right]
      exact forall_congr' fun t => imp_congr (onOpenLine_relabel π hκ C t.1)
        (ctMap π hκ).injective.eq_iff

end Relabel

/-! ### Parity -/

theorem IsSetIIb.not_odd (h : IsSetIIb C g) : ¬ CyclePilot.HasOddCycle C := by
  obtain ⟨s, x, y, t, s', x', y', t', hs, hx, he, hy, ht, hs', hx', -, he', hy', ht', hv⟩ := h
  refine OrderNine.Campaign.no_odd fun v hc => ?_
  rcases (hv v.1).resolve_left fun h => onOpenLine_fermion h hc with h | h
  · exact even_of_ends he (photon_symm hx) (not_same_of_open he.1 hs) hy
      (not_same_of_open he.1 ht) v h
  · exact even_of_ends he' (photon_symm hx') (not_same_of_open he'.1 hs') hy'
      (not_same_of_open he'.1 ht') v h

theorem IsLevelOneVPInsertion.not_odd (h : IsLevelOneVPInsertion C g) :
    ¬ CyclePilot.HasOddCycle C := by
  obtain ⟨⟨s, x, y, t, hs, hx, he, hy, ht, hv⟩, -⟩ := h
  refine OrderNine.Campaign.no_odd fun v hc => ?_
  refine even_of_ends he (photon_symm hx) (not_same_of_open he.1 hs) hy
    (not_same_of_open he.1 ht) v ?_
  exact (hv v.1).resolve_left fun h => onOpenLine_fermion h hc

theorem IsSetIIb.not_openLineOnly (h : IsSetIIb C g) : ¬ ThreeLoop.IsOpenLineOnly C := by
  obtain ⟨s, x, y, t, s', x', y', t', -, -, he, -⟩ := h
  exact he.not_openLineOnly

theorem IsLevelOneVPInsertion.not_openLineOnly (h : IsLevelOneVPInsertion C g) :
    ¬ ThreeLoop.IsOpenLineOnly C := by
  obtain ⟨⟨s, x, y, t, -, -, he, -⟩, -⟩ := h
  exact he.not_openLineOnly

/-! ### Disjointness -/

/-- **II(b) and the insertions are disjoint**: two elements are not one. -/
theorem not_isSetIIb_and_isLevelOneVPInsertion :
    ¬ (IsSetIIb C g ∧ IsLevelOneVPInsertion C g) := by
  rintro ⟨⟨_, x, _, _, _, x', _, _, -, -, he, -, -, -, -, hn, he', -⟩,
    ⟨⟨_, u, _, _, -, -, -, -, -, hu⟩, -⟩⟩
  exact hn (((hu x.1).resolve_left he.1).symm.trans ((hu x'.1).resolve_left he'.1))

/-- **II(b) and II(a) are disjoint**: two elements are not one. -/
theorem not_isSetIIb_and_isSetIIa : ¬ (IsSetIIb C g ∧ IsSetIIa C g) := by
  rintro ⟨⟨_, x, _, _, _, x', _, _, -, -, he, -, -, -, -, hn, he', -⟩,
    ⟨_, u, _, _, -, -, -, -, -, hu⟩⟩
  exact hn (((hu x.1).resolve_left he.1).symm.trans ((hu x'.1).resolve_left he'.1))

/-- **II(b) and I(b) are disjoint**: the fourth-order element of I(b) would be a second-order
element of II(b). -/
theorem not_isSetIIb_and_isSetIb : ¬ (IsSetIIb C g ∧ IsSetIb C g) := by
  rintro ⟨⟨_, u, _, _, _, u', _, _, -, -, hu, -, -, -, -, -, hu', -, -, h⟩,
    ⟨_, x, _, x', _, _, -, -, he, -, hn, he', -⟩⟩
  rcases (h x'.1).resolve_left he'.1 with h | h
  · exact absurd (hu.order_unique he' h) (by decide)
  · exact absurd (hu'.order_unique he' h) (by decide)

/-! ### Finite search -/

/-- A photon line that leaves the open line and comes back through an element of order `2` other
than the element of `x`, so that these two elements and the open line are the whole graph. -/
def SecondLine (C : Contraction 1 1 κ) (g : Graded.Grading κ) (x : Wick.PhotonSlot κ) : Prop :=
  ∃ s' : Wick.PhotonSlot κ, OnOpenLine C s'.1 ∧ ∃ x', C.1.2 (.inr s') = .inr x' ∧
    ¬ SameElement C x.1 x'.1 ∧ Step C g 1 x' fun t' => OnOpenLine C t'.1 ∧
      ∀ v : Fin N, OnOpenLine C v ∨ SameElement C x.1 v ∨ SameElement C x'.1 v

instance (x : Wick.PhotonSlot κ) : Decidable (SecondLine C g x) := by
  unfold SecondLine; infer_instance

/-- Two photon lines that leave the open line and come back, each through its own element of order
`2`. -/
def TwoLines (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop :=
  ∃ s : Wick.PhotonSlot κ, OnOpenLine C s.1 ∧ ∃ x, C.1.2 (.inr s) = .inr x ∧
    Step C g 1 x fun t => OnOpenLine C t.1 ∧ SecondLine C g x

instance : Decidable (TwoLines C g) := by unfold TwoLines; infer_instance

theorem isSetIIb_iff : IsSetIIb C g ↔ TwoLines C g := by
  simp only [IsSetIIb, TwoLines, SecondLine, step_iff]
  constructor
  · rintro ⟨s, x, y, t, s', x', y', t', hs, hx, he, hy, ht, hs', hx', hn, he', hy', ht', hv⟩
    exact ⟨s, hs, x, hx, y, t, he, hy, ht, s', hs', x', hx', hn, y', t', he', hy', ht', hv⟩
  · rintro ⟨s, hs, x, hx, y, t, he, hy, ht, s', hs', x', hx', hn, y', t', he', hy', ht', hv⟩
    exact ⟨s, x, y, t, s', x', y', t', hs, hx, he, hy, ht, hs', hx', hn, he', hy', ht', hv⟩

theorem isLevelOneVPInsertion_iff : IsLevelOneVPInsertion C g ↔
    (∃ t₀ : Graded.CtVertex κ, g t₀ = 1 ∧ OnOpenLine C t₀.1 ∧
      ∀ t : Graded.CtVertex κ, OnOpenLine C t.1 → t = t₀) ∧ OneStep C g 1 := by
  simp only [IsLevelOneVPInsertion, OneStep, step_iff]
  constructor
  · rintro ⟨⟨s, x, y, t, hs, hx, he, hy, ht, hv⟩, t₀, h₀, h₁, h₂⟩
    exact ⟨⟨t₀, h₁, h₀, h₂⟩, s, hs, x, hx, y, t, he, hy, ht, hv⟩
  · rintro ⟨⟨t₀, h₁, h₀, h₂⟩, s, hs, x, hx, y, t, he, hy, ht, hv⟩
    exact ⟨⟨s, x, y, t, hs, hx, he, hy, ht, hv⟩, t₀, h₀, h₁, h₂⟩

instance : Decidable (IsSetIIb C g) := decidable_of_iff _ isSetIIb_iff.symm
instance : Decidable (IsLevelOneVPInsertion C g) :=
  decidable_of_iff _ isLevelOneVPInsertion_iff.symm

/-- The label of the row is II(b) exactly if the graph has this shape, and the graph is an insertion
exactly if the label is III and a vertex on an electron line has level `1`. -/
def LabelledB {N : ℕ} (E : Entry N) : Prop :=
  (IsSetIIb E.row.rep E.row.grad ↔ E.job = .IIb) ∧
    (IsLevelOneVPInsertion E.row.rep E.row.grad ↔
      E.job = .III ∧ Spectator.touches E.row = true)

instance {N : ℕ} (E : Entry N) : Decidable (LabelledB E) := by unfold LabelledB; infer_instance

end QED.FourLoop

end
