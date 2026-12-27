/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.ShapesThree
public import QED.FourLoop.Groups.DecideB

/-!
# The shape of group III: renumbering, parity, disjointness, and the finite search

As `Groups/DecideB.lean` for group II(b). `LabelledThree` is the property that is checked for each
row of the generated table.
-/

@[expose] public section

open QED.WickModel QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainPilot
open QED.OrderNine.Campaign
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}

theorem isSetIII_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction 1 1 κ) (g : Graded.Grading κ) :
    IsSetIII (relabelK π hκ C) (gradMap π hκ g) ↔ IsSetIII C g := by
  unfold IsSetIII
  iterate 4
    rw [← (psMap π hκ).exists_congr_right]
    refine exists_congr fun _ => ?_
  rw [← π.forall_congr_right]
  simp only [psMap_fst, onOpenLine_relabel, sameElement_relabel, photon_relabel,
    isVPElement_relabel]

theorem IsSetIII.not_odd (h : IsSetIII C g) : ¬ CyclePilot.HasOddCycle C := by
  obtain ⟨s, x, y, t, hs, hx, he, hy, ht, hv⟩ := h
  refine OrderNine.Campaign.no_odd fun v hc => ?_
  refine even_of_ends he (photon_symm hx) (not_same_of_open he.1 hs) hy
    (not_same_of_open he.1 ht) v ?_
  exact (hv v.1).resolve_left fun h => onOpenLine_fermion h hc

theorem IsSetIII.not_openLineOnly (h : IsSetIII C g) : ¬ ThreeLoop.IsOpenLineOnly C := by
  obtain ⟨s, x, y, t, -, -, he, -⟩ := h
  exact he.not_openLineOnly

/-- The graphs of the shape `IsLevelOneVPInsertion` have the shape III. -/
theorem IsLevelOneVPInsertion.isSetIII (h : IsLevelOneVPInsertion C g) : IsSetIII C g := h.1

/-! ### Disjointness -/

/-- **III and II(a) are disjoint**: the only element has order `2`, not `4`. -/
theorem not_isSetIII_and_isSetIIa : ¬ (IsSetIII C g ∧ IsSetIIa C g) := by
  rintro ⟨⟨_, x, _, _, -, -, he, -, -, hv⟩, ⟨_, u, _, _, -, -, hu, -, -, -⟩⟩
  exact absurd (he.order_unique hu ((hv u.1).resolve_left hu.1)) (by decide)

/-- **III and II(b) are disjoint**: one element is not two. -/
theorem not_isSetIII_and_isSetIIb : ¬ (IsSetIII C g ∧ IsSetIIb C g) := by
  rintro ⟨⟨_, u, _, _, -, -, -, -, -, hu⟩,
    ⟨_, x, _, _, _, x', _, _, -, -, he, -, -, -, -, hn, he', -⟩⟩
  exact hn (((hu x.1).resolve_left he.1).symm.trans ((hu x'.1).resolve_left he'.1))

/-- **III and II(c) are disjoint**: one element is not two. -/
theorem not_isSetIII_and_isSetIIc : ¬ (IsSetIII C g ∧ IsSetIIc C g) := by
  rintro ⟨⟨_, u, _, _, -, -, -, -, -, hu⟩, ⟨_, x, _, x', _, _, -, -, he, -, hn, he', -⟩⟩
  exact hn (((hu x.1).resolve_left he.1).symm.trans ((hu x'.1).resolve_left he'.1))

/-- **III and I(b) are disjoint**: one element is not two. -/
theorem not_isSetIII_and_isSetIb : ¬ (IsSetIII C g ∧ IsSetIb C g) := by
  rintro ⟨⟨_, u, _, _, -, -, -, -, -, hu⟩, ⟨_, x, _, x', _, _, -, -, he, -, hn, he', -⟩⟩
  exact hn (((hu x.1).resolve_left he.1).symm.trans ((hu x'.1).resolve_left he'.1))

/-- **III and the insertions are disjoint**: the insertions have no closed loop and no photon
counterterm. -/
theorem not_isSetIII_and_isDressedLineInsertion :
    ¬ (IsSetIII C g ∧ IsDressedLineInsertion C g) := fun h => h.1.not_openLineOnly h.2.1

/-! ### Finite search -/

theorem isSetIII_iff : IsSetIII C g ↔ OneStep C g 1 := by
  simp only [IsSetIII, OneStep, step_iff]
  constructor
  · rintro ⟨s, x, y, t, hs, hx, he, hy, ht, hv⟩
    exact ⟨s, hs, x, hx, y, t, he, hy, ht, hv⟩
  · rintro ⟨s, hs, x, hx, y, t, he, hy, ht, hv⟩
    exact ⟨s, x, y, t, hs, hx, he, hy, ht, hv⟩

instance : Decidable (IsSetIII C g) := decidable_of_iff _ isSetIII_iff.symm

/-- The label of the row is III exactly if the graph has this shape. -/
def LabelledThree {N : ℕ} (E : Entry N) : Prop := IsSetIII E.row.rep E.row.grad ↔ E.job = .III

instance {N : ℕ} (E : Entry N) : Decidable (LabelledThree E) := by
  unfold LabelledThree; infer_instance

end QED.FourLoop

end
