/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.DecideC
public import QED.FourLoop.Groups.ShapesD

/-!
# The shape of group I(d): renumbering, parity, disjointness, and the finite search

As `Groups/DecideC.lean` for I(c). `LabelledD` is the property that is checked for each row of the
table `Ledger.roster` of the graphs of order nine.
-/

@[expose] public section

open QED.WickModel QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainPilot
open QED.OrderNine.Campaign
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}

theorem isSetId_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction 1 1 κ) (g : Graded.Grading κ) :
    IsSetId (relabelK π hκ C) (gradMap π hκ g) ↔ IsSetId C g := by
  unfold IsSetId
  iterate 4
    rw [← (psMap π hκ).exists_congr_right]
    refine exists_congr fun _ => ?_
  rw [← π.forall_congr_right]
  simp only [psMap_fst, onOpenLine_relabel, sameElement_relabel, photon_relabel,
    isVPElement_relabel]

theorem IsDressedLoopInsertion.isSetId (h : IsDressedLoopInsertion C g) : IsSetId C g := by
  obtain ⟨s, x, y, t, hs, hx, he, hy, ht, hw, -⟩ := h
  exact ⟨s, x, y, t, hs, hx, he, hy, ht, hw⟩

theorem IsSetId.not_odd (h : IsSetId C g) : ¬ CyclePilot.HasOddCycle C := by
  obtain ⟨s, x, y, t, hs, hx, he, hy, ht, hw⟩ := h
  refine OrderNine.Campaign.no_odd fun f hc => ?_
  exact even_of_ends he (photon_symm hx) (not_same_of_open he.1 hs) hy (not_same_of_open he.1 ht) f
    ((hw f.1).resolve_left fun h => onOpenLine_fermion h hc)

theorem IsSetId.not_openLineOnly (h : IsSetId C g) : ¬ ThreeLoop.IsOpenLineOnly C := by
  obtain ⟨s, x, y, t, -, -, he, -⟩ := h
  exact he.not_openLineOnly

/-- **I(c) and I(d) are disjoint**: I(c) has two elements off the open line, I(d) has one. -/
theorem not_isSetIc_and_isSetId : ¬ (IsSetIc C g ∧ IsSetId C g) := by
  rintro ⟨⟨_, x, _, _, _, u', _, _, -, -, ho, -, -, -, -, -, -, hn, he, -⟩,
    ⟨_, z, _, _, -, -, -, -, -, hz⟩⟩
  exact hn (((hz x.1).resolve_left ho).symm.trans ((hz u'.1).resolve_left he.1))

/-! ### Finite search -/

theorem isSetId_iff : IsSetId C g ↔
    ∃ s : Wick.PhotonSlot κ, OnOpenLine C s.1 ∧ ∃ x, C.1.2 (.inr s) = .inr x ∧
      Step C g 3 x fun t => OnOpenLine C t.1 ∧
        ∀ w : Fin N, OnOpenLine C w ∨ SameElement C x.1 w := by
  simp only [IsSetId, step_iff]
  constructor
  · rintro ⟨s, x, y, t, hs, hx, he, hy, ht, hw⟩
    exact ⟨s, hs, x, hx, y, t, he, hy, ht, hw⟩
  · rintro ⟨s, hs, x, hx, y, t, he, hy, ht, hw⟩
    exact ⟨s, x, y, t, hs, hx, he, hy, ht, hw⟩

instance : Decidable (IsSetId C g) := decidable_of_iff _ isSetId_iff.symm

/-- The label of the row is I(d) exactly if the graph has this shape. -/
def LabelledD {N : ℕ} (E : Entry N) : Prop := IsSetId E.row.rep E.row.grad ↔ E.job = .Id

instance {N : ℕ} (E : Entry N) : Decidable (LabelledD E) := by unfold LabelledD; infer_instance

end QED.FourLoop

end
