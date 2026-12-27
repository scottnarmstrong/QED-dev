/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Shapes
public import QED.FourLoop.Groups.DecideB
public import QED.FourLoop.Groups.ShapesC

/-!
# The shapes of group I(c): renumbering, parity, disjointness, and the finite search

As `Groups/Relabel.lean` and `Groups/Decide.lean` for the other shapes. `LabelledC` is the property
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

theorem isSetIc_relabel (C : Contraction 1 1 κ) (g : Graded.Grading κ) :
    IsSetIc (relabelK π hκ C) (gradMap π hκ g) ↔ IsSetIc C g := by
  unfold IsSetIc
  iterate 8
    rw [← (psMap π hκ).exists_congr_right]
    refine exists_congr fun _ => ?_
  rw [← π.forall_congr_right, ← (psMap π hκ).forall_congr_right]
  simp only [psMap_fst, onOpenLine_relabel, sameElement_relabel, photon_relabel,
    isVPElement_relabel, ne_eq, (psMap π hκ).injective.eq_iff]

theorem isDressedLoopInsertion_relabel (C : Contraction 1 1 κ) (g : Graded.Grading κ) :
    IsDressedLoopInsertion (relabelK π hκ C) (gradMap π hκ g) ↔ IsDressedLoopInsertion C g := by
  have hct (x : Wick.PhotonSlot κ) : (∃ t₀ : Graded.CtVertex κ',
      SameElement (relabelK π hκ C) (psMap π hκ x).1 t₀.1 ∧ 1 ≤ gradMap π hκ g t₀) ↔
      ∃ t₀ : Graded.CtVertex κ, SameElement C x.1 t₀.1 ∧ 1 ≤ g t₀ := by
    rw [← (ctMap π hκ).exists_congr_right]
    refine exists_congr fun t₀ => and_congr ?_ ?_
    · rw [psMap_fst]
      exact sameElement_relabel π hκ C x.1 t₀.1
    · rw [gradMap, Equiv.symm_apply_apply]
  unfold IsDressedLoopInsertion
  iterate 4
    rw [← (psMap π hκ).exists_congr_right]
    refine exists_congr fun _ => ?_
  rw [← π.forall_congr_right, hct]
  simp only [psMap_fst, onOpenLine_relabel, sameElement_relabel, photon_relabel,
    isVPElement_relabel]

end Relabel

/-! ### Parity -/

/-- The number of photon fields on a closed loop, counted over the element of the vertex of `x`. -/
theorem count_element {x : Wick.PhotonSlot κ} (f : Wick.FermionVertex κ)
    (hf : SameElement C x.1 f.1) [DecidablePred fun z : Wick.PhotonSlot κ =>
      SameElement C x.1 z.1] :
    Mixed.count C f =
      (Finset.univ.filter fun z : Wick.PhotonSlot κ => SameElement C x.1 z.1).card := by
  classical
  have hs : (Finset.univ.filter fun z : Wick.PhotonSlot κ => SameElement C x.1 z.1) =
      (Finset.univ.filter fun t : Fin N => SameElement C x.1 t).sigma fun _ => Finset.univ := by
    ext z
    simp
  rw [hs, Finset.card_sigma]
  simp only [Finset.card_univ, Fintype.card_fin]
  unfold Mixed.count
  refine Finset.sum_bij (fun t _ => t.1) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact hf.trans (sameElement_fermion.mpr ht)
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    have hvt := hf.symm.trans ht
    have hn : κ t ≠ .photonCt := by
      rcases hvt with e | ⟨_, w, _, e, _⟩
      · exact e ▸ f.2
      · exact e ▸ w.2
    exact ⟨⟨t, hn⟩, sameElement_fermion.mp hvt, rfl⟩
  · exact fun _ _ => rfl

/-- The outer loop of I(c) has the four photon fields `x, y, u, v`, and the inner element an even
number of them. -/
theorem IsSetIc.not_odd (h : IsSetIc C g) : ¬ CyclePilot.HasOddCycle C := by
  classical
  obtain ⟨s, x, y, t, u, u', v', v, hs, hx, -, hxy, hy, hyt, ht, hu, hu', hn, he, hv', hv, hz,
    hw⟩ := h
  refine OrderNine.Campaign.no_odd fun f hc => ?_
  have hvo : ¬ OnOpenLine C v'.1 := fun h => he.1 (h.same he.2.2.1.symm)
  rcases (hw f.1).resolve_left fun h => onOpenLine_fermion h hc with h | h
  · have hxu : x ≠ u := by
      rintro rfl
      exact he.1 (Sum.inr_injective ((photon_symm hx).symm.trans hu') ▸ hs)
    have hxv : x ≠ v := by
      rintro rfl
      exact hvo (Sum.inr_injective ((photon_symm hx).symm.trans (photon_symm hv')) ▸ hs)
    have hyu : y ≠ u := by
      rintro rfl
      exact he.1 (Sum.inr_injective (hyt.symm.trans hu') ▸ ht)
    have hyv : y ≠ v := by
      rintro rfl
      exact hvo (Sum.inr_injective (hyt.symm.trans (photon_symm hv')) ▸ ht)
    have huv : u ≠ v := by
      rintro rfl
      exact he.2.1 (Sum.inr_injective (hu'.symm.trans (photon_symm hv')))
    have e : (Finset.univ.filter fun z : Wick.PhotonSlot κ => SameElement C x.1 z.1) =
        {x, y, u, v} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨hz z, ?_⟩
      rintro (rfl | rfl | rfl | rfl)
      exacts [.refl _, hy, hu, hv]
    rw [count_element f h, e, Finset.card_insert_of_notMem (by simp [hxy, hxu, hxv]),
      Finset.card_insert_of_notMem (by simp [hyu, hyv]), Finset.card_pair huv]
  · exact even_of_ends he (photon_symm hu') (fun h => hn (hu.trans h.symm)) hv'
      (fun h => hn (hv.trans h.symm)) f h

theorem IsDressedLoopInsertion.not_odd (h : IsDressedLoopInsertion C g) :
    ¬ CyclePilot.HasOddCycle C := by
  obtain ⟨s, x, y, t, hs, hx, he, hy, ht, hw, -⟩ := h
  refine OrderNine.Campaign.no_odd fun f hc => ?_
  exact even_of_ends he (photon_symm hx) (not_same_of_open he.1 hs) hy (not_same_of_open he.1 ht) f
    ((hw f.1).resolve_left fun h => onOpenLine_fermion h hc)

theorem IsSetIc.not_openLineOnly (h : IsSetIc C g) : ¬ ThreeLoop.IsOpenLineOnly C := by
  obtain ⟨s, x, y, t, u, u', v', v, -, -, ho, -⟩ := h
  exact fun h => ho (h x.1)

theorem IsDressedLoopInsertion.not_openLineOnly (h : IsDressedLoopInsertion C g) :
    ¬ ThreeLoop.IsOpenLineOnly C := by
  obtain ⟨s, x, y, t, -, -, he, -⟩ := h
  exact he.not_openLineOnly

/-- **I(c) and the insertions are disjoint**: the inner element of I(c) is not the one element of an
insertion. -/
theorem not_isSetIc_and_isDressedLoopInsertion :
    ¬ (IsSetIc C g ∧ IsDressedLoopInsertion C g) := by
  rintro ⟨⟨_, x, _, _, _, u', _, _, -, -, ho, -, -, -, -, -, -, hn, he, -⟩,
    ⟨_, z, _, _, -, -, -, -, -, hz, -⟩⟩
  exact hn (((hz x.1).resolve_left ho).symm.trans ((hz u'.1).resolve_left he.1))

/-! ### Finite search -/

/-- The fields `x, y, u, v` are all photon fields of the element of `x`, and this element, the one
of `u'` and the open line are the whole graph. -/
def Closes (C : Contraction 1 1 κ) (x y u u' v : Wick.PhotonSlot κ) : Prop :=
  SameElement C x.1 v.1 ∧
    (∀ z : Wick.PhotonSlot κ, SameElement C x.1 z.1 → z = x ∨ z = y ∨ z = u ∨ z = v) ∧
      ∀ w : Fin N, OnOpenLine C w ∨ SameElement C x.1 w ∨ SameElement C u'.1 w

instance (x y u u' v : Wick.PhotonSlot κ) : Decidable (Closes C x y u u' v) := by
  unfold Closes; infer_instance

/-- A photon line inside the element of `x` that leaves it, goes through a second-order element, and
comes back, so that `x, y` and its two ends are all photon fields of the element of `x`. -/
def InnerLine (C : Contraction 1 1 κ) (g : Graded.Grading κ) (x y : Wick.PhotonSlot κ) : Prop :=
  ∃ u : Wick.PhotonSlot κ, SameElement C x.1 u.1 ∧ ∃ u', C.1.2 (.inr u) = .inr u' ∧
    ¬ SameElement C x.1 u'.1 ∧ Step C g 1 u' (Closes C x y u u')

instance (x y : Wick.PhotonSlot κ) : Decidable (InnerLine C g x y) := by
  unfold InnerLine; infer_instance

/-- A photon line from the open line to an element with an inner line, and back. -/
def OuterLine (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop :=
  ∃ s : Wick.PhotonSlot κ, OnOpenLine C s.1 ∧ ∃ x, C.1.2 (.inr s) = .inr x ∧
    ¬ OnOpenLine C x.1 ∧ ∃ y : Wick.PhotonSlot κ, x ≠ y ∧ SameElement C x.1 y.1 ∧
      (∃ t, C.1.2 (.inr y) = .inr t ∧ OnOpenLine C t.1) ∧ InnerLine C g x y

instance : Decidable (OuterLine C g) := by unfold OuterLine; infer_instance

theorem isSetIc_iff : IsSetIc C g ↔ OuterLine C g := by
  simp only [IsSetIc, OuterLine, InnerLine, Closes, step_iff]
  constructor
  · rintro ⟨s, x, y, t, u, u', v', v, hs, hx, ho, hxy, hy, hyt, ht, hu, hu', hn, he, hv', hv, hz,
      hw⟩
    exact ⟨s, hs, x, hx, ho, y, hxy, hy, ⟨t, hyt, ht⟩, u, hu, u', hu', hn, v', v, he, hv', hv, hz,
      hw⟩
  · rintro ⟨s, hs, x, hx, ho, y, hxy, hy, ⟨t, hyt, ht⟩, u, hu, u', hu', hn, v', v, he, hv', hv, hz,
      hw⟩
    exact ⟨s, x, y, t, u, u', v', v, hs, hx, ho, hxy, hy, hyt, ht, hu, hu', hn, he, hv', hv, hz,
      hw⟩

theorem isDressedLoopInsertion_iff : IsDressedLoopInsertion C g ↔
    ∃ s : Wick.PhotonSlot κ, OnOpenLine C s.1 ∧ ∃ x, C.1.2 (.inr s) = .inr x ∧
      (∃ t₀ : Graded.CtVertex κ, 1 ≤ g t₀ ∧ SameElement C x.1 t₀.1) ∧
      Step C g 3 x fun t => OnOpenLine C t.1 ∧
        ∀ w : Fin N, OnOpenLine C w ∨ SameElement C x.1 w := by
  simp only [IsDressedLoopInsertion, step_iff]
  constructor
  · rintro ⟨s, x, y, t, hs, hx, he, hy, ht, hw, t₀, h₀, h₁⟩
    exact ⟨s, hs, x, hx, ⟨t₀, h₁, h₀⟩, y, t, he, hy, ht, hw⟩
  · rintro ⟨s, hs, x, hx, ⟨t₀, h₁, h₀⟩, y, t, he, hy, ht, hw⟩
    exact ⟨s, x, y, t, hs, hx, he, hy, ht, hw, t₀, h₀, h₁⟩

instance : Decidable (IsSetIc C g) := decidable_of_iff _ isSetIc_iff.symm
instance : Decidable (IsDressedLoopInsertion C g) :=
  decidable_of_iff _ isDressedLoopInsertion_iff.symm

/-- Some counterterm vertex has level at least `1`. -/
def Raised (g : Graded.Grading κ) : Prop := ∃ t : Graded.CtVertex κ, 1 ≤ g t

instance : Decidable (Raised g) := by unfold Raised; infer_instance

/-- The label of the row is I(c) exactly if the graph has this shape, and the graph is an insertion
exactly if the label is I(d) and some counterterm vertex has level at least `1`. -/
def LabelledC {N : ℕ} (E : Entry N) : Prop :=
  (IsSetIc E.row.rep E.row.grad ↔ E.job = .Ic) ∧
    (IsDressedLoopInsertion E.row.rep E.row.grad ↔ E.job = .Id ∧ Raised E.row.grad)

instance {N : ℕ} (E : Entry N) : Decidable (LabelledC E) := by unfold LabelledC; infer_instance

end QED.FourLoop

end
