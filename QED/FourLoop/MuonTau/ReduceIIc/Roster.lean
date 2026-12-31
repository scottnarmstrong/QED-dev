module

public import QED.FourLoop.MuonTau.ReduceIIc.Selection
public import QED.FourLoop.SetTwo.MarkedAll

/-! The marked graph catalogue and its closed-cycle labels in an arbitrary flavour theory. -/

@[expose] public section

open QED.WickModel (Params Contraction IsOnePI fermionSign ClosedLoop)
open QED.Graded
open QED.OrderNine
open QED.OrderNine.Campaign
open QED.OrderNine.Campaign.Ledger (roster)
open QED.ChainPilot.Marked
open QED.ChainPilot.Mixed (Ends)
open Complex

namespace QED.FourLoop.MuonTau

/-- The shape II(c) has the same representatives and symmetry factors in any flavour theory. -/
theorem chainRows (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F) (p' p : Momentum) (t : Ends) :
    familyVertex P Φ D (fun C g => IsOnePI C ∧ IsSetIIc C g) 9 p' p t.2.2 t.1 t.2.1 =
      (1 / I) * ∑ N ∈ Finset.range 10,
        (((only roster .IIc).rows N).map fun E => (E.sign : ℂ) *
          contractionValue P Φ D E.row.rep E.row.grad (fun _ => p') (fun _ => p)
            (fun _ => p' - p) (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2)).sum := by
  classical
  have hs : familyVertex P Φ D (fun C g => IsOnePI C ∧ IsSetIIc C g) 9 p' p t.2.2 t.1 t.2.1 =
      familyVertex P Φ D (selects (only roster .IIc)) 9 p' p t.2.2 t.1 t.2.1 := by
    simp only [familyVertex, Matrix.of_apply, selectedPart]
    refine congrArg _ (Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
      Finset.sum_congr rfl fun g hg => ?_))
    refine Finset.sum_congr (Finset.filter_congr fun C _ => ?_) fun _ _ => rfl
    constructor
    · rintro ⟨hi, hc⟩
      exact row_of_lookup hi (by decide) ((lookup_eq_IIc_iff (Finset.mem_filter.mp hg).2 hi).mpr hc)
    · intro h
      have hi := (included _ h).1.1.1.1
      exact ⟨hi, (shape_of_selects h).2.1.mpr rfl⟩
  rw [hs, signed_vertex]
  simp only [Matrix.of_apply, repList, List.map_map, Function.comp_def, Entry.actual]

end QED.FourLoop.MuonTau

namespace QED.ChainPilot.Marked.Valid

open QED.PowerCounting (tag tag_around tag_open classify coloring Color color_sum)

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {g : Grading κ} (h : Valid X g)
include h

/-- The open spine is identified by its cycle tag; there is no closed flavour choice on it. -/
theorem tag_openSite (i : Fin (H.m + 1)) : tag C (.inr (X.v (.inl i))) = none := by
  induction i using Fin.induction with
  | zero =>
    have he := tag_around C (.inr (X.v (.inl 0)))
    rw [h.input, tag_open] at he
    exact he.symm
  | succ i ih =>
    have he := tag_around C (.inr (X.v (head (.inl i))))
    rw [h.internal] at he
    exact he.symm.trans ih

/-- Closed sites carry the native loop index of the marked polarization. -/
theorem tag_closedSite (P : Params) (i : Fin H.r) (j : Fin (H.A i).r) :
    tag C (.inr (X.v (.inr ⟨i,j⟩))) = some (h.orbit P ⟨i,(H.A i).cycle j⟩) := by
  have he := (H.A i).along (fun k => tag C (.inr (X.v (.inr ⟨i,k⟩))))
    (fun k => by
      have ht := tag_around C (.inr (X.v (head (.inr ⟨i,k⟩))))
      rw [h.internal] at ht
      exact ht) j
  rw [← he]
  exact dite_eq_left (h.orbit P ⟨i,(H.A i).cycle j⟩).2

/-- Arbitrary finite palettes can be used with the existing marked loop bijection. -/
noncomputable def paintFlavour {F : Type} (P : Params) (Φ : Lepton.Flavors F)
    (x : Loops H → F) : Flavoring F κ :=
  coloring Φ (x ∘ (Equiv.ofBijective _ (h.bijective P)).symm)

theorem paintFlavour_open {F : Type} (P : Params) (Φ : Lepton.Flavors F)
    (x : Loops H → F) (i : Fin (H.m + 1)) :
    h.paintFlavour P Φ x (X.v (.inl i)) = Φ.openLine := by
  simp [paintFlavour, coloring, h.tag_openSite]

theorem paintFlavour_closed {F : Type} (P : Params) (Φ : Lepton.Flavors F)
    (x : Loops H → F) (i : Fin H.r) (j : Fin (H.A i).r) :
    h.paintFlavour P Φ x (X.v (.inr ⟨i,j⟩)) = x ⟨i,(H.A i).cycle j⟩ := by
  simp [paintFlavour, coloring, h.tag_closedSite P, Function.comp_apply]

open scoped Classical in
/-- There is one independent full-theory flavour sum for each closed marked cycle. -/
theorem sum_paintFlavour {F : Type} [Fintype F] (P : Params) (Φ : Lepton.Flavors F)
    (A : Flavoring F κ → ℂ) :
    ∑ φ ∈ Finset.univ.filter (Preserves Φ C), (loopWeight Φ C φ : ℂ) * A φ =
      ∑ x : Loops H → F, (∏ j, (Φ.coeff (x j) : ℂ)) * A (h.paintFlavour P Φ x) := by
  classical
  rw [color_sum]
  let e : Loops H ≃ ClosedLoop C := Equiv.ofBijective _ (h.bijective P)
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl F)) _ _ fun u => ?_
  change (∏ j, (Φ.coeff (u j) : ℂ)) * A (coloring Φ u) =
    (∏ j, (Φ.coeff (u (e j)) : ℂ)) * A (h.paintFlavour P Φ (u ∘ e))
  have he : h.paintFlavour P Φ (u ∘ e) = coloring Φ u := by
    unfold paintFlavour
    congr 1
    funext j
    change u (e (e.symm j)) = u j
    rw [e.apply_symm_apply]
  rw [he, ← e.prod_comp (fun j => (Φ.coeff (u j) : ℂ))]

end QED.ChainPilot.Marked.Valid

end
