/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixLayout

/-!
# Site and field bijections, and the ordered chord assignment
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

namespace Valid
variable (h : Valid X gr)
include h
noncomputable def sites : Site A B ≃ Wick.FermionVertex κ := Equiv.ofBijective _ h.fermions
noncomputable def ports : Port A B ≃ Wick.PhotonSlot κ := Equiv.ofBijective _ h.slots
noncomputable def lines : ELine A B ≃ FermionLine C := Equiv.ofBijective _ h.electrons
noncomputable def photonsEquiv : PLine A B ≃ PhotonLine C := Equiv.ofBijective _ h.photons

theorem pre_v (s : Site A B) : h.sites.symm (X.v s) = s := h.sites.symm_apply_apply s
theorem pre_a (s : Port A B) : h.ports.symm (X.a s) = s := h.ports.symm_apply_apply s
theorem pre_e (s : ELine A B) : h.lines.symm (X.e s) = s := h.lines.symm_apply_apply s
theorem pre_g (s : PLine A B) : h.photonsEquiv.symm (X.g s) = s :=
  h.photonsEquiv.symm_apply_apply s

theorem splits {M : Type} [CommMonoid M] (F : Fin N → M) :
    (∏ v, F v) = (∏ s, F (X.v s).1) * ∏ i, F (X.z i) := by
  rw [← (Equiv.ofBijective _ h.vertices).prod_comp F,Fintype.prod_sum_type]
  rfl

theorem sum_e {M : Type} [AddCommMonoid M] [Fintype (FermionLine C)] (F : FermionLine C → M) :
    (∑ e, F e) = ∑ i, F (X.e i) := (h.lines.sum_comp F).symm

theorem sum_g {M : Type} [AddCommMonoid M] [Fintype (PhotonLine C)] (F : PhotonLine C → M) :
    (∑ g, F g) = ∑ i, F (X.g i) := (h.photonsEquiv.sum_comp F).symm

theorem prod_e {M : Type} [CommMonoid M] [Fintype (FermionLine C)] (F : FermionLine C → M) :
    (∏ e, F e) = ∏ i, F (X.e i) := (h.lines.prod_comp F).symm

theorem prod_g {M : Type} [CommMonoid M] [Fintype (PhotonLine C)] (F : PhotonLine C → M) :
    (∏ g, F g) = ∏ i, F (X.g i) := (h.photonsEquiv.prod_comp F).symm


theorem chord_inj : Function.Injective X.chord := by
  have hh : StrictMono (fun j => (X.chord j).label) := fun a b hlt =>
    (h.ordered a b).mpr hlt
  exact fun _ _ e => hh.injective (congrArg Line.label e)

theorem loops : loopCount C = L A B := by
  rw [TwoLoop.Enumeration.loopCount_eq_card]
  have he : Finset.univ.filter (fun f : Line C => IsChord f) =
      Finset.univ.image X.chord := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,h.cycle,Finset.mem_image]
    exact exists_congr fun _ => eq_comm
  rw [he,Finset.card_image_of_injective _ h.chord_inj,Finset.card_univ,Fintype.card_fin]

theorem chord_momentum (r : Fin (L A B) → OrderNine.Momentum) (i : Fin (L A B)) :
    chordMomentum r (X.chord i) = r i := by
  classical
  have inj := h.chord_inj
  have hf : (Finset.univ.filter fun g : Line C =>
      IsChord g ∧ g.label < (X.chord i).label) = (Finset.Iio i).image X.chord := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,h.cycle,Finset.mem_image,Finset.mem_Iio]
    constructor
    · rintro ⟨⟨j,rfl⟩,hlt⟩
      exact ⟨j,(h.ordered _ _).mp hlt,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,rfl⟩,(h.ordered _ _).mpr hj⟩
  have hc := congrArg Finset.card hf
  rw [Finset.card_image_of_injective _ inj,Fin.card_Iio] at hc
  unfold chordMomentum
  split_ifs with hh
  · congr 1
    exact Fin.ext (by convert hc)
  · exact absurd (by convert i.isLt using 2; convert hc) hh
end Valid

end QED.ChainPilot.Mixed
end
