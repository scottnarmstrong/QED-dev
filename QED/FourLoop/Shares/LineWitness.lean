/-
Released under Apache 2.0. Ported from the marked-line files of SetTwo by port.py.
-/
module

public import QED.FourLoop.SetTwo.MarkedAmplitude

/-!
# Finite witnesses for the self-energy graphs with marked photon lines
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.FourLoop.Shares.Line
open QED.ChainPilot
open QED.ChainPilot.Marked hiding Data Valid balance Conserved
  matrix offset Invertible
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 0 κ}
variable {H : Host}


/-- The photon ports of a line without probe. -/
abbrev Dock (H : Host) := Fin H.b ⊕ (i : Fin H.r) × (H.A i).Photon

def live : Dock H → Port H
  | .inl j => .inl (some j)
  | .inr x => .inr x

/-- Finite witness for a self-energy contraction. The value of `a` at the absent probe is
not used. -/
structure Data (C : Contraction 1 0 κ) (H : Host) where
  v : Site H → Wick.FermionVertex κ
  z : Blank H → Fin N
  a : Port H → Wick.PhotonSlot κ
  e : ELine H → FermionLine C
  g : PLine H → PhotonLine C
  rev : PLine H → Bool
  labels : Fin H.l → ELine H

def Data.chord (X : Data C H) (i : Fin H.l) : Line C := .inl (X.e (X.labels i))
def Data.side (X : Data C H) (i : Fin H.r) (j : (H.A i).Photon) := X.a (.inr ⟨i,j⟩)

structure Valid (X : Data C H) (gr : Graded.Grading κ) : Prop where
  vertices : Function.Bijective (Sum.elim (fun i => (X.v i).1) X.z)
  fermions : Function.Bijective X.v
  silent : ∀ i, H.rule i ≠ .gauge none ∧ H.rule i ≠ .current none
  slots : Function.Bijective (X.a ∘ live)
  electrons : Function.Bijective X.e
  photons : Function.Bijective X.g
  basic : ∀ i, OpenRule (H:=H) (X.v (.inl i)) (X.a ∘ Sum.inl) (H.rule i)
  level0 : ∀ i, on gr (X.v i).1 = 0
  legs : ∀ i j, Match (X.v (.inr ⟨i,j⟩)) (X.side i) ((H.A i).rule j)
  kind : ∀ i, κ (X.z i) = .photonCt
  grade : ∀ i, on gr (X.z i) = (H.A i.1).grade
  ct : ∀ i j, (X.a (pick i j)).1 = X.z i ∧ (X.a (pick i j)).2.val = j.val
  fromPort : ∀ j, (X.g j).1 = X.a (src j (X.rev j))
  toPort : ∀ j, (X.g j).head = X.a (dst j (X.rev j))
  heads : ∀ j, (X.e j).1 = X.v (head j)
  tails : ∀ j, (X.e j).tail = X.v (tail j)
  output : C.1.1 (.inl 0) = .inr (X.v (.inl (Fin.last _)))
  input : C.1.1 (.inr (X.v (.inl 0))) = .inl 0
  internal : ∀ j, C.1.1 (.inr (X.v (head j))) = .inr (X.v (tail j))
  cycle : ∀ f : Line C, IsChord f ↔ ∃ i, f = X.chord i
  ordered : ∀ i j, (X.chord i).label < (X.chord j).label ↔ i < j
  sign : fermionSign C = ∏ i, (-1:ℤˣ)^(H.A i).n
  split : Function.Bijective (branches H)
  count : H.l = H.s + ∑ i, (H.A i).d

variable {X : Data C H} {gr : Graded.Grading κ}

namespace Valid
variable (h : Valid X gr)
include h
noncomputable def sites : Site H ≃ Wick.FermionVertex κ := Equiv.ofBijective _ h.fermions
noncomputable def ports : Dock H ≃ Wick.PhotonSlot κ := Equiv.ofBijective _ h.slots
noncomputable def lines : ELine H ≃ FermionLine C := Equiv.ofBijective _ h.electrons
noncomputable def photonsEquiv : PLine H ≃ PhotonLine C := Equiv.ofBijective _ h.photons

theorem pre_v (s : Site H) : h.sites.symm (X.v s) = s := h.sites.symm_apply_apply s
theorem pre_a (s : Dock H) : h.ports.symm (X.a (live s)) = s := h.ports.symm_apply_apply s
theorem pre_e (s : ELine H) : h.lines.symm (X.e s) = s := h.lines.symm_apply_apply s
theorem pre_g (s : PLine H) : h.photonsEquiv.symm (X.g s) = s :=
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

theorem loops : loopCount C = H.l := by
  rw [TwoLoop.Enumeration.loopCount_eq_card]
  have he : Finset.univ.filter (fun f : Line C => IsChord f) =
      Finset.univ.image X.chord := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,h.cycle,Finset.mem_image]
    exact exists_congr fun _ => eq_comm
  rw [he,Finset.card_image_of_injective _ h.chord_inj,Finset.card_univ,Fintype.card_fin]

theorem chord_momentum (r : Fin (H.l) → OrderNine.Momentum) (i : Fin (H.l)) :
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


end QED.FourLoop.Shares.Line
end
