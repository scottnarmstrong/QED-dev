/-
Released under Apache 2.0. Ported from the marked-line files of SetTwo by port.py.
-/
module

public import QED.FourLoop.Shares.LineWitness

/-!
# Momentum conservation and the routing of a self-energy witness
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
variable {X : Data C H} {gr : Graded.Grading κ}
open Mixed (Linear Col basis realize atV)
open QED.TwoLoop.Routing

theorem atV_zero {N : ℕ} (v u : Fin N) : atV v u (0 : Momentum) = 0 := by
  unfold atV; split <;> rfl

def balance (X : Data C H) (v : Fin N) : Linear H.l :=
  (∑ j : ELine H, (atSite (H:=H) v (X.v (head j)).1 (pF j) -
    atSite (H:=H) v (X.v (tail j)).1 (pF j))) +
  (∑ j : PLine H, (atSite (H:=H) v (X.a (stop j)).1 (pG j) -
    atSite (H:=H) v (X.a (start j)).1 (pG j))) +
  (atSite (H:=H) v (X.v (.inl 0)).1 (basis (.inr false)) +
    atSite (H:=H) v (X.v (.inl H.probe)).1 (basis (.inr true)-basis (.inr false)) -
    atSite (H:=H) v (X.v (.inl (Fin.last _))).1 (basis (.inr true)))

def Conserved (X : Data C H) := ∀ v j, balance X v j = 0

def matrix (X : Data C H) : Matrix (Fin H.l) (Fin H.l) ℤ :=
  Matrix.of fun i j => pF (X.labels i) (.inl j)

noncomputable def offset (X : Data C H) (p' p : Momentum) (i : Fin H.l) :=
  pF (X.labels i) (.inr false) • p + pF (X.labels i) (.inr true) • p'

def Invertible (X : Data C H) :=
  ∃ M : Matrix (Fin H.l) (Fin H.l) ℤ, ∀ i j, (matrix X * M) i j = (1 : Matrix _ _ ℤ) i j

theorem Invertible.unit (hi : Invertible X) : IsUnit (matrix X).det := by
  obtain ⟨M,hM⟩ := hi
  have h : (matrix X).det * M.det = 1 := by
    rw [← Matrix.det_mul,Matrix.ext hM,Matrix.det_one]
  exact ⟨⟨_,M.det,h,(mul_comm ..).trans h⟩,rfl⟩

variable (p' p : Momentum) (ℓ : Fin H.l → Momentum)

namespace Valid
variable (h : Valid X gr)
include h

noncomputable def mom (p' p : Momentum) (ℓ : Fin (H.l) → Momentum) : Line C → Momentum
  | .inl e => realize p' p ℓ (pF (h.lines.symm e))
  | .inr g =>
    let i := h.photonsEquiv.symm g
    if X.rev i then -realize p' p ℓ (pG i) else realize p' p ℓ (pG i)

theorem mom_e (p' p : Momentum) (ℓ : Fin (H.l) → Momentum) (j : ELine H) :
    h.mom p' p ℓ (.inl (X.e j)) = realize p' p ℓ (pF j) := by rw [mom,h.pre_e]

theorem mom_g (p' p : Momentum) (ℓ : Fin (H.l) → Momentum) (j : PLine H) :
    h.mom p' p ℓ (.inr (X.g j)) =
      if X.rev j then -realize p' p ℓ (pG j) else realize p' p ℓ (pG j) := by
  simp only [mom,h.pre_g]

theorem input_iff (t : Wick.FermionVertex κ) :
    C.1.1 (.inr t) = .inl 0 ↔ t = X.v (.inl 0) := by
  exact ⟨fun e => Sum.inr.inj (C.1.1.injective (e.trans h.input.symm)), fun e => e ▸ h.input⟩

theorem external (p : Momentum) (v : Fin N) :
    externalMomentum C ![p] ![p] ![] v =
      atV v (X.v (.inl 0)).1 p - atV v (X.v (.inl (Fin.last _))).1 p := by
  unfold externalMomentum
  simp only [Fin.sum_univ_one,Finset.univ_eq_empty,Finset.sum_empty,h.input_iff,h.output,
    Sum.inr.injEq,exists_eq_right,exists_eq_right',atV,Matrix.cons_val_zero,add_zero]

theorem links (p' p : Momentum) (ℓ : Fin (H.l) → Momentum) (j : PLine H)
    (Y : Wick.PhotonSlot κ → Momentum → Momentum)
    (hn : ∀ a m, Y a (-m) = -Y a m) :
    Y (X.g j).head (h.mom p' p ℓ (.inr (X.g j))) - Y (X.g j).1 (h.mom p' p ℓ (.inr (X.g j))) =
    Y (X.a (stop j)) (realize p' p ℓ (pG j)) - Y (X.a (start j)) (realize p' p ℓ (pG j)) := by
  rw [h.fromPort,h.toPort,src,dst,h.mom_g]
  cases X.rev j <;> simp only [↓reduceIte,Bool.false_eq_true,hn]
  abel

theorem conserved (ha : Conserved X) (p : Momentum) (ℓ : Fin H.l → Momentum) :
    IsConserved C ![p] ![p] ![] (h.mom p p ℓ) := by
  classical
  intro v
  rw [inflow,Fintype.sum_sum_type]
  simp only [Line.ends]
  change (∑ e : FermionLine C, (atV v e.1.1 (h.mom p p ℓ (.inl e)) -
      atV v e.tail.1 (h.mom p p ℓ (.inl e)))) +
    (∑ g : PhotonLine C, (atV v g.head.1 (h.mom p p ℓ (.inr g)) -
      atV v g.1.1 (h.mom p p ℓ (.inr g)))) + _ = _
  rw [h.sum_e,h.sum_g,h.external]
  have link (j : PLine H) := h.links p p ℓ j (fun a => atV v a.1) (fun _ => Mixed.atV_neg v _)
  have hu : realize p p ℓ (balance X v) = 0 :=
    (congrArg (realize p p ℓ) (show balance X v = 0 from funext (ha v))).trans (map_zero _)
  have h₁ : realize p p ℓ (basis (.inr false)) = p := by simp [realize,basis]
  have h₂ : realize p p ℓ (basis (.inr true)) = p := by simp [realize,basis]
  simp only [balance,map_add,map_sub,map_sum,realize_atSite,h₁,h₂,sub_self,atV_zero,add_zero] at hu
  simp only [h.heads,h.tails,h.mom_e,link]
  exact hu

theorem map (p' p : Momentum) (ℓ : Fin H.l → Momentum) (f : Line C) (hf : IsChord f) :
    h.mom p' p ℓ f = chordMomentum ((fun i => ∑ j, matrix X i j • ℓ j) + offset X p' p) f := by
  obtain ⟨i,rfl⟩ := (h.cycle f).mp hf
  rw [h.chord_momentum,Data.chord,h.mom_e]
  rfl

end Valid


end QED.FourLoop.Shares.Line
end
