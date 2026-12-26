/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedRoute

/-!
# From the integer checks to conservation for arbitrary external momenta
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {gr : Graded.Grading κ}
open Mixed (Linear Col basis realize atV)
open QED.TwoLoop.Routing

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
    h.mom p' p ℓ (.inr (X.g j)) = if X.rev j then -realize p' p ℓ (pG j) else realize p' p ℓ (pG j) := by
  simp only [mom,h.pre_g]

theorem input_iff (t : Wick.FermionVertex κ) :
    C.1.1 (.inr t) = .inl 0 ↔ t = X.v (.inl 0) := by
  exact ⟨fun e => Sum.inr.inj (C.1.1.injective (e.trans h.input.symm)), fun e => e ▸ h.input⟩

theorem external (p' p : Momentum) (v : Fin N) :
    externalMomentum C (fun _ => p') (fun _ => p) (fun _ => p'-p) v =
      atV v (X.v (.inl 0)).1 p + atV v (X.v (.inl H.probe)).1 (p'-p) - atV v (X.v (.inl (Fin.last _))).1 p' := by
  have ex := h.probe_site
  rw [TwoLoop.Insertion.externalMomentum_one_one]
  simp only [h.input_iff,h.output,h.probe,Sum.inr.injEq,exists_eq_right,exists_eq_right',ex,atV]

theorem links (p' p : Momentum) (ℓ : Fin (H.l) → Momentum) (j : PLine H)
    (Y : Wick.PhotonSlot κ → Momentum → Momentum)
    (hn : ∀ a m, Y a (-m) = -Y a m) :
    Y (X.g j).head (h.mom p' p ℓ (.inr (X.g j))) - Y (X.g j).1 (h.mom p' p ℓ (.inr (X.g j))) =
    Y (X.a (stop j)) (realize p' p ℓ (pG j)) - Y (X.a (start j)) (realize p' p ℓ (pG j)) := by
  rw [h.fromPort,h.toPort,src,dst,h.mom_g]
  cases X.rev j <;> simp only [↓reduceIte,Bool.false_eq_true,hn]
  abel

theorem conserved (ha : Conserved X) (p' p : Momentum) (ℓ : Fin H.l → Momentum) :
    IsConserved C (fun _ => p') (fun _ => p) (fun _ => p'-p) (h.mom p' p ℓ) := by
  classical
  intro v
  rw [inflow,Fintype.sum_sum_type]
  simp only [Line.ends]
  change (∑ e : FermionLine C, (atV v e.1.1 (h.mom p' p ℓ (.inl e)) -
      atV v e.tail.1 (h.mom p' p ℓ (.inl e)))) +
    (∑ g : PhotonLine C, (atV v g.head.1 (h.mom p' p ℓ (.inr g)) -
      atV v g.1.1 (h.mom p' p ℓ (.inr g)))) + _ = _
  rw [h.sum_e,h.sum_g,h.external]
  have link (j : PLine H) := h.links p' p ℓ j (fun a => atV v a.1) (fun _ => Mixed.atV_neg v _)
  have hu : realize p' p ℓ (balance X v) = 0 :=
    (congrArg (realize p' p ℓ) (show balance X v = 0 from funext (ha v))).trans (map_zero _)
  have h₁ : realize p' p ℓ (basis (.inr false)) = p := by simp [realize,basis]
  have h₂ : realize p' p ℓ (basis (.inr true)) = p' := by simp [realize,basis]
  simp only [balance,map_add,map_sub,map_sum,realize_atSite,h₁,h₂] at hu
  simp only [h.heads,h.tails,h.mom_e,link]
  exact hu

theorem map (p' p : Momentum) (ℓ : Fin H.l → Momentum) (f : Line C) (hf : IsChord f) :
    h.mom p' p ℓ f = chordMomentum ((fun i => ∑ j, matrix X i j • ℓ j) + offset X p' p) f := by
  obtain ⟨i,rfl⟩ := (h.cycle f).mp hf
  rw [h.chord_momentum,Data.chord,h.mom_e]
  rfl

end Valid

end QED.ChainPilot.Marked
end
