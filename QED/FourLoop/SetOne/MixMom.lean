/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixBalance

/-!
# Momenta and line orientations in the nested routing
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open OrderNine QED.TwoLoop.Routing

def qa {d e : ℕ} {M : Type} (r : Fin ((d+e)+1) → M) (i : Fin d) := r (i.castAdd e).succ
def qb {d e : ℕ} {M : Type} (r : Fin ((d+e)+1) → M) (i : Fin e) := r (i.natAdd d).succ

def pF {M : Type} [AddCommGroup M] (p' p : M) (ℓ : Fin (L A B) → M) : ELine A B → M
  | .inl i => (if i = 0 then p else p') + ℓ 0
  | .inr (.inl i) => A.electron (ℓ 0) (qa ℓ) i
  | .inr (.inr i) => B.electron (ℓ 0) (qb ℓ) i

def pG {M : Type} [AddCommGroup M] (ℓ : Fin (L A B) → M) : PLine A B → M
  | .inl _ => -(ℓ 0)
  | .inr (.inl i) => A.photon (ℓ 0) (qa ℓ) i
  | .inr (.inr i) => B.photon (ℓ 0) (qb ℓ) i

namespace Valid
variable (h : Valid X gr)
include h

noncomputable def mom (p' p : Momentum) (ℓ : Fin (L A B) → Momentum) : Line C → Momentum
  | .inl e => pF p' p ℓ (h.lines.symm e)
  | .inr g =>
    let i := h.photonsEquiv.symm g
    if X.rev i then -pG ℓ i else pG ℓ i

theorem mom_e (p' p : Momentum) (ℓ : Fin (L A B) → Momentum) (j : ELine A B) :
    h.mom p' p ℓ (.inl (X.e j)) = pF p' p ℓ j := by rw [mom,h.pre_e]

theorem mom_g (p' p : Momentum) (ℓ : Fin (L A B) → Momentum) (j : PLine A B) :
    h.mom p' p ℓ (.inr (X.g j)) = if X.rev j then -pG ℓ j else pG ℓ j := by
  simp only [mom,h.pre_g]

theorem input_iff (t : Wick.FermionVertex κ) :
    C.1.1 (.inr t) = .inl 0 ↔ t = X.v (.inl 0) := by
  exact ⟨fun e => Sum.inr.inj (C.1.1.injective (e.trans h.input.symm)), fun e => e ▸ h.input⟩

theorem external (p' p : Momentum) (v : Fin N) :
    externalMomentum C (fun _ => p') (fun _ => p) (fun _ => p'-p) v =
      atV v (X.v (.inl 0)).1 p + atV v (X.v (.inl 1)).1 (p'-p) - atV v (X.v (.inl 2)).1 p' := by
  have ex := (h.basic 1).2
  rw [TwoLoop.Insertion.externalMomentum_one_one]
  simp only [h.input_iff,h.output,h.probe,Sum.inr.injEq,exists_eq_right,exists_eq_right',ex,atV]

theorem links (p' p : Momentum) (ℓ : Fin (L A B) → Momentum) (j : PLine A B)
    (Y : Wick.PhotonSlot κ → Momentum → Momentum)
    (hn : ∀ a m, Y a (-m) = -Y a m) :
    Y (X.g j).head (h.mom p' p ℓ (.inr (X.g j))) - Y (X.g j).1 (h.mom p' p ℓ (.inr (X.g j))) =
    Y (X.a (stop j)) (pG ℓ j) - Y (X.a (start j)) (pG ℓ j) := by
  rw [h.src,h.dst,h.mom_g]
  cases X.rev j <;> simp only [↓reduceIte,Bool.false_eq_true,hn]
  abel

end Valid

end QED.ChainPilot.Mixed
end
