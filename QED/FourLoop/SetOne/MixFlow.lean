/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixMom

/-!
# Conservation with arbitrary internal photon orientations
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open OrderNine QED.TwoLoop.Routing

namespace Valid
variable (h : Valid X gr)
include h

theorem conserved (ha : Aligned X) (p' p : Momentum) (ℓ : Fin (L A B) → Momentum) :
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
  have link (j : PLine A B) := h.links p' p ℓ j (fun a => atV v a.1) (fun _ => atV_neg v _)
  have e (i) := (h.basic i).2
  have h₁ := A.balance (ℓ 0) (qa ℓ) v (fun i => (X.v (.inr (.inl i))).1)
    (fun i => X.z (.inl i)) (fun w => (X.a (pA w)).1) ha.a
  have h₂ := B.balance (ℓ 0) (qb ℓ) v (fun i => (X.v (.inr (.inr i))).1)
    (fun i => X.z (.inr i)) (fun w => (X.a (pB w)).1) ha.b
  have third (a b c : Port A B) : ![a,b,c] 2 = c := rfl
  simp only [link,h.heads,h.tails,h.mom_e,Fintype.sum_sum_type,Fin.sum_univ_two,
    Fin.sum_univ_three,head,tail,pF,pG,start,stop,e,Fin.succ_zero_eq_one,Fin.castSucc_zero,
    Fin.castSucc_one,one_ne_zero,↓reduceIte,Matrix.cons_val_zero,Matrix.cons_val_one,
    third,atV_neg,atV_add,atV_sub,show (1:Fin 2).succ=2 from rfl]
  have eq {x y a b u w : Momentum} (h₁ : x+a=u) (h₂ : y+b=w) :
      x+y = (u+w)-(a+b) := by rw [← h₁,← h₂];abel
  rw [eq h₁ h₂]
  abel
end Valid

end QED.ChainPilot.Mixed
end
