/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixSites

/-!
# Photon counterterm momentum and the two slot orientations
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real

def dock : Blank A B → Fin 2 → Port A B
  | .inl _,j => pA (.inl j)
  | .inr _,j => pB (.inl j)

def duo (d : Keys) : Blank A B → Duo :=
  Sum.elim (fun _ => d.2.1) (fun _ => d.2.2)

theorem lor_dock (t : Ends) (d : Keys) (w : Bind A B) (i : Blank A B) :
    lor t.2.2 d w (dock i 0) = (duo d i).1 ∧ lor t.2.2 d w (dock i 1) = (duo d i).2 := by
  cases i <;> exact ⟨rfl,rfl⟩

theorem sockets (i : Blank A B) :
    (pickSlot A B i 0 = dock i 0 ∧ pickSlot A B i 1 = dock i 1) ∨
    (pickSlot A B i 0 = dock i 1 ∧ pickSlot A B i 1 = dock i 0) := by
  cases i with
  | inl i =>
    cases A <;> try exact i.elim0
    rename_i _ j
    fin_cases j <;> first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩
  | inr i =>
    cases B <;> try exact i.elim0
    rename_i _ j
    fin_cases j <;> first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩

namespace Valid
variable (h : Valid X gr)
include h

theorem momentum (p' p : Momentum) (ℓ : Fin (L A B) → Momentum) (i : Blank A B) (j : Fin 2) :
    photonMomentum₂ C (fun _ => p'-p) (h.mom p' p ℓ) (X.a (dock i j)) =
      if j = 0 then -ℓ 0 else ℓ 0 := by
  classical
  let a := X.a (dock i j)
  have he (r : PLine A B) := h.links p' p ℓ r
    (fun b k => if b = a then k else 0) (fun b k => by split <;> simp)
  unfold a at he
  rw [photonMomentum₂,h.sum_g,Fin.sum_univ_one]
  simp only [he,h.probe,Sum.inr.injEq,h.slots.1.eq_iff,Fintype.sum_sum_type,Fin.sum_univ_three]
  cases i <;> fin_cases j <;> simp [start,stop,pG,dock,pA,pB]

theorem ct_vertex (P : Params) (D : Ct) (x : Paint A B) (p' p : Momentum)
    (ℓ : Fin (L A B) → Momentum) (t : Ends) (d : Keys) (w : Bind A B) (i : Blank A B) :
    localVertex P D C gr (h.flav x) p' p (h.mom p' p ℓ) (h.fields t d w)
      (X.z i) = ctTerm P D (level i) (ℓ 0) (duo d i) := by
  let a := fun j => pc κ (X.z i) j (by rw [h.kind];rfl)
  have hs (j) : a j = X.a (pickSlot A B i j) :=
    ps_ext (h.ct i j).1.symm (h.ct i j).2.symm
  simp only [localVertex,h.grade,vertexFactor_eq_of_photonCt _ _ _ _ _ _ _ _ _ _ _ (h.kind i)]
  change photonCtFactor _ (photonMomentum₂ C (fun _ => p'-p) (h.mom p' p ℓ) (a 0))
    ((h.fields t d w).2.2 (a 0)) ((h.fields t d w).2.2 (a 1)) = _
  obtain ⟨h0,h1⟩ := lor_dock t d w i
  rcases sockets i with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [hs,hs,ha,hb,h.momentum,h.fL,h.fL,h0,h1,ite_eq_left rfl,photonCtFactor_neg]
    rfl
  rw [hs,hs,ha,hb,h.momentum,h.fL,h.fL,h1,h0,ite_eq_right one_ne_zero,photonCtFactor_comm]
  rfl

end Valid

end QED.ChainPilot.Mixed
end
