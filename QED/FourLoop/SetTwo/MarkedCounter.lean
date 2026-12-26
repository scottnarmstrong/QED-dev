/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedConstrain

/-!
# The incoming momentum at a local photon vertex in either orientation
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
open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real
open Mixed (realize localVertex ctTerm node siteTerm spinTerm light internalTerm pieceTerm norm inner)

def dock (i : Blank H) (j : Fin 2) : Port H := .inr ⟨i.1,.inl j⟩

def socketFlow (i : Blank H) (j : Fin 2) :=
  ∑ r : PLine H, ((if stop r = dock i j then pG r else 0) -
                 (if start r = dock i j then pG r else 0))

def Wired (H : Host) :=
  ∀ (i : Blank H) (j : Fin 2) k, socketFlow i j k =
      (if j = 0 then -H.feed i.1 else H.feed i.1) k

theorem lor_dock (t : Ends) (d : Keys H) (w : Bind H) (i : Blank H) :
    lor t.2.2 d w (dock i 0) = (d.2 i.1).1 ∧ lor t.2.2 d w (dock i 1) = (d.2 i.1).2 :=
  ⟨rfl,rfl⟩

theorem orient (A : Piece) (i : Fin A.c) :
    (A.ctSlot 0 = .inl 0 ∧ A.ctSlot 1 = .inl 1) ∨
    (A.ctSlot 0 = .inl 1 ∧ A.ctSlot 1 = .inl 0) := by
  cases A <;> try exact i.elim0
  rename_i _ j
  fin_cases j <;> first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩

theorem sockets (i : Blank H) :
    (pick i 0 = dock i 0 ∧ pick i 1 = dock i 1) ∨
    (pick i 0 = dock i 1 ∧ pick i 1 = dock i 0) := by
  unfold pick dock
  rcases orient _ i.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · left; rw [h₁,h₂];exact ⟨rfl,rfl⟩
  right; rw [h₁,h₂];exact ⟨rfl,rfl⟩

namespace Valid
variable (h : Valid X gr)
include h

theorem momentum (hw : Wired H) (p' p : Momentum) (ℓ : Fin H.l → Momentum) (i : Blank H) (j : Fin 2) :
    photonMomentum₂ C (fun _ => p'-p) (h.mom p' p ℓ) (X.a (dock i j)) =
      if j = 0 then -feed H p' p ℓ i.1 else feed H p' p ℓ i.1 := by
  classical
  let a := X.a (dock i j)
  have he (r : PLine H) := h.links p' p ℓ r
    (fun b k => if b = a then k else 0) (fun b k => by split <;> simp)
  unfold a at he
  rw [photonMomentum₂,h.sum_g,Fin.sum_univ_one]
  have heq := congrArg (realize p' p ℓ) (funext (hw i j))
  have hn : (Sum.inl none : Port H) ≠ dock i j := by simp [dock]
  simp only [he,h.probe,Sum.inr.injEq,h.slots.1.eq_iff,hn,↓reduceIte,zero_add,feed]
  simpa only [socketFlow,map_sum,map_sub,apply_ite,map_neg,map_zero] using heq

theorem ct_vertex (hw : Wired H) (P : Params) (D : Ct) (x : Paint H) (p' p : Momentum)
    (ℓ : Fin H.l → Momentum) (t : Ends) (d : Keys H) (w : Bind H) (i : Blank H) :
    localVertex P D C gr (h.flav x) p' p (h.mom p' p ℓ) (h.fields t d w)
      (X.z i) = ctTerm P D (H.A i.1).grade (feed H p' p ℓ i.1) (d.2 i.1) := by
  let a := fun j => pc κ (X.z i) j (by rw [h.kind];rfl)
  have hs (j) : a j = X.a (pick i j) :=
    ps_ext (h.ct i j).1.symm (h.ct i j).2.symm
  simp only [localVertex,h.grade,vertexFactor_eq_of_photonCt _ _ _ _ _ _ _ _ _ _ _ (h.kind i)]
  change photonCtFactor _ (photonMomentum₂ C (fun _ => p'-p) (h.mom p' p ℓ) (a 0))
    ((h.fields t d w).2.2 (a 0)) ((h.fields t d w).2.2 (a 1)) = _
  obtain ⟨h0,h1⟩ := lor_dock t d w i
  rcases sockets i with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [hs,hs,ha,hb,h.momentum hw,h.fL,h.fL,h0,h1,ite_eq_left rfl,photonCtFactor_neg]
    rfl
  rw [hs,hs,ha,hb,h.momentum hw,h.fL,h.fL,h1,h0,ite_eq_right one_ne_zero,photonCtFactor_comm]
  rfl

end Valid

end QED.ChainPilot.Marked
end
