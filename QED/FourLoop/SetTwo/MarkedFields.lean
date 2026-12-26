/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedWeight

/-!
# Open and closed spin labels, external and internal Lorentz labels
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

abbrev Spin (H : Host) := (Fin H.m → Id) × (Fin H.m → Id)
abbrev Keys (H : Host) := (Fin H.b → Id) × (Fin H.r → Duo)
abbrev Cells (H : Host) := (i : Fin H.r) → Cell (H.A i)
abbrev Bind (H : Host) := Spin H × Cells H

def alpha (i : Id) (w : Bind H) : Site H → Id
  | .inl a => (Fin.snoc w.1.1 i : Fin (H.m+1) → Id) a
  | .inr ⟨j,a⟩ => (w.2 j).2.1 a
def beta (i : Id) (w : Bind H) : Site H → Id
  | .inl a => (Fin.cons i w.1.2 : Fin (H.m+1) → Id) a
  | .inr ⟨j,a⟩ => (w.2 j).2.2 a

def lor (μ : Id) (d : Keys H) (w : Bind H) : Port H → Id
  | .inl a => a.elim μ d.1
  | .inr ⟨j,a⟩ => indices (d.2 j) (w.2 j).1 a

namespace Valid
variable (h : Valid X gr)
include h

noncomputable def fields (t : Ends) (d : Keys H) (w : Bind H) : FieldsAt κ :=
  (alpha t.1 w ∘ h.sites.symm,beta t.2.1 w ∘ h.sites.symm,lor t.2.2 d w ∘ h.ports.symm)

theorem fα (t : Ends) (d : Keys H) (w : Bind H) (s : Site H) :
    (h.fields t d w).1 (X.v s) = alpha t.1 w s := by simp only [fields,h.pre_v,Function.comp_apply]

theorem fβ (t : Ends) (d : Keys H) (w : Bind H) (s : Site H) :
    (h.fields t d w).2.1 (X.v s) = beta t.2.1 w s := by simp only [fields,h.pre_v,Function.comp_apply]

theorem fL (t : Ends) (d : Keys H) (w : Bind H) (s : Port H) :
    (h.fields t d w).2.2 (X.a s) = lor t.2.2 d w s := by simp only [fields,h.pre_a,Function.comp_apply]

def read (X : Data C H) (s : FieldsAt κ) : Ends × Keys H × Bind H :=
  let a := s.1 ∘ X.v
  let b := s.2.1 ∘ X.v
  let l := s.2.2 ∘ X.a
  ((a (.inl (Fin.last _)),b (.inl 0),l (.inl none)),
    ((fun k => l (.inl (some k))),fun j => (l (.inr ⟨j,.inl 0⟩),l (.inr ⟨j,.inl 1⟩))),
    ((fun i => a (.inl i.castSucc)),fun i => b (.inl i.succ)),
    fun j => extractCell (fun i => a (.inr ⟨j,i⟩)) (fun i => b (.inr ⟨j,i⟩))
      (fun k => l (.inr ⟨j,k⟩)))

noncomputable def fieldEquiv : (Ends × Keys H × Bind H) ≃ FieldsAt κ where
  toFun t := h.fields t.1 t.2.1 t.2.2
  invFun := read X
  left_inv t := by
    simp only [read,extractCell,Function.comp_apply,h.fα,h.fβ,h.fL,alpha,beta,lor,
      Fin.snoc_last,Fin.snoc_castSucc,Fin.cons_zero,Fin.cons_succ]
    rfl
  right_inv t := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext u
      obtain ⟨s,rfl⟩ := h.fermions.2 u
      rw [h.fα]
      rcases s with j|⟨i,j⟩
      · cases j using Fin.lastCases <;> simp only [alpha,Fin.snoc_last,Fin.snoc_castSucc] <;> rfl
      rfl
    · funext u
      obtain ⟨s,rfl⟩ := h.fermions.2 u
      rw [h.fβ]
      rcases s with j|⟨i,j⟩
      · cases j using Fin.cases <;> simp only [beta,Fin.cons_zero,Fin.cons_succ] <;> rfl
      rfl
    · funext u
      obtain ⟨s,rfl⟩ := h.slots.2 u
      rw [h.fL]
      rcases s with (_|j) | ⟨i,j|⟨k,b⟩⟩
      · rfl
      · rfl
      · fin_cases j <;> rfl
      · cases b <;> rfl

end Valid

end QED.ChainPilot.Marked
end
