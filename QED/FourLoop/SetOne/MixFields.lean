/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixWeights
public import QED.FourLoop.SetOne.TripleTrace

/-!
# Reindexing the internal spinors and Lorentz indices
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

abbrev Id := Fin 4
abbrev Duo := Id × Id
abbrev Keys := Duo × Duo × Duo
abbrev Four := Id × Id × Id × Id
abbrev Cell (A : Piece) := (Fin A.h → Duo) × (Fin A.r → Id) × (Fin A.r → Id)
abbrev Bind (A B : Piece) := Four × Cell A × Cell B
abbrev Ends := Id × Id × Id
abbrev FieldsAt (κ : Fin N → Wick.VertexKind) :=
  (Wick.FermionVertex κ → Id) × (Wick.FermionVertex κ → Id) × (Wick.PhotonSlot κ → Id)

def indices (a : Duo) (r : Fin A.h → Duo) : A.Photon → Id
  | .inl i => ![a.1,a.2] i
  | .inr (j,b) => if b then (r j).2 else (r j).1

def alpha (i : Id) (w : Bind A B) : Site A B → Id :=
  Sum.elim ![w.1.1,w.1.2.2.1,i] (Sum.elim w.2.1.2.1 w.2.2.2.1)
def beta (j : Id) (w : Bind A B) : Site A B → Id :=
  Sum.elim ![j,w.1.2.1,w.1.2.2.2] (Sum.elim w.2.1.2.2 w.2.2.2.2)
def lor (μ : Id) (d : Keys) (w : Bind A B) : Port A B → Id :=
  Sum.elim ![d.1.1,μ,d.1.2] (Sum.elim (indices d.2.1 w.2.1.1) (indices d.2.2 w.2.2.1))

def extractCell (x y : Fin A.r → Id) (l : A.Photon → Id) : Cell A :=
  (fun j => (l (.inr (j,false)),l (.inr (j,true))),x,y)

namespace Valid
variable (h : Valid X gr)
include h

noncomputable def fields (t : Ends) (d : Keys) (w : Bind A B) : FieldsAt κ :=
  (alpha t.1 w ∘ h.sites.symm,beta t.2.1 w ∘ h.sites.symm,lor t.2.2 d w ∘ h.ports.symm)

theorem fα (t : Ends) (d : Keys) (w : Bind A B) (s : Site A B) :
    (h.fields t d w).1 (X.v s) = alpha t.1 w s := by simp only [fields,h.pre_v,Function.comp_apply]

theorem fβ (t : Ends) (d : Keys) (w : Bind A B) (s : Site A B) :
    (h.fields t d w).2.1 (X.v s) = beta t.2.1 w s := by simp only [fields,h.pre_v,Function.comp_apply]

theorem fL (t : Ends) (d : Keys) (w : Bind A B) (s : Port A B) :
    (h.fields t d w).2.2 (X.a s) = lor t.2.2 d w s := by simp only [fields,h.pre_a,Function.comp_apply]

def read (X : Data C A B) (s : FieldsAt κ) : Ends × Keys × Bind A B :=
  let a := s.1 ∘ X.v
  let b := s.2.1 ∘ X.v
  let l := s.2.2 ∘ X.a
  ((a (.inl 2),b (.inl 0),l (.inl 1)),
    ((l (.inl 0),l (.inl 2)),(l (pA (.inl 0)),l (pA (.inl 1))),
      (l (pB (.inl 0)),l (pB (.inl 1)))),
    (a (.inl 0),b (.inl 1),a (.inl 1),b (.inl 2)),
    extractCell (fun i => a (.inr (.inl i))) (fun i => b (.inr (.inl i))) (l ∘ pA),
    extractCell (fun i => a (.inr (.inr i))) (fun i => b (.inr (.inr i))) (l ∘ pB))

noncomputable def fieldEquiv : (Ends × Keys × Bind A B) ≃ FieldsAt κ where
  toFun t := h.fields t.1 t.2.1 t.2.2
  invFun := read X
  left_inv t := by
    simp only [read,extractCell,Function.comp_apply,h.fα,h.fβ,h.fL]
    rfl
  right_inv t := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext u
      obtain ⟨s,rfl⟩ := h.fermions.2 u
      rw [h.fα]
      rcases s with j|j|j
      · fin_cases j <;> rfl
      · rfl
      · rfl
    · funext u
      obtain ⟨s,rfl⟩ := h.fermions.2 u
      rw [h.fβ]
      rcases s with j|j|j
      · fin_cases j <;> rfl
      · rfl
      · rfl
    · funext u
      obtain ⟨s,rfl⟩ := h.slots.2 u
      rw [h.fL]
      rcases s with j| (j|⟨i,(_|_)⟩) | (j|⟨i,(_|_)⟩)
      · fin_cases j <;> rfl
      · fin_cases j <;> rfl
      · rfl
      · rfl
      · fin_cases j <;> rfl
      · rfl
      · rfl
end Valid

end QED.ChainPilot.Mixed
end
