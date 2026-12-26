/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFields

/-!
# Remove the external Kronecker constraints in the spin sum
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

namespace Valid
variable (h : Valid X gr)
include h

theorem external_fields (a b : Wick.FermionVertex κ → Id) (l : Wick.PhotonSlot κ → Id)
    (i j μ : Id) :
    ((∀ i' t, C.1.1 (.inl i') = .inr t → a t = i) ∧
        (∀ t i', C.1.1 (.inr t) = .inl i' → b t = j) ∧
        (∀ j' u, C.1.2 (.inl j') = .inr u → l u = μ)) ↔
      (a (X.v (.inl (Fin.last _))),b (X.v (.inl 0)),l (X.a (.inl none))) = (i,j,μ) := by
  simp only [Fin.forall_fin_one,h.output,h.probe,h.input_iff,Sum.inr.injEq,forall_eq,forall_eq',
    Prod.mk.injEq]

open scoped Classical in
theorem constrain (i j μ : Id)
    (F : (Wick.FermionVertex κ → Id) → (Wick.FermionVertex κ → Id) →
      (Wick.PhotonSlot κ → Id) → ℂ) :
    (∑ α, ∑ β, ∑ l, (if (∀ i' t, C.1.1 (.inl i') = .inr t → α t = i) ∧
        (∀ t i', C.1.1 (.inr t) = .inl i' → β t = j) ∧
        (∀ j' a, C.1.2 (.inl j') = .inr a → l a = μ) then (1:ℂ) else 0) * F α β l) =
      ∑ d, ∑ w, let s := h.fields (i,j,μ) d w; F s.1 s.2.1 s.2.2 := by
  let Y := fun t : FieldsAt κ =>
    if (t.1 (X.v (.inl (Fin.last _))),t.2.1 (X.v (.inl 0)),t.2.2 (X.a (.inl none))) = (i,j,μ)
    then F t.1 t.2.1 t.2.2 else 0
  calc
    _ = ∑ t, Y t := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [Y,h.external_fields,ite_mul,one_mul,zero_mul]
    _ = _ := by
      rw [← h.fieldEquiv.sum_comp,Fintype.sum_prod_type]
      have he (t : Ends) (d : Keys H) (w : Bind H) :
          Y (h.fieldEquiv (t,d,w)) =
          if t = (i,j,μ) then
            let s := h.fields (i,j,μ) d w
            F s.1 s.2.1 s.2.2
          else 0 := by
        change Y (h.fields t d w) = _
        simp only [Y,h.fα,h.fβ,h.fL]
        have ht : (alpha t.1 w (.inl (Fin.last _)),beta t.2.1 w (.inl 0),lor t.2.2 d w (.inl none)) = t := by
          simp only [alpha,beta,lor,Fin.snoc_last,Fin.cons_zero]
          rfl
        rw [ht]
        split <;> simp_all only
      conv_lhs => arg 2; ext; rw [Fintype.sum_prod_type]
      simp only [he,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,
        ↓reduceIte]
end Valid

end QED.ChainPilot.Marked
end
