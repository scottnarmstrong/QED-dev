/-
Adapted from QED-dev by Scott Armstrong.
Copyright (c) 2026 Scott Armstrong.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transporting closed cycles and regulator coefficients under charge erasure
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.Graded
open QED.ChainProof.SetCPauli QED.TwoLoop.Relabel
namespace QED.OrderNine.VertexReduction
noncomputable section

variable {nf na N : ℕ} {κ : Fin N → Wick.VertexKind}
variable {F : Type} {C : Contraction nf na κ} {g : Grading κ}


variable (Φ : Lepton.Flavors F) (C : Contraction nf na κ)

def flavors : Graded.Flavoring F κ ≃ Graded.Flavoring F (gKinds κ) :=
  Equiv.arrowCongr fvGK (Equiv.refl F)

@[simp] theorem flavors_apply (φ : Graded.Flavoring F κ) (t : Wick.FermionVertex (gKinds κ)) :
    flavors φ t = φ (fvGK.symm t) := rfl

theorem read (φ : Graded.Flavoring F κ) (x : Fin nf ⊕ Wick.FermionVertex κ) :
    Graded.fermionFlavor Φ (flavors φ) (extFGK x) = Graded.fermionFlavor Φ φ x := by
  cases x <;> simp [Graded.fermionFlavor]

theorem preserves (φ : Graded.Flavoring F κ) :
    Graded.Preserves Φ (toGK C) (flavors φ) ↔ Graded.Preserves Φ C φ := by
  constructor
  · intro h x
    have := h (extFGK x)
    rwa [toGK_fst_apply,read,read] at this
  · intro h y
    obtain ⟨x,rfl⟩ := extFGK.surjective y
    rw [toGK_fst_apply,read,read]
    exact h x

def cycles : Quotient (Equiv.Perm.SameCycle.setoid C.1.1) ≃
    Quotient (Equiv.Perm.SameCycle.setoid (toGK C).1.1) :=
  Quotient.congr extFGK (fun x y => (sameCycle_permCongr_iff extFGK C.1.1 x y).symm)

theorem cycles_mk (x : Fin nf ⊕ Wick.FermionVertex κ) :
    cycles C (Quotient.mk _ x) = Quotient.mk _ (extFGK x) := rfl

def closed : ClosedLoop C ≃ ClosedLoop (toGK C) :=
  Equiv.subtypeEquiv (cycles C) fun q => by
    refine forall_congr' fun i => not_congr ?_
    rw [← (cycles C).injective.eq_iff,cycles_mk]
    rfl

open scoped Classical in
theorem weight {φ : Graded.Flavoring F κ} (h : Graded.Preserves Φ C φ) :
    Graded.loopWeight Φ (toGK C) (flavors φ) = Graded.loopWeight Φ C φ := by
  have h' := (preserves Φ C φ).mpr h
  unfold Graded.loopWeight
  symm
  refine Fintype.prod_equiv (closed C) _ _ fun q => ?_
  have he : (closed C q).1 = Quotient.mk _ (extFGK q.1.out) := by
    change cycles C q.1 = _
    rw [← cycles_mk,Quotient.out_eq]
  have hs : Equiv.Perm.SameCycle (toGK C).1.1 (closed C q).1.out (extFGK q.1.out) :=
    Quotient.exact ((Quotient.out_eq (closed C q).1).trans he)
  rw [GradedProof.VP2.fermionFlavor_eq_of_sameCycle Φ h' hs,read]

end
end QED.OrderNine.VertexReduction
end
