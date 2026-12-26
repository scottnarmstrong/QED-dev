/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenDensity

/-!
# Degree and dimension bounds for the undoubled graded simplex
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open Matrix SetDWard SetALinkV
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)

namespace Shell
open QED.Algebra.DiracTrace (slashV)
open QED.ThreeLoopD.SetDTrace
open SetEThree (Grows)

open QED.TwoLoop.Bridge (IsLoopPoly IsLoopPolyMat)
open QED.GradedProof.X1D
open QED.TwoLoop.PauliZeroLimit (node lbasis node_injOn)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

open SetEFixed (EntryLim VertexFun)
variable {t : ℕ}
variable (O : OpenData C L) (Q : Params) (U : Fin (n+1) → Params)
variable (d : Fin L ≃ PhotonLine C) (side : Fin n → Bool) (e : Fin (t+1) ≃ Fields n L)

include O in
theorem few (h : Standard C) : L+L ≤ n := by
  have hh := Fintype.card_le_of_injective (positions O h) (positions O h).injective
  simp only [Fintype.card_fin] at hh
  omega

theorem degree_budget : bound O + 1 ≤ ∑ j, (κ j).order := by
  rw [bound,Fintype.sum_sum_type,← Equiv.sum_comp O.ord (fun j => (κ j).order),Fin.sum_univ_succ]
  rw [show ∑ i : Fin L × Bool, projDeg κ O (.inr i) = 0 by simp [projDeg],add_zero,add_comm]
  apply Nat.add_le_add
  · cases κ (O.ord 0) <;> decide
  · apply Finset.sum_le_sum
    intro i _
    simp only [projDeg,Sum.elim_inl]
    cases κ (O.ord i.succ) <;> decide

theorem bound_grade (g : Graded.Grading κ) :
    bound O + 1 ≤ Graded.gradedOrder κ g :=
  (degree_budget O).trans (Nat.le_add_right _ _)

end Shell

namespace Grades
open QED.Integration.Feynman (simplexSet)

def dim (s : Item n) := n + loopCount (item s).rep * 2 - 1

theorem dim_le (hn : 0 < n) (hk : n ≤ 8) (s : Item n) : dim s ≤ 15 := by
  have := Shell.few (layout hn s) (std s)
  unfold dim
  omega

theorem deg_le (hn : 0 < n) (s : Item n) : Shell.bound (layout hn s) ≤ 8 := by
  have hg := (entry_props (by decide : 0 < 9) (item s) (List.get_mem ..)).2.2.1
  have := Shell.bound_grade (layout hn s) (item s).grad
  omega

def indices (hn : 0 < n) (s : Item n) :
    Fin (dim s + 1) ≃ Shell.Fields n (loopCount (item s).rep) :=
  (Fintype.equivFinOfCardEq (by simp [dim,Shell.Fields]; omega)).symm

end Grades

end
end QED.OpenCatalogue.Routing
end
