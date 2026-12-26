/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripReady
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scope of the two-stage convergence proofs on the actual roster
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.SetCLink
open QED.CyclePilot
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign.Charge
noncomputable section


open VertexReduction Ledger
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {g : Graded.Grading κ}


open QED.ChainPilot

theorem bounds {E : Campaign.Entry N} (he : E ∈ roster.rows N) :
    4 ≤ N ∧ N < 10 := by
  by_contra h
  have hm : roster.rows N = [] := by
    change Ledger.rows N = []
    unfold Ledger.rows
    split <;> first | rfl | omega
  rw [hm] at he
  cases he

theorem remaining {E : Campaign.Entry N} (he : E ∈ roster.rows N)
    (hc : marked E.row = true) :
    ∃ z ∈ basis, code (reduced E.row) = z.key ∧
      Bridge E (share (labels E.row.grad) (BaseValue z)) :=
  assigned_bridge (bounds he).1 (bounds he).2 he hc

theorem known {P : Params} {D : Ct} (hp : Mixed.PositiveData P D)
    {r : RepC N} (hr : r ∈ pairRows N)
    (p' p : Momentum) (μ a b : Fin 4) : OK r P D p' p μ a b := by
  have hg := (pair_good hr).1.2
  rcases List.mem_append.mp hr with ha|hb
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    have hh : VPChain.IsVPChain 3 e.rep := (isVPChain_iff _ _).mpr ⟨_,e.body⟩
    exact triple hp hh hg (by simp) _ _ _
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
    have hx : Mixed.selects Mixed.table e.row.rep e.row.grad := by
      obtain ⟨π,hκ,hc,hg⟩ := (identifies (g:=e.row.grad) e.irreducible e.irreducible).mp rfl
      exact ⟨e,he,π,hκ,hc,hg⟩
    exact Mixed.all_selected hp hx (by simp) _ _ _

/-- Exactly the rows for which the other integrability proofs are still needed. -/
def outstanding (n : ℕ) := ((roster.rows n).map Campaign.Entry.row).filter fun r => !(marked r)

theorem covered {P : Params} {D : Ct} (hp : Mixed.PositiveData P D)
    {r : RepC N} (hr : r ∈ survivors roster N) (h : r ∉ outstanding N)
    (p' p : Momentum) (μ a b : Fin 4) : OK r P D p' p μ a b := by
  rcases List.mem_append.mp hr with ho|hc
  · obtain ⟨hi,he⟩ := open_good ho
    exact ChainProof.SetELink.jointEnergyFirstIntegrable_openLine_graded P _ D r.grad hp.he
      he hi.1.1.1 hi.1.1.2.1 _ _ _ _ _ _ _
  rcases List.mem_append.mp hc with ha|hb
  · exact known hp ha p' p μ a b
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
  have hm : marked e.row = true := by
    by_contra hm
    exact h (List.mem_filter.mpr ⟨List.mem_map_of_mem he,by simp [hm]⟩)
  obtain ⟨_,_,_,ht⟩ := remaining he hm
  exact ht.regular hp p' p μ a b

end
end QED.OrderNine.Campaign.Charge
end
