/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.RegradeTable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Remaining two-stage regularity by family and the exact 1,108 row work list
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


open ChainPilot

theorem input_row {j : Job} {r : RepC N} (hr : r ∈ left j N) :
    ∃ e ∈ roster.rows N, e.job = j ∧ e.row = r := by
  obtain ⟨e,h,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
  obtain ⟨he,hj⟩ := List.mem_filter.mp h
  exact ⟨e,he,of_decide_eq_true hj,rfl⟩

theorem from_book {j : Job} {r : RepC N} (hr : r ∈ borrowed j N) :
    ∃ u ∈ calls j, code r = u.expanded.key := by
  obtain ⟨e,he,_,_⟩ := input_row (List.mem_filter.mp hr).1
  have hx := List.mem_map_of_mem (f:=code) hr
  rw [compares N j] at hx
  obtain ⟨u,hu,hk⟩ := List.mem_map.mp hx
  exact ⟨u,List.mem_flatMap.mpr ⟨N,List.mem_range.mpr (bounds he).2,hu⟩,hk.symm⟩

theorem plan {E : Campaign.Entry N} (he : E ∈ roster.rows N) (h : E.row ∉ plainRows E.job N) :
    (∃ z ∈ basis, code (reduced E.row) = z.key ∧
      Bridge E (share (labels E.row.grad) (BaseValue z))) ∨
    (∃ u ∈ calls E.job, code E.row = u.expanded.key ∧ Bridge E u.response) := by
  by_cases hc : marked E.row = true
  · exact Or.inl (remaining he hc)
  have hl : E.row ∈ left E.job N := by
    have hh : E ∈ (only roster E.job).rows N := List.mem_filter.mpr ⟨he,decide_eq_true rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_map_of_mem hh,by simp [hc]⟩
  have hx : elevated E.row = true := by
    by_contra hn
    exact h (List.mem_filter.mpr ⟨hl,by simp [hn]⟩)
  obtain ⟨u,hu,hk⟩ := from_book (j:=E.job) (List.mem_filter.mpr ⟨hl,hx⟩)
  exact Or.inr ⟨u,hu,hk,Reuse.bridge (valid_calls _ u hu) hk⟩

theorem resolved {P : Params} {D : Ct} (hp : Mixed.PositiveData P D)
    {r : RepC N} (hr : r ∈ survivors roster N) (h : ∀ j ∈ fresh, r ∉ plainRows j N)
    (p' p : Momentum) (μ a b : Fin 4) : OK r P D p' p μ a b := by
  by_cases ht : r ∈ outstanding N
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
    have hv : ∀ j : Job, j ≠ .unassigned ∧ j ≠ .V → j ∈ fresh := by decide +kernel
    rcases plan he (h e.job (hv _ e.valid)) with ⟨_,_,_,ha⟩|⟨_,_,_,ha⟩ <;>
      exact ha.regular hp p' p μ a b
  · exact covered hp hr ht p' p μ a b

def backlog (j : Job) := ((List.range 10).map fun n => (plainRows j n).length).sum

theorem add_back (j : Job) :
    backlog j + (calls j).length =
    ((List.range 10).map fun n => (left j n).length).sum := by
  rw [backlog,calls,List.length_flatMap,← List.sum_map_add]
  refine congrArg List.sum (List.map_inj_left.mpr fun n _ => ?_)
  have he : (borrowed j n).length = (changes n j).length := by
    simpa using congrArg List.length (compares n j)
  rw [← he,plainRows,borrowed]
  generalize left j n = l
  induction l with
  | nil => rfl
  | cons x xs ih => cases hx : elevated x <;> simp [hx] <;> omega

theorem schedule : fresh.map backlog = [9,30,70,54,126,603,54,84,60,18] := by
  have he : fresh.map backlog =
      List.zipWith (fun (x y : ℕ) => x-y)
      (fresh.map fun j => ((List.range 10).map fun n => (left j n).length).sum)
      (fresh.map fun j => (calls j).length) := by
    simp only [List.zipWith_map_left,List.zipWith_map_right,List.zipWith_self]
    refine List.map_inj_left.mpr fun j _ => ?_
    exact (show ∀ a b c : ℕ, a+b=c → a=c-b by intros;omega) _ _ _ (add_back j)
  rw [he,distribution.1,work_sizes]
  decide +kernel

theorem workload :
    (fresh.map backlog).sum = 1108 ∧ (fresh.flatMap calls).length = 38 ∧
    3098 - (fresh.map backlog).sum = 1990 ∧ shared.length = 67 := by
  rw [schedule,List.length_flatMap,distribution.1,totals.2.2.2.2.1]
  decide +kernel

end
end QED.OrderNine.Campaign.Charge
end
