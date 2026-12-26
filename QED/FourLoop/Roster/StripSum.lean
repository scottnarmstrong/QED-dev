/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripMap
public import QED.FourLoop.Roster.StripLedger
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The full four-loop amplitude with 969 charge rows evaluated on 156 lower graphs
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


def untouched (n : ℕ) := (survivors roster n).filter (fun r => !(marked r))

theorem cases_list {α : Type} (l : List α) (p : α → Bool) (v : α → ℂ) :
    (l.map v).sum = ((l.filter fun r => !(p r)).map v).sum + ((l.filter p).map v).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => cases hx : p x <;> simp [hx,ih,add_assoc,add_left_comm]

theorem unmarked_count :
    ((List.range 10).map fun n => (untouched n).length).sum = 2129 := by
  let a (n : ℕ) := ((survivors roster n).filter marked).length
  have h : ((List.range 10).map fun n => (survivors roster n).length).sum = 3098 := by
    simpa only [liveKeys,List.length_flatMap,kept,List.length_map] using live_length.2
  have ht (n : ℕ) : (survivors roster n).length = (untouched n).length + a n := by
    unfold untouched a
    generalize survivors roster n = l
    induction l with
    | nil => rfl
    | cons x xs ih => cases hx : marked x <;> simp [hx,ih] <;> omega
  simp only [ht,List.sum_map_add] at h
  have hs : ((List.range 10).map a).sum = 969 := charges
  exact (show ∀ u v : ℕ, u + v = 3098 → v = 969 → u = 2129 by intros; omega) _ _ h hs

variable (P : Params) (D : Ct) (p' p : Momentum) (μ a b : Fin 4)

def primary := ∑ n ∈ Finset.range 10, ((untouched n).map (term P D p' p μ a b)).sum
def lowerSum := (basis.map (amount P D p' p μ a b)).sum

theorem charged {X : Params} (hd : through X D) :
    (∑ n ∈ Finset.range 10, (((survivors roster n).filter marked).map
      (term P D p' p μ a b)).sum) = lowerSum P D p' p μ a b := by
  rw [lowerSum,←packed,← (match_all.map (price P D p' p μ a b)).sum_eq,ledger,unroll,
    ← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  refine congrArg List.sum (List.map_inj_left.mpr (fun n hn => ?_))
  have ht := List.mem_range.mp hn
  exact batch p' p μ a b hd _ _
    (fun r hr => (surviving roster ht (List.mem_filter.mp hr).1).1) (verified n ht)

theorem formula (hd : through P D) (ε : ℝ) :
    total P D p' p ε μ a b =
      (1/I) * (primary {P with ε} D p' p μ a b + lowerSum {P with ε} D p' p μ a b) := by
  rw [all_terms,primary,← charged _ _ _ _ _ _ _ hd,← Finset.sum_add_distrib]
  refine congrArg ((1/I)*·) (Finset.sum_congr rfl fun n _ => ?_)
  exact cases_list _ marked _

theorem inventory :
    ((List.range 10).map fun n => ((survivors roster n).filter marked).length).sum = 969 ∧
    ((List.range 10).map fun n => (untouched n).length).sum = 2129 ∧
    basis.length = 156 ∧ (basis.map Core.key).Nodup ∧ ledger.Perm wanted :=
  ⟨charges,unmarked_count,sizes.1,distinct,match_all⟩

end
end QED.OrderNine.Campaign.Charge
end
