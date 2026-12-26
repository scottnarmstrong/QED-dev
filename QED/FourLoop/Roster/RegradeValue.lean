/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.RegradeUse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed sums of the ten families after both reductions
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

theorem revalued (P : Params) (D : Ct) (p' p : Momentum) (μ a b : Fin 4)
    (l : List (RepC N)) (s : List Reuse) (hi : ∀ r ∈ l, IsOnePI r.rep)
    (hv : ∀ u ∈ s, u.Valid) (hk : l.map code = s.map fun u => u.expanded.key) :
    (l.map (term P D p' p μ a b)).sum = (s.map fun u => u.response P D p' p μ a b).sum := by
  induction l generalizing s with
  | nil => cases s <;> simp_all
  | cons r l ih =>
    cases s with
    | nil => simp at hk
    | cons u s =>
      obtain ⟨h,h'⟩ := List.cons.inj hk
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
        same P D p' p μ a b (hi r List.mem_cons_self) u.expanded h,
        Reuse.equality (hv u List.mem_cons_self),
        ih _ (fun _ h => hi _ (List.mem_cons_of_mem _ h))
          (fun _ h => hv _ (List.mem_cons_of_mem _ h)) h']

def todo (j : Job) (P : Params) (D : Ct) (p' p : Momentum) (μ a b : Fin 4) :=
  ∑ n ∈ Finset.range 10, ((plainRows j n).map (term P D p' p μ a b)).sum

def called (j : Job) (P : Params) (D : Ct) (p' p : Momentum) (μ a b : Fin 4) :=
  ((calls j).map fun u => u.response P D p' p μ a b).sum

theorem direct_eq (j : Job) (P : Params) (D : Ct) (p' p : Momentum) (μ a b : Fin 4) :
    direct j P D p' p μ a b = todo j P D p' p μ a b + called j P D p' p μ a b := by
  rw [direct,todo,called,calls,unroll,← List.toFinset_range,
    List.sum_toFinset _ List.nodup_range,List.sum_toFinset _ List.nodup_range,← List.sum_map_add]
  refine congrArg List.sum (List.map_inj_left.mpr fun n hn => ?_)
  rw [cases_list _ elevated]
  refine congrArg (_ + ·) (revalued _ _ _ _ _ _ _ _ _ ?_ ?_ (compares n j))
  · exact fun r hr => (good (j:=j) (List.mem_filter.mp (List.mem_filter.mp hr).1).1).1
  · exact fun _ hu => valid_calls j _ (List.mem_flatMap.mpr ⟨n,hn,hu⟩)

def compact (j : Job) : Amplitude := fun P D p' p ε μ => Matrix.of fun a b =>
  (1/I) * (todo j {P with ε} D p' p μ a b + called j {P with ε} D p' p μ a b +
    passed j {P with ε} D p' p μ a b)

theorem original_eq {P : Params} {D : Ct} (hd : through P D) (j : Job) :
    signed roster j P D = compact j P D := by
  funext p' p ε
  rw [original hd]
  funext μ
  ext i k
  rw [grouped,compact,Matrix.of_apply,Matrix.of_apply,direct_eq]

end
end QED.OrderNine.Campaign.Charge
end
