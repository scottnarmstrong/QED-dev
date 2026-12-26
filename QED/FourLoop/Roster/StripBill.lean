/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripAssigned
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A family weight is a quadratic in two known lower counterterms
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


structure Bill where
  index : ℕ
  first : ℕ
  second : ℕ
  square : ℕ

def Bill.tasks (v : Bill) : List Request :=
  List.replicate v.first (v.index,[0]) ++ List.replicate v.second (v.index,[1])
    ++ List.replicate v.square (v.index,[0,0])

def claims (j : Job) := (List.range 10).flatMap fun n => invoice (tickets n) j

def Bill.cost (P : Params) (D : Ct) (v : Bill) : ℂ :=
  let x := fun k => (VertexReduction.delta P.e D electron k : ℂ)
  v.first * x 0 + v.second * x 1 + v.square * x 0 ^ 2

def Bill.value (P : Params) (D : Ct) (p' p : Momentum) (μ a b : Fin 4) (v : Bill) :=
  v.cost P D * term P D p' p μ a b (basisAt v.index).row

theorem Bill.compute (P : Params) (D : Ct) (p' p : Momentum) (μ a b : Fin 4) (v : Bill) :
    (v.tasks.map (price P D p' p μ a b)).sum = v.value P D p' p μ a b := by
  simp [tasks,value,cost,price,scalar,List.sum_replicate,nsmul_eq_mul,
    show (OrderNine.flavors P).openLine = electron from rfl]
  ring

def left (j : Job) (n : ℕ) := (byJob j n).filter fun r => !(marked r)
def right (j : Job) (n : ℕ) := (byJob j n).filter marked

theorem good {j : Job} {r : RepC N} (hr : r ∈ byJob j N) : Genuine r := by
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
  exact ⟨e.irreducible,e.degree⟩

theorem right_count (j : Job) :
    ((List.range 10).map fun n => (right j n).length).sum = (claims j).length := by
  rw [claims,List.length_flatMap]
  refine congrArg List.sum (List.map_inj_left.mpr fun n hn => ?_)
  have h := List.mem_range.mp hn
  simpa [right] using congrArg List.length (tracked h (tracked_all n h) j)

theorem split_count_job (j : Job) :
    ((List.range 10).map fun n => (left j n).length).sum + (claims j).length =
    gradedCount roster j := by
  rw [← right_count,← List.sum_map_add,gradedCount]
  refine congrArg List.sum (List.map_inj_left.mpr fun n _ => ?_)
  unfold left right
  conv_rhs => rw [← List.length_map (f:=Campaign.Entry.row)]
  change _ = (byJob j n).length
  generalize byJob j n = l
  induction l with
  | nil => rfl
  | cons x xs ih => cases hx : marked x <;> simp [hx] <;> omega

end
end QED.OrderNine.Campaign.Charge
end
