/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripAll
public import QED.FourLoop.Roster.StripPolynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching the entire charge ledger including its multiplicities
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



def ledger := (List.range 10).flatMap requests

theorem match_all : ledger.Perm wanted := by
  have he : sort 18 ledger = sort 18 wanted := by decide +kernel
  exact (sorted ledger 18).symm.trans (he.symm ▸ sorted _ _)

theorem split_count :
    ledger.length = 969 ∧
    (ledger.filter fun x => (basisAt x.1).grade == 7).length = 829 ∧
    (ledger.filter fun x => (basisAt x.1).grade == 5).length = 129 ∧
    (ledger.filter fun x => (basisAt x.1).grade == 3).length = 10 ∧
    (ledger.filter fun x => (basisAt x.1).grade == 1).length = 1 := by decide +kernel

theorem counted (n : ℕ) (hn : n < 10) :
    ((survivors roster n).filter marked).length = (requests n).length := by
  simpa using congrArg List.length (verified n hn)

theorem charges :
    ((List.range 10).map fun n => ((survivors roster n).filter marked).length).sum = 969 := by
  have h : (List.range 10).map (fun n => ((survivors roster n).filter marked).length) =
      (List.range 10).map (fun n => (requests n).length) :=
    List.map_inj_left.mpr fun n hn => counted n (List.mem_range.mp hn)
  rw [h]
  simpa [ledger,List.length_flatMap] using split_count.1

end
end QED.OrderNine.Campaign.Charge
end
