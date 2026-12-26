/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripAccounts
public import QED.FourLoop.Roster.SourceBudget
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The ten remaining family sums with a shared table of 67 lower graphs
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

theorem work_sizes :
    (fresh.map fun j => ((List.range 10).map fun n => (left j n).length).sum) =
    [9,34,98,54,126,609,54,84,60,18] := by
  let un (j : Job) := ((List.range 10).map fun n => (left j n).length).sum
  have he : fresh.map un =
      List.zipWith (fun (t : ℕ × ℕ) (i : ℕ) => t.2 - i) (childCounts roster)
        (fresh.map fun j => ((accounts j).flatMap Bill.tasks).length) := by
    unfold childCounts
    simp only [List.zipWith_map_left,List.zipWith_map_right,List.zipWith_self]
    refine List.map_inj_left.mpr fun j _ => ?_
    have hx := split_count_job j
    rw [(balanced j).length_eq] at hx
    exact (show ∀ a b c : ℕ, a+b=c → a=c-b by intros;omega) _ _ _ hx
  rw [show (fresh.map fun j => ((List.range 10).map fun n => (left j n).length).sum) =
        fresh.map un from rfl,he,Ledger.counts,totals.1]
  decide +kernel

theorem remaining_size :
    ((fresh.map fun j => ((List.range 10).map fun n => (left j n).length).sum)).sum =
      1146 ∧ (fresh.map fun j => ((accounts j).flatMap Bill.tasks).length).sum = 359 ∧
      3098 - 1146 = 1952 := by
  rw [work_sizes,totals.1]
  decide +kernel

def direct (j : Job) (P : Params) (D : Ct) (p' p : Momentum) (μ a b : Fin 4) :=
  ∑ n ∈ Finset.range 10, ((left j n).map (term P D p' p μ a b)).sum

def passed (j : Job) (P : Params) (D : Ct) (p' p : Momentum) (μ a b : Fin 4) :=
  ((accounts j).map (Bill.value P D p' p μ a b)).sum

def grouped (j : Job) : Amplitude := fun P D p' p ε μ => Matrix.of fun a b =>
  (1/I) * (direct j {P with ε} D p' p μ a b + passed j {P with ε} D p' p μ a b)

theorem settled {X : Params} {D : Ct} (hd : through X D)
    (j : Job) (P : Params) (p' p : Momentum) (μ a b : Fin 4) :
    (∑ n ∈ Finset.range 10, ((right j n).map (term P D p' p μ a b)).sum) =
      passed j P D p' p μ a b := by
  have hb : (claims j |>.map (price P D p' p μ a b)).sum = passed j P D p' p μ a b := by
    rw [((balanced j).map (price P D p' p μ a b)).sum_eq,unroll,passed]
    simp_rw [Bill.compute]
  rw [← hb,claims,unroll,← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  refine congrArg List.sum (List.map_inj_left.mpr fun n hn => ?_)
  have ht := List.mem_range.mp hn
  exact batch p' p μ a b hd _ _ (fun _ hr => good (j:=j) (List.mem_filter.mp hr).1)
    (tracked ht (tracked_all n ht) j)

theorem original {P : Params} {D : Ct} (hd : through P D)
    (j : Job) (p' p : Momentum) (ε : ℝ) :
    signed roster j P D p' p ε = grouped j P D p' p ε := by
  funext μ
  ext a b
  rw [signed,grouped,Matrix.of_apply,Matrix.of_apply,direct,← settled hd,← Finset.sum_add_distrib]
  refine congrArg ((1/I)*·) (Finset.sum_congr rfl fun n _ => ?_)
  rw [left,right,← cases_list,byJob,List.map_map]
  simp only [Function.comp_def,term,Campaign.Entry.actual]
  rfl

def combined : Amplitude := ∑ j ∈ fresh.toFinset, grouped j

theorem combined_eq {P : Params} {D : Ct} (hd : through P D) :
    Source.residual P D = combined P D := by
  funext p' p ε
  simp only [Source.residual,combined,Finset.sum_apply,original hd]

end
end QED.OrderNine.Campaign.Charge
end
