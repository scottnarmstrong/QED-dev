/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.DonorStable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Cancel every unaffected row before taking limits
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetCPauli
open QED.TwoLoop.Relabel QED.TwoLoop.Enumeration
open QED.OpenCatalogue QED.OpenCatalogue.Routing
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign.Donor
noncomputable section
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {P : Params} {D E : Ct} {p' p : Momentum} {μ i j : Fin 4}

def picked (P : Params) (D : Ct) (p' p : Momentum) (μ i j : Fin 4) (N : ℕ) :=
  ((chosen N).map (Routing.original P (flavors P) D p' p μ i j)).sum

def untouched (N : ℕ) := ((codes N 9).filter fun w => !high w).flatMap group

theorem partition (N : ℕ) : (chosen N ++ untouched N).Perm (entries 9 N) := by
  have h := List.Perm.flatMap_right group (List.filter_append_perm high (codes N 9))
  rw [List.flatMap_append] at h
  exact h

theorem tranche_diff (ho : Only D E) (P : Params) (p' p : Momentum) (μ i j : Fin 4) (n : ℕ) :
    tranche P (flavors P) D p' p μ i j n - tranche P (flavors P) E p' p μ i j n =
      picked P D p' p μ i j (n+1) - picked P E p' p μ i j (n+1) := by
  have he : (untouched (n+1)).map (Routing.original P (flavors P) D p' p μ i j) =
      (untouched (n+1)).map (Routing.original P (flavors P) E p' p μ i j) := by
    refine List.map_congr_left fun r hr => ?_
    obtain ⟨w,hw,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨C,_,rfl⟩ := List.mem_map.mp hr
    exact congr P ho C _ (low (Bool.not_eq_true' _ |>.mp (List.mem_filter.mp hw).2)) p' p μ i j
  rw [tranche_eq,tranche_eq,←((partition (n+1)).map _).sum_eq,←((partition (n+1)).map _).sum_eq,
    List.map_append,List.map_append,List.sum_append,List.sum_append,he,add_sub_add_right_eq_sub]
  rfl

def five (P : Params) (D : Ct) (p' p : Momentum) (μ i j : Fin 4) :=
  picked P D p' p μ i j 3 + picked P D p' p μ i j 4

theorem sum (P : Params) (D : Ct) (p' p : Momentum) (μ i j : Fin 4) :
    ∑ n ∈ Finset.range 9, picked P D p' p μ i j (n+1) = five P D p' p μ i j := by
  have hz (n : ℕ) (h : 5 ≤ n) : picked P D p' p μ i j n = 0 := by
    simp only [picked,large h,List.map_nil,List.sum_nil]
  have h₁ : picked P D p' p μ i j 1 = 0 := by simp [picked,small.1]
  have h₂ : picked P D p' p μ i j 2 = 0 := by simp [picked,small.2]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,h₁,h₂,
    hz 5 (by decide),hz 6 (by decide),hz 7 (by decide),hz 8 (by decide),hz 9 (by decide),
    five,zero_add,add_zero]

theorem difference (ho : Only D E) (P : Params) (p' p : Momentum) (μ i j : Fin 4) (ε : ℝ) :
    openSector P D p' p ε μ i j - openSector P E p' p ε μ i j =
    (1/I) * (five {P with ε} D p' p μ i j - five {P with ε} E p' p μ i j) := by
  simp only [openSector,openLine,in_photon_coordinates,Matrix.of_apply,←mul_sub]
  rw [show flavors P = flavors {P with ε} from rfl,←Finset.sum_sub_distrib]
  simp only [tranche_diff ho,Finset.sum_sub_distrib,sum]
end
end QED.OrderNine.Campaign.Donor
end
