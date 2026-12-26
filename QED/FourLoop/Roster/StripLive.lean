/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripRows
public import QED.FourLoop.Roster.RosterComplete
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All surviving rows in a single signed sum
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


def current : Orbit.ListAt 1 1 9 where
  rows t := if t < 10 then (survivors roster t).map sample else []
  valid := by
    rintro t x hx
    split at hx
    next ht =>
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
      obtain ⟨hi,hg⟩ := (surviving roster ht hr).1
      refine ⟨hi,hg,fun i => ?_⟩
      change r.grad i ≤ 9
      have hb := Finset.single_le_sum (f := OpenCatalogue.cost r.grad)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.1)
      rw [OpenCatalogue.sum_cost,hg,OpenCatalogue.cost,
        dite_eq_left (show r.kinds i.1 ≠ .gauge from i.2)] at hb
      change _ + 2*r.grad i ≤ 9 at hb
      omega
    next => simp at hx
  distinct t := by
    split
    next ht =>
      rw [List.map_map]
      exact kept_nodup ht
    next => simp

theorem specified (hg : Graded.gradedOrder κ g = 9) :
    current.selected C g ↔ IsOnePI C ∧ ¬ HasOddCycle C := by
  constructor
  · rintro ⟨r,hr,π,hκ,rfl,rfl⟩
    have hi := (isOnePI_relabelK_iff π hκ _).mpr (current.valid r hr).1
    refine ⟨hi, (keeps hi hg).mp ?_⟩
    rw [signature_relabel]
    simp only [current] at hr
    split at hr
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      exact List.mem_map_of_mem hs
    · simp at hr
  · rintro ⟨hi,he⟩
    have ht := (witnesses.locate complete hi hg).1
    obtain ⟨e,hr,hk⟩ := List.mem_map.mp ((keeps hi hg).mpr he)
    refine ⟨sample e,?_,(identifies (surviving roster ht hr).1.1 hi).mp hk⟩
    simp only [current,ite_eq_left ht]
    exact List.mem_map_of_mem hr

theorem after_reversal (P : Params) (D : Ct) (p' p : Momentum) (μ : Fin 4) :
    Graded.familyVertex P (OrderNine.flavors P) D (fun C _ => IsOnePI C) 9 p' p μ =
    Graded.familyVertex P (OrderNine.flavors P) D current.selected 9 p' p μ := by
  classical
  ext α β
  simp only [Graded.familyVertex,Graded.selectedPart,Matrix.of_apply]
  refine congrArg ((1/I) * ·) (Finset.sum_congr rfl fun n _ => congrArg _ ?_)
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv => ?_
  have hg := (Finset.mem_filter.mp hv).2
  have he : (Finset.univ : Finset (Contraction 1 1 u)).filter (fun L =>
      current.selected L v) = (Finset.univ.filter (fun L => IsOnePI L)).filter
      (fun L => ¬ HasOddCycle L) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr (fun _ _ => specified hg)
  rw [he,← Finset.sum_filter_add_sum_filter_not _ HasOddCycle]
  rw [Finset.filter_filter]
  have hz := sum_furry_revOne P (OrderNine.flavors P) D v (nf:=1) (nA:=1)
    (fun _ => p') (fun _ => p) (fun _ => p'-p) (by simp)
    (fun _ => α) (fun _ => β) (fun _ => μ)
  refine Eq.trans (congrArg₂ (· + ·) ?_ (Eq.refl _)) ((zero_add _).trans ?_)
  · refine Eq.trans (Finset.sum_congr ?_ (fun _ _ => rfl)) hz
    ext
    simp
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext
  simp

theorem all_terms (P : Params) (D : Ct) (p' p : Momentum) (ε : ℝ) (μ α β : Fin 4) :
    total P D p' p ε μ α β =
      (1/I) * ∑ n ∈ Finset.range 10,
        ((survivors roster n).map (term {P with ε} D p' p μ α β)).sum := by
  change Graded.familyVertex {P with ε} (OrderNine.flavors {P with ε}) D
    (fun C _ => IsOnePI C) 9 p' p μ α β = _
  rw [after_reversal]
  simp only [Graded.familyVertex,Matrix.of_apply]
  rw [current.formula _ _ _ _ _ _ (by simp)]
  refine congrArg ((1/I) * ·) (Finset.sum_congr rfl fun n hn => ?_)
  have ht : n < 10 := Finset.mem_range.mp hn
  simp only [current,ite_eq_left ht,List.map_map]
  rfl

end
end QED.OrderNine.Campaign.Charge
end
