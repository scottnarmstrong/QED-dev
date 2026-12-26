/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.RegradeMap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The unresolved rows can be taken to have zero grading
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


open Graded

def elevated (r : RepC N) := decide (∃ t, 1 ≤ r.grad t)
def borrowed (j : Job) (n : ℕ) := (left j n).filter elevated
def plainRows (j : Job) (n : ℕ) := (left j n).filter fun r => !(elevated r)

theorem large_ct (g : Grading κ) (t : CtVertex κ) :
    N + 1 + 2*g t ≤ gradedOrder κ g := by
  have h0 := t.2
  have hk : 2 ≤ (κ t.1).order := by
    cases h : κ t.1 <;> first | decide | contradiction
  let c := OpenCatalogue.cost g
  let d (i : Fin N) := c i - 1
  have hs : (∑ i, c i) = (∑ i, d i) + N := by
    have ha : ∀ i, c i = d i + 1 := fun i =>
      (Nat.sub_add_cancel (OpenCatalogue.positive g i)).symm
    simp only [ha,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one]
  have ht := Finset.single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t.1)
  rw [← OpenCatalogue.sum_cost]
  change _ ≤ ∑ i, c i
  rw [hs]
  have hd : d t.1 = (κ t.1).order + 2*g t - 1 := by
    simp only [d,c,OpenCatalogue.cost,dite_eq_left h0]
  omega

theorem borrowed_nil (j : Job) (hn : 7 ≤ N) : borrowed j N = [] := by
  rw [borrowed,List.filter_eq_nil_iff]
  intro r hr h
  obtain ⟨t,ht⟩ := of_decide_eq_true h
  have hu := large_ct r.grad t
  rw [(good (j:=j) (List.mem_filter.mp hr).1).2] at hu
  omega

theorem plain_grades {j : Job} {r : RepC N} (hr : r ∈ plainRows j N) :
    r.grad = 0 ∧ ∀ i, r.kinds i ≠ .gaugeCt := by
  obtain ⟨hl,ha⟩ := List.mem_filter.mp hr
  constructor
  · funext t
    have hh : ¬ ∃ i, 1 ≤ r.grad i := by simpa [elevated] using ha
    exact Nat.eq_zero_of_not_pos fun h => hh ⟨t,h⟩
  · intro i hi
    have hh := (List.mem_filter.mp hl).2
    rw [(marked_iff r).mpr ⟨i,hi⟩] at hh
    cases hh

theorem low_basis : ∀ z ∈ basis, ∀ i, z.row.grad i < 2 := by decide +kernel

def checks (n : ℕ) (b : Job → List Reuse) :=
  ∀ j : Job, (borrowed j n).map code = (b j).map fun u => u.expanded.key

end
end QED.OrderNine.Campaign.Charge
end
