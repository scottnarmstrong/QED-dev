/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.OrderNineCells
public import QED.FourLoop.Roster.CampaignJobs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exact tagged partition before removing the prescription
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.ChainPilot QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration Real
namespace QED.OrderNine
noncomputable section

namespace Campaign



def selected (sel : Selection) : Amplitude := fun P D p' p ε =>
  Graded.familyVertex {P with ε} (flavors P) D sel 9 p' p

def complement : Selection := fun C g =>
  (restSel C g ∧ ¬ Mixed.selects Mixed.table C g) ∧ ¬ ThreeLoop.IsOpenLineOnly C

def fiber {ι : Type} (sel : Selection) (index : Classifier ι) (j : ι) : Amplitude :=
  selected fun C g => sel C g ∧ index C g = j

theorem fiber_sum {ι : Type} [Fintype ι] (sel : Selection) (index : Classifier ι) :
    ∑ j, fiber sel index j = selected sel := by
  classical
  funext P D p' p ε μ
  ext i j
  simp only [Finset.sum_apply,fiber,selected,Matrix.sum_apply,Graded.familyVertex,
    Matrix.of_apply,← Finset.mul_sum]
  apply congrArg ((1/I) * ·)
  unfold Graded.selectedPart
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  apply congrArg
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [← Finset.filter_filter]
  exact Finset.sum_fiberwise _ (fun C => index C g) _

def raw (index : Classifier Job) (j : Job) : Amplitude :=
  fiber complement index j + if j=.V then openSector else 0

theorem raw_sum (index : Classifier Job) :
    ∑ j, raw index j = Mixed.others := by
  rw [split_open]
  simp only [raw,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [fiber_sum,add_comm]
  rfl

theorem all_terms (index : Classifier Job) :
    total = knownPart + ∑ j, raw index j := by rw [raw_sum,split_two]

/-- A sufficient proof obligation for dropping the unmatched part.
The identification of the matched part with its representative sum is separate. -/
def Exhaustive (index : Classifier Job) : Prop :=
  ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ),
    Graded.gradedOrder κ g = 9 → complement C g → index C g ≠ .unassigned

theorem unassigned_zero {index : Classifier Job} (h : Exhaustive index) :
    raw index .unassigned = 0 := by
  classical
  rw [raw,ite_eq_right (by decide),add_zero]
  funext P D p' p ε μ
  ext i j
  simp only [fiber,selected,Graded.familyVertex,Matrix.of_apply,Graded.selectedPart,
    Pi.zero_apply,Matrix.zero_apply]
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero (fun _ _ => mul_eq_zero_of_right _ ?_)
  refine Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun g hg => ?_))
  refine Finset.sum_eq_zero (fun C hC => ?_)
  exact (h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hC).2.1
    (Finset.mem_filter.mp hC).2.2).elim

end Campaign

end
end QED.OrderNine
end
