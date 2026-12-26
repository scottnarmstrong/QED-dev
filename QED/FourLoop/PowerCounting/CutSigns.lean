/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed boundaries and the submodularity of cut capacities
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Network
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
variable {α E X : Type} [DecidableEq α] {a : E → α × α} {s : α → ℝ} {k : E → ℝ}
variable {U : Finset E} {e : E} {S T : Finset α}

def bit (S : Finset α) (v : α) : ℝ := if v ∈ S then 1 else 0
def sign (a : E → α × α) (S : Finset α) (e : E) :=
  bit S (a e).2 - bit S (a e).1
def capacity (a : E → α × α) (k : E → ℝ) (U : Finset E) (S : Finset α) :=
  ∑ e ∈ U, |sign a S e| * k e

theorem boundary (a : E → α × α) (S : Finset α) (e : E) :
    (∑ v ∈ S, sign a {v} e) = sign a S e := by
  simp [sign,bit,Finset.sum_sub_distrib]

theorem cases_sign (a : E → α × α) (S : Finset α) (e : E) :
    sign a S e = 1 ∨ sign a S e = -1 ∨ sign a S e = 0 := by
  unfold sign bit
  split_ifs <;> norm_num

theorem abs_eq {w : ℝ} (h : w ≠ 0) (hc : w = 1 ∨ w = -1 ∨ w = 0) : |w| = 1 := by
  rcases hc with rfl|rfl|rfl <;> simp_all

theorem submodular_one (a : E → α × α) (S T : Finset α) (e : E) :
    |sign a (S ∪ T) e| + |sign a (S ∩ T) e| ≤ |sign a S e| + |sign a T e| := by
  by_cases h₁ : (a e).1 ∈ S <;> by_cases h₂ : (a e).2 ∈ S <;>
    by_cases h₃ : (a e).1 ∈ T <;> by_cases h₄ : (a e).2 ∈ T <;>
    norm_num [sign,bit,h₁,h₂,h₃,h₄]

theorem submodular (a : E → α × α) (hk : ∀ e, 0 ≤ k e)
    (U : Finset E) (S T : Finset α) :
    capacity a k U (S ∪ T) + capacity a k U (S ∩ T) ≤
    capacity a k U S + capacity a k U T := by
  unfold capacity
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (submodular_one a S T e) (hk e)

theorem opposite (h : sign a S e = 1) (g : sign a T e = -1) :
    sign a (S ∪ T) e = 0 ∧ sign a (S ∩ T) e = 0 := by
  unfold sign bit at h g
  split_ifs at h g <;> simp_all [sign,bit] <;> norm_num at *

end
end QED.PowerCounting.Network
end
