/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.CutSigns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The lower and upper bounds on one edge are compatible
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
variable [DecidableEq E]

def feasible (a : E → α × α) (s : α → ℝ) (k : E → ℝ) (U : Finset E) :=
  ∀ S : Finset α, ∑ v ∈ S, s v ≤ capacity a k U S

def need (a : E → α × α) (s : α → ℝ) (k : E → ℝ) (U : Finset E) (S : Finset α) :=
  (∑ v ∈ S, s v) - capacity a k U S

theorem allowance (he : e ∉ U) (hf : feasible a s k (insert e U)) (S : Finset α) :
    need a s k U S ≤ |sign a S e| * k e := by
  have h := hf S
  unfold need
  unfold capacity at *
  rw [Finset.sum_insert he] at h
  exact sub_le_iff_le_add.mpr h

theorem joint (he : e ∉ U) (hf : feasible a s k (insert e U))
    (hk : ∀ i, 0 ≤ k i) (hs : sign a S e = 1) (ht : sign a T e = -1) :
    need a s k U S ≤ -need a s k U T := by
  obtain ⟨hu,hi⟩ := opposite hs ht
  have h₁ := allowance he hf (S ∪ T)
  have h₂ := allowance he hf (S ∩ T)
  rw [hu,abs_zero,zero_mul] at h₁
  rw [hi,abs_zero,zero_mul] at h₂
  unfold need at *
  linarith only [submodular a hk U S T,Finset.sum_union_inter (f:=s) (s₁:=S) (s₂:=T),h₁,h₂]

def lower (a : E → α × α) (s : α → ℝ) (k : E → ℝ)
    (U : Finset E) (e : E) (S : Finset α) :=
  if sign a S e = 1 then need a s k U S else -k e

theorem lower_le (he : e ∉ U) (hf : feasible a s k (insert e U))
    (hk : ∀ i, 0 ≤ k i) (S : Finset α) :
    lower a s k U e S ≤ k e := by
  unfold lower
  split
  next h => simpa [h] using allowance he hf S
  next => exact neg_le_self (hk e)

theorem compatible (he : e ∉ U) (hf : feasible a s k (insert e U))
    (hk : ∀ i, 0 ≤ k i) (ht : sign a T e = -1) (S : Finset α) :
    lower a s k U e S ≤ -need a s k U T := by
  unfold lower
  split
  next h => exact joint he hf hk h ht
  next => exact neg_le_neg (by simpa [ht] using allowance he hf T)

end
end QED.PowerCounting.Network
end
