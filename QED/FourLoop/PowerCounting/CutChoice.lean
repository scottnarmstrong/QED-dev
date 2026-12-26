/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.CutBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous selection on one edge and the residual problem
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
variable [Fintype α]

def choose (a : E → α × α) (s : α → ℝ) (k : E → ℝ) (U : Finset E) (e : E) :=
  Finset.univ.sup' Finset.univ_nonempty (lower a s k U e)

theorem choose_cont [TopologicalSpace X] {b : X → α → ℝ} {w : X → E → ℝ}
    (a : E → α × α) (U : Finset E) (e : E)
    (hb : ∀ v, Continuous (fun x => b x v)) (hw : ∀ i, Continuous (fun x => w x i)) :
    Continuous (fun x => choose a (b x) (w x) U e) := by
  apply Continuous.finset_sup'_apply (f:=fun S x => lower a (b x) (w x) U e S)
  intro S _
  by_cases hs : sign a S e = 1
  · simp only [lower,hs,ite_true,need,capacity]
    exact (continuous_finsetSum _ fun v _ => hb v).sub
      (continuous_finsetSum _ fun i _ => continuous_const.mul (hw i))
  · simp only [lower,ite_eq_right hs]
    exact (hw e).neg

def remainder (a : E → α × α) (s : α → ℝ) (k : E → ℝ)
    (U : Finset E) (e : E) (v : α) :=
  s v - sign a {v} e * choose a s k U e

theorem payment (a : E → α × α) (s : α → ℝ) (k : E → ℝ) (U : Finset E) (e : E)
    (S : Finset α) :
    ∑ v ∈ S, remainder a s k U e v = (∑ v ∈ S, s v) - sign a S e * choose a s k U e := by
  simp only [remainder,Finset.sum_sub_distrib,← Finset.sum_mul,boundary]

variable [DecidableEq E]

theorem fits (he : e ∉ U) (hf : feasible a s k (insert e U))
    (hk : ∀ i, 0 ≤ k i) : |choose a s k U e| ≤ k e := by
  apply abs_le.mpr
  refine ⟨?_,Finset.sup'_le _ _ fun S _ => lower_le he hf hk S⟩
  refine le_trans ?_ (Finset.le_sup' (lower a s k U e) (Finset.mem_univ ∅))
  simp [lower,sign,bit]

theorem after (he : e ∉ U) (hf : feasible a s k (insert e U))
    (hk : ∀ i, 0 ≤ k i) : feasible a (remainder a s k U e) k U := by
  intro S
  rw [payment,sub_le_comm]
  change need a s k U S ≤ _
  rcases cases_sign a S e with h|h|h
  · rw [h,one_mul]
    simpa only [lower,h,ite_true] using! (Finset.le_sup' (lower a s k U e) (Finset.mem_univ S))
  · rw [h,neg_one_mul,← neg_le_neg_iff,neg_neg]
    exact Finset.sup'_le _ _ (fun T _ => compatible he hf hk h T)
  · simpa [h] using allowance he hf S

end
end QED.PowerCounting.Network
end
