/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinMomentsMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Every positive-degree spectral moment on every panel
-/

@[expose] public section
open Real MeasureTheory Filter Topology Set
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Moments
noncomputable section
open QED.ChainPilot.Same (PV)
open QED.ChainPilot.Same.Folded
open QED.ChainPilot.Same.Spectral (fourth fourth_pos fourth_nn fourth_sq)
open QFT.Corner (J μ square inside both one_has)
variable {a b c d u v L : ℝ}

variable {x y z : ℝ} {n k : ℕ}

theorem panel (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (k : ℕ) :
    ∫ x in a..b, profile 1 x * x^(4*k+3) =
      primitive k (speed 1 a) - primitive k (speed 1 b) := by
  have hd : ∀ x ∈ Ioo a b, HasDerivAt (right k) (term k x) x := fun _ hx =>
    change ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩ k
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (right_cont k).continuousOn
    hd ((term_cont k).intervalIntegrable _ _)
  rw [show primitive k (speed 1 a) - primitive k (speed 1 b) = right k b - right k a by
    unfold right;ring]
  exact h

theorem first : ∫ x in (0:ℝ)..1, profile 1 x * x^3 = 1/15 := by
  have h := panel le_rfl zero_le_one le_rfl 0
  norm_num [primitive,part,speed] at h
  exact h

theorem last : ∫ x in (√(4/5):ℝ)..1, profile 1 x * x^3 = 261/15625 := by
  have h₀ : 0 ≤ √((4:ℝ)/5) := sqrt_nonneg _
  have h₁ : √((4:ℝ)/5) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
  have he : speed 1 (√((4:ℝ)/5)) = 3/5 := by
    rw [speed,one_mul,show √((4:ℝ)/5)^4 = (√((4:ℝ)/5)^2)^2 by ring,
      sq_sqrt (by norm_num : 0 ≤ (4:ℝ)/5),show 1-((4:ℝ)/5)^2=(3/5)^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3/5)]
  have h := panel h₀ h₁ le_rfl 0
  rw [he] at h
  norm_num [primitive,part,speed] at h ⊢
  exact h
end
end QED.ChainPilot.Twin.Moments
end
