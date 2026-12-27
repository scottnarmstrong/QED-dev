/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinFinalLimit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A positive recurrence for primitives of the one-bubble weight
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

def part : ℕ → ℝ → ℝ
  | 0, z => z^3/3
  | k+1, z => (z^3 * (1-z^2)^(k+1) + 2*(k+1:ℝ)*part k z) / (3+2*(k+1:ℝ))

theorem part_step (z : ℝ) (k : ℕ) :
    (3*z^2*(1-z^2)^(k+1)+z^3*((k+1:ℝ)*(1-z^2)^k*(-(2*z)))+
      2*(k+1:ℝ)*(z^2*(1-z^2)^k))/(3+2*(k+1:ℝ)) = z^2*(1-z^2)^(k+1) := by
  have h : 0 < 3+2*(k+1:ℝ) := by positivity
  rw [div_eq_iff h.ne',pow_succ (1-z^2) k]
  ring

theorem part_deriv (k : ℕ) (z : ℝ) : HasDerivAt (part k) (z^2*(1-z^2)^k) z := by
  have hc : HasDerivAt (fun z : ℝ => z^3) (3*z^2) z := by
    simpa using hasDerivAt_pow 3 z
  induction k with
  | zero =>
    have h := hc.div_const 3
    rw [mul_div_cancel_left₀ _ (by norm_num : (3:ℝ) ≠ 0)] at h
    rw [pow_zero,mul_one]
    exact h
  | succ k ih =>
    have hb : HasDerivAt (fun z : ℝ => 1-z^2) (-(2*z)) z := by
      simpa using (hasDerivAt_pow 2 z).const_sub 1
    have hf := hb.pow (k+1)
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] at hf
    rw [← part_step]
    exact ((hc.mul hf).add (ih.const_mul (2*(k+1:ℝ)))).div_const _

def primitive (k : ℕ) (z : ℝ) := (2*part k z + part (k+1) z)/12

theorem slope (k : ℕ) (z : ℝ) :
    HasDerivAt (primitive k) (z^2*(3-z^2)*(1-z^2)^k/12) z := by
  have h := (((part_deriv k z).const_mul 2).add (part_deriv (k+1) z)).div_const 12
  rw [show z^2*(3-z^2)*(1-z^2)^k/12 =
      (2*(z^2*(1-z^2)^k)+z^2*(1-z^2)^(k+1))/12 by rw [pow_succ];ring]
  exact h
end
end QED.ChainPilot.Twin.Moments
end
