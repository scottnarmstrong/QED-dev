/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSeriesBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Costs and errors at each resolution, independent of the five pole locations
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line.Series
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

open Difference (Range)
open Nodes (Step Panel approx)
open Nodes.Taylor (Window Model pack toll toll_pos exists_model)
variable {n m k : ℕ} {D E : Form}

theorem stage_error (r : Range A B) (ht : 4 ≤ T) (d : Model A B T R) (n : ℕ) :
    Small (toll * (1/8)^n * size T) ((stage A B T n).line - R) := by
  refine ((window r ht n).small d).weaken ?_
  apply mul_le_mul_of_nonneg_right _ (size_nn T)
  apply mul_le_mul_of_nonneg_left _ toll_pos.le
  rw [step,div_pow,← pow_mul,mul_comm n,pow_mul,show ((1/2:ℝ)^3) = 1/8 by norm_num]
  exact div_le_self (by positivity) (by norm_num)

theorem delta_cost (r : Range A B) (ht : 4 ≤ T) (n : ℕ) :
    (delta A B T n).cost ≤ (2*price)*4^n := by
  have hp := price_pos
  cases n with
  | zero =>
    rw [delta]
    exact (stage_cost r ht 0).trans (by norm_num;linarith)
  | succ n =>
    rw [delta,Form.cost_sub]
    refine (add_le_add (stage_cost r ht _) (stage_cost r ht _)).trans ?_
    rw [pow_succ]
    nlinarith [mul_pos hp (show (0:ℝ) < 4^n by positivity)]

theorem delta_small (r : Range A B) (ht : 4 ≤ T) (n : ℕ) :
    Small (cap*(1/8)^n*size T) (delta A B T n).line := by
  obtain ⟨R,d⟩ := exists_model r ht
  have hs := stage_error r ht d
  have h (n : ℕ) := (Form.regular (stage_valid r ht n)).sub d.toRegular
  have hc := toll_pos
  cases n with
  | zero =>
    rw [delta,← sub_add_cancel (stage A B T 0).line R]
    refine ((hs 0).add d.size (h _) d.toRegular).weaken ?_
    rw [pow_zero,mul_one,mul_one,show 1/√T = size T from rfl,← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold cap;linarith) (size_nn T)
  | succ n =>
    rw [delta,Form.line_sub,← sub_sub_sub_cancel_right (stage A B T _).line
      (stage A B T n).line R]
    refine ((hs _).sub (hs n) (h _) (h n)).weaken ?_
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (size_nn T)
    unfold cap
    rw [pow_succ]
    have h₀ : (0:ℝ) < (1/8)^n := by positivity
    nlinarith [mul_pos hc h₀]
end
end QED.ChainPilot.Twin.Line.Series
end
