/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSeriesGeometric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A quantitative geometric tail at every positive accuracy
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

structure Geometric (C : ℝ) (f : ℕ → ℝ) : Prop where
  start : |f 0| ≤ C
  step : ∀ n, |f (n+1) - f n| ≤ C*ratio^(n+1)

variable {f : ℕ → ℝ}

theorem Geometric.nn (h : Geometric C f) : 0 ≤ C := (abs_nonneg _).trans h.start

theorem portion (hc : 0 ≤ C) (n : ℕ) :
    C * ratio^n ≤ 4*C*(ratio^n-ratio^(n+1)) := by
  have hr : ratio ≤ 3/4 := by
    rw [← sq_le_sq₀ ratio_pos.le (by norm_num),ratio_sq]
    norm_num
  have := ratio_pos
  have he := mul_le_mul_of_nonneg_left hr (show 0 ≤ C * ratio^n by positivity)
  rw [pow_succ]
  linarith

theorem Geometric.partial (h : Geometric C f) (n : ℕ) :
    |f n| ≤ 4*C*(1-ratio^(n+1)) := by
  induction n with
  | zero => exact h.start.trans (by simpa only [pow_zero,mul_one] using portion h.nn 0)
  | succ n ih =>
    have he := (abs_add_le (f (n+1)-f n) (f n)).trans (add_le_add (h.step n) ih)
    rw [sub_add_cancel] at he
    exact he.trans (by linarith [portion h.nn (n+1)])

theorem Geometric.bound (h : Geometric C f) (n : ℕ) :
    |f n| ≤ 4*C := by
  have := ratio_pos
  have := h.nn
  exact (h.partial n).trans (mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (by positivity)))

theorem Geometric.tail (h : Geometric C f) (hm : n ≤ m) :
    |f m - f n| ≤ 4*C*(ratio^(n+1)-ratio^(m+1)) := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    exact (abs_sub_le _ (f m) _).trans ((add_le_add (h.step m) ih).trans
      (by linarith [portion h.nn (m+1)]))

theorem Geometric.limit (h : Geometric C f) (hf : Tendsto f atTop (𝓝 K)) (n : ℕ) :
    |K - f n| ≤ 4*C*ratio^(n+1) := by
  have := ratio_pos
  have := h.nn
  refine le_of_tendsto (hf.sub_const (f n)).abs ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (h.tail hm).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
    (by positivity))
end
end QED.ChainPilot.Twin.Line.Series
end
