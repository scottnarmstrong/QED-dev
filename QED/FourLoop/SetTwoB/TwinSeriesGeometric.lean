/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSeriesCosts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exchanging the photons gives a summable geometric bound in both indices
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

def ratio := √(1/2 : ℝ)
def fee := width * cap * (2*price)
def magnitude (T U : ℝ) := fee * √(size T) * √(size U)

theorem ratio_pos : 0 < ratio := by unfold ratio;positivity

theorem ratio_lt : ratio < 1 := by
  unfold ratio
  rw [sqrt_lt' (by norm_num)]
  norm_num

theorem ratio_sq : ratio^2 = 1/2 := sq_sqrt (by norm_num)

theorem fee_nn : 0 ≤ fee := by
  have := width_nn
  have := cap_pos
  have := price_pos
  unfold fee
  positivity

theorem magnitude_nn (T U : ℝ) : 0 ≤ magnitude T U := by
  have := fee_nn
  unfold magnitude
  positivity

theorem one_side (r : Range A B) (ht : 4 ≤ T) (hu : 4 ≤ U) (n m : ℕ) :
    |pair (delta A B T n) (delta A B U m)| ≤
      fee * size T * ((1/8)^n*4^m) := by
  have he := estimate (delta_valid r ht n) (delta_valid r hu m) (delta_small r ht n)
  have hp := width_nn
  have hc := cap_pos
  have hn := size_nn T
  refine he.trans ((mul_le_mul_of_nonneg_left (delta_cost r hu m) (by positivity)).trans_eq ?_)
  unfold fee
  ring

theorem product_cost (T U : ℝ) (n m : ℕ) :
    (fee * size T * ((1/8)^n*4^m)) * (fee * size U * ((1/8)^m*4^n)) =
    (magnitude T U * ratio^n * ratio^m)^2 := by
  rw [magnitude,mul_pow,mul_pow,mul_pow,mul_pow,sq_sqrt (size_nn T),sq_sqrt (size_nn U),
    ← pow_mul ratio n,← pow_mul ratio m,mul_comm n,mul_comm m,pow_mul,pow_mul,ratio_sq]
  have he (n : ℕ) : ((1:ℝ)/2)^n = (1/8)^n * 4^n := by rw [← mul_pow];norm_num
  rw [he,he m]
  ring

theorem geometric (r : Range A B) (ht : 4 ≤ T) (hu : 4 ≤ U) (n m : ℕ) :
    |pair (delta A B T n) (delta A B U m)| ≤ magnitude T U * ratio^n * ratio^m := by
  have hp := ratio_pos
  have hx := magnitude_nn T U
  have h₁ := one_side r ht hu n m
  have h₂ := one_side r hu ht m n
  rw [swap (delta_valid r hu m) (delta_valid r ht n)] at h₂
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq,← product_cost]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
end
end QED.ChainPilot.Twin.Line.Series
end
