/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinExtrapolateModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Dyadic evaluation of the third-order photon approximation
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

def step (n : ℕ) : ℝ := (1/2)^n/32
def stage (A B T : ℝ) (n : ℕ) := pack A B T (step n)

def delta (A B T : ℝ) : ℕ → Form
  | 0 => stage A B T 0
  | n+1 => (stage A B T (n+1)).sub (stage A B T n)

def price : ℝ := 26*32^2
def cap : ℝ := 3+10*toll
def size (T : ℝ) := 1/√T

theorem size_nn (T : ℝ) : 0 ≤ size T := by unfold size;positivity

theorem price_pos : 0 < price := by unfold price; positivity

theorem cap_pos : 0 < cap := by have := toll_pos;unfold cap;positivity

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_le (n : ℕ) : step n ≤ 1/32 :=
  div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)

theorem step_zero : Tendsto step atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall step_pos⟩
  change Tendsto (fun n : ℕ => ((1:ℝ)/2)^n/32) atTop (𝓝 0)
  simpa only [zero_div] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).div_const 32

theorem window (r : Range A B) (ht : 4 ≤ T) (n : ℕ) : Window A B T (step n) :=
  ⟨r,ht,step_pos n,step_le n⟩

theorem stage_valid (r : Range A B) (ht : 4 ≤ T) (n : ℕ) : (stage A B T n).valid :=
  (window r ht n).valid

theorem delta_valid (r : Range A B) (ht : 4 ≤ T) (n : ℕ) : (delta A B T n).valid := by
  cases n with
  | zero => exact stage_valid r ht 0
  | succ n => exact ⟨stage_valid r ht _,stage_valid r ht _⟩

theorem stage_cost (r : Range A B) (ht : 4 ≤ T) (n : ℕ) :
    (stage A B T n).cost ≤ price * 4^n := by
  refine (window r ht n).cost.trans_eq ?_
  rw [step,div_pow,← pow_mul,mul_comm n,pow_mul]
  norm_num [price,div_eq_mul_inv,← inv_pow]
  ring
end
end QED.ChainPilot.Twin.Line.Series
end
