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
# Continuity at a fixed finite expression in the opposite photon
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

theorem transfer (r : Range A B) (ht : 4 ≤ T) (d : Model A B T R) (he : E.valid)
    (n : ℕ) :
    |pair (stage A B T n) E - value R E| ≤ width * (toll*(1/8)^n*size T) * E.cost := by
  have hs := Form.regular (stage_valid r ht n)
  have hm : value ((stage A B T n).line-R) E = pair (stage A B T n) E - value R E :=
    (value_map he).minus hs d.toRegular
  rw [← hm]
  exact value_bound he (hs.sub d.toRegular) (stage_error r ht d _)

theorem fixed (r : Range A B) (ht : 4 ≤ T) (d : Model A B T R) (he : E.valid) :
    Tendsto (fun n => pair (stage A B T n) E) atTop (𝓝 (value R E)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) (.of_forall (transfer r ht d he)) ?_
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)
  simpa only [mul_zero,zero_mul] using
    ((((hz.const_mul toll).mul_const (size T)).const_mul width).mul_const E.cost)

theorem both (r : Range A B) (ht : 4 ≤ T) (hu : 4 ≤ U) (d : Model A B T R) (n : ℕ) :
    |pair (stage A B T n) (stage A B U n) - value R (stage A B U n)| ≤
      (width*toll*price*size T)*(1/2)^n := by
  have := width_nn
  have := toll_pos
  have := size_nn T
  refine (transfer r ht d (stage_valid r hu n) n).trans
    ((mul_le_mul_of_nonneg_left (stage_cost r hu n) (by positivity)).trans_eq ?_)
  rw [show ((1:ℝ)/2)^n = (1/8)^n*4^n by rw [← mul_pow];norm_num]
  ring

theorem tends (r : Range A B) (ht : 4 ≤ T) (hu : 4 ≤ U) (d : Model A B T R)
    (hv : Tendsto (fun n => value R (stage A B U n)) atTop (𝓝 K)) :
    Tendsto (fun n => pair (stage A B T n) (stage A B U n)) atTop (𝓝 K) := by
  have hz : Tendsto (fun n => pair (stage A B T n) (stage A B U n) -
      value R (stage A B U n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) (.of_forall (both r ht hu d)) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (width*toll*price*size T)
  simpa only [sub_add_cancel,zero_add] using hz.add hv
end
end QED.ChainPilot.Twin.Line.Series
end
