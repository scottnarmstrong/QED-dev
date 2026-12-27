/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSeriesPassage
public import QED.FourLoop.SetTwoB.TwinSeriesTail
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Pass one slot to its true line and keep the geometric bound in the other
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

theorem first (r : Range A B) (ht : 4 ≤ T) (hu : 4 ≤ U) (m : ℕ) :
    Geometric (magnitude T U * ratio^m)
      (fun n => pair (stage A B T n) (delta A B U m)) := by
  constructor
  · simpa only [delta,pow_zero,mul_one] using geometric r ht hu 0 m
  intro n
  have h := geometric r ht hu (n+1) m
  rw [delta,sub_left (stage_valid r ht _) (stage_valid r ht _) (delta_valid r hu _),
    mul_right_comm] at h
  exact h

theorem through (r : Range A B) (ht : 4 ≤ T) (hu : 4 ≤ U) (d : Model A B T R) (m : ℕ) :
    |value R (delta A B U m)| ≤ (4*magnitude T U)*ratio^m := by
  rw [mul_assoc]
  exact le_of_tendsto (fixed r ht d (delta_valid r hu m)).abs
    (.of_forall (first r ht hu m).bound)

theorem second (r : Range A B) (ht : 4 ≤ T) (hu : 4 ≤ U) (d : Model A B T R) :
    Geometric (4*magnitude T U) (fun n => value R (stage A B U n)) := by
  constructor
  · simpa only [delta,pow_zero,mul_one] using through r ht hu d 0
  intro n
  rw [← value_sub]
  exact through r ht hu d (n+1)

theorem bound (r : Range A B) (ht : 4 ≤ T) (hu : 4 ≤ U) (d : Model A B T R)
    (hv : Tendsto (fun n => value R (stage A B U n)) atTop (𝓝 K)) :
    |K| ≤ 16*magnitude T U := by
  have he := le_of_tendsto hv.abs (.of_forall (second r ht hu d).bound)
  exact he.trans_eq (by ring)

def error (T U : ℝ) (n : ℕ) :=
  16*magnitude T U*ratio^(n+1) + width*toll*price*size T*(1/2)^n

theorem separating (r : Range A B) (ht : 4 ≤ T) (hu : 4 ≤ U) (d : Model A B T R)
    (hv : Tendsto (fun n => value R (stage A B U n)) atTop (𝓝 K)) (n : ℕ) :
    |K - pair (stage A B T n) (stage A B U n)| ≤ error T U n := by
  refine (abs_sub_le _ (value R (stage A B U n)) _).trans ?_
  rw [abs_sub_comm (value R _)]
  exact (add_le_add ((second r ht hu d).limit hv n) (both r ht hu d n)).trans_eq
    (by unfold error;ring)

theorem error_zero (T U : ℝ) : Tendsto (error T U) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one ratio_pos.le ratio_lt
  have hu := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  unfold error
  simp only [pow_succ]
  simpa only [mul_zero,zero_mul,add_zero] using
    (((ht.mul_const ratio).const_mul (16*magnitude T U)).add
      (hu.const_mul (width*toll*price*size T)))
end
end QED.ChainPilot.Twin.Line.Series
end
