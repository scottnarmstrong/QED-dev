/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinMomentsPanel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A scale-sensitive bound for both orientations of the physical integrand
-/

@[expose] public section
open Real MeasureTheory Filter Topology Set
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Trim
noncomputable section
open QED.ChainPilot.Same (PV)
open QED.ChainPilot.Same.Folded
open QED.ChainPilot.Same.Spectral (fourth fourth_pos fourth_nn fourth_sq)
open QFT.Corner (J μ square inside both one_has)
variable {a b c d u v L : ℝ}

open Line (width width_nn)
open Moments (clip)
open QFT.Corner (Has)
variable {z : ℝ × ℝ} {x y t : ℝ}

def main := test (profile 1) (profile 1) kernel
def cost : ℝ := 4*width/9

theorem cost_nn : 0 ≤ cost := by
  have := width_nn
  unfold cost
  positivity

theorem profile_le (hu : u ∈ J) : |profile 1 u| ≤ 1/3 := by
  rw [abs_of_pos (positive hu)]
  have hv := (speed_range zero_le_one u).1
  rw [profile,slow]
  nlinarith [mul_nonneg (sq_nonneg (speed 1 u - 1))
    (show 0 ≤ speed 1 u + 2 by linarith)]

theorem orient (hu : u ∈ J) (hv : v ∈ J) :
    |main (u,v)| ≤ cost * (u/v) := by
  have hp := hu.1
  have hq := hv.1
  have hw := width_nn
  have hm := Line.limit_le (supported hu) (mass_pos hv)
  have he : √(mass u) = 2/u^2 := by
    rw [mass,Real.sqrt_div (by norm_num),Line.root_four,show u^4=(u^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  rw [he] at hm
  change |profile 1 u * profile 1 v * (8 * Line.limit (mass u) (mass v) / (u*v))| ≤ _
  rw [abs_mul,abs_mul,abs_div,abs_mul,abs_of_pos (mul_pos hp hq),
    abs_of_pos (show (0:ℝ)<8 by norm_num)]
  refine (mul_le_mul (mul_le_mul (profile_le hu) (profile_le hv) (abs_nonneg _) (by norm_num))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (by positivity))
    (by positivity) (by norm_num)).trans_eq ?_
  unfold cost
  field_simp
  ring

theorem flip (hu : u ∈ J) (hv : v ∈ J) : main (u,v) = main (v,u) := by
  simp only [main,test,kernel,Line.limit_swap (mass_pos hu) (mass_pos hv),mul_comm u v,
    mul_comm (profile 1 u) (profile 1 v)]

theorem flat (hu : u ∈ J) (hv : v ∈ J) : |main (u,v)| ≤ cost := by
  rcases le_total u v with h|h
  · exact (orient hu hv).trans (mul_le_of_le_one_right cost_nn ((div_le_one hv.1).mpr h))
  rw [flip hu hv]
  exact (orient hv hu).trans (mul_le_of_le_one_right cost_nn ((div_le_one hu.1).mpr h))
end
end QED.ChainPilot.Twin.Trim
end
