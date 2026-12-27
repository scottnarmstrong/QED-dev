/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinTrimBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A separable bound on either end strip with its exact integral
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

def flag (t : ℝ) := clip 0 t (fun _ => 1)
def guard (t x : ℝ) := flag t x + t * clip t 1 (fun y => y⁻¹) x
def fee (t : ℝ) := cost * (t * (t + t * log (1/t)))

theorem flag_has (ht : t ∈ J) : Has μ (flag t) t := by
  simpa only [flag,sub_zero] using Moments.length le_rfl ht.1.le ht.2.le

theorem guard_has (ht : t ∈ J) : Has μ (guard t) (t+t*log (1/t)) :=
  (flag_has ht).add ((Moments.reciprocal ht.1 ht.2.le le_rfl).mul t)

def edge (t u v : ℝ) := cost * (flag t u * guard t v)

theorem edge_has (ht : t ∈ J) : Has square (fun z => edge t z.1 z.2) (fee t) :=
  ((flag_has ht).prod (guard_has ht)).mul cost

theorem edges (ht : t ∈ J) :
    Has square (fun z => edge t z.1 z.2 + edge t z.2 z.1) (2*fee t) := by
  have hh : Has square (fun z => edge t z.2 z.1) (fee t) := by
    apply (((guard_has ht).prod (flag_has ht)).mul cost).eq
    · intro x
      rw [edge,mul_comm (guard t x.1)]
    rw [fee,mul_comm _ t]
  rw [two_mul]
  exact (edge_has ht).add hh

theorem flag_val (hu : u ∈ J) (t : ℝ) : flag t u = if u ≤ t then 1 else 0 := by
  simp [flag,clip,Set.indicator,hu.1]

theorem guard_val (hu : u ∈ J) (t : ℝ) : guard t u = if u ≤ t then 1 else t/u := by
  rw [guard,flag_val hu]
  rcases le_or_gt u t with h|h
  · simp [h,clip,Set.indicator,h.not_gt]
  simp [h.not_ge,clip,Set.indicator,h,hu.2.le,div_eq_mul_inv]

theorem edge_nn (ht : t ∈ J) (hu : u ∈ J) (hv : v ∈ J) :
    0 ≤ edge t u v := by
  have := cost_nn
  have := ht.1
  have := hv.1
  rw [edge,flag_val hu,guard_val hv]
  split_ifs <;> positivity

theorem cover (hu : u ∈ J) (hv : v ∈ J) (h : u ≤ t) : |main (u,v)| ≤ edge t u v := by
  rw [edge,flag_val hu,ite_eq_left h,one_mul,guard_val hv]
  split
  · rw [mul_one]
    exact flat hu hv
  exact (orient hu hv).trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hv.1.le)
    cost_nn)
end
end QED.ChainPilot.Twin.Trim
end
