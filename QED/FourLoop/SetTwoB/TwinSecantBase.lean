/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSeriesSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Right secants at coalescing spectral masses
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line.Contacts
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

open Ward.Host
open Nodes (Step Panel Gaps End triple left right center rate approx)
open Difference (Range recover recover_bend)
variable {h k l u v : ℝ}

def Smooth (H : ℝ → ℝ) (x : ℝ) := HasDerivWithinAt H (Probe.right H x) (Ioi x) x

theorem smooth (hd : HasDerivWithinAt H c (Ioi x) x) : Smooth H x := by
  rw [Smooth,Probe.right,hd.derivWithin (uniqueDiffWithinAt_Ioi x)]
  exact hd

def shift (x k h : ℝ) := (1+k*h)*x

theorem shift_eq (x k h : ℝ) : shift x k h - x = k*(h*x) := by unfold shift;ring

theorem shift_diff (x k l h : ℝ) : shift x k h - shift x l h = (k-l)*(h*x) := by
  unfold shift
  ring

theorem shift_lim (x k : ℝ) : Tendsto (shift x k) (𝓝[>] 0) (𝓝 x) := by
  have ht : Tendsto (fun h : ℝ => (1+k*h)*x) (𝓝[>] 0) (𝓝 ((1+k*0)*x)) :=
    (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul k).const_add 1).mul_const x
  change Tendsto (fun h : ℝ => (1+k*h)*x) _ _
  simpa only [mul_zero,add_zero,one_mul] using ht

theorem shift_right (hx : 0 < x) (hk : 0 < k) : Tendsto (shift x k) (𝓝[>] 0) (𝓝[>] x) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨shift_lim _ _,?_⟩
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact sub_pos.mp ((shift_eq x k h).symm ▸ (show 0 < k*(h*x) by positivity))

theorem Smooth.value (hd : Smooth H x) (hx : 0 < x) (hk : 0 ≤ k) :
    Tendsto (fun h => H (shift x k h)) (𝓝[>] 0) (𝓝 (H x)) := by
  rcases hk.eq_or_lt with rfl|hk
  · simp only [shift,zero_mul,add_zero,one_mul]
    exact tendsto_const_nhds
  exact (HasDerivWithinAt.continuousWithinAt hd).tendsto.comp (shift_right hx hk)

theorem Smooth.slope (hd : Smooth H x) :
    Tendsto (Probe.slope H x) (𝓝[>] x) (𝓝 (Probe.right H x)) := by
  rw [Smooth,hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Ioi x from lt_irrefl x),
    slope_fun_def_field] at hd
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
  exact (ite_eq_right hy.ne').symm

theorem Smooth.bend (hd : Smooth (Probe.slope H x) x) :
    Tendsto (Probe.bend H x) (𝓝[>] x) (𝓝 (Probe.bend H x x)) := by
  have he : Probe.bend H x x = -Probe.right (Probe.slope H x) x := by
    rw [Probe.bend,Probe.slope,ite_eq_left rfl]
  rw [he]
  exact hd.slope.neg
end
end QED.ChainPilot.Twin.Line.Contacts
end
