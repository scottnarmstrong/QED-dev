/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UniformSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A uniform modulus for the quadratic Pauli quotient on a disk
-/

@[expose] public section
open MeasureTheory Filter Topology Complex Metric
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform
noncomputable section
variable {G : ℂ → ℂ} {r c : ℝ} {z : ℂ}
variable {X : Type} {A : X → Prop} {F : ℝ → X → ℂ}

def quad (G : ℂ → ℂ) (z : ℂ) :=
  (dslope (dslope G 0) 0 z + dslope (dslope G 0) 0 (-z)) / 2

theorem quad_eq (h₀ : G 0 = 0) (hz : z ≠ 0) :
    quad G z = (G z + G (-z))/(2*z^2) := by
  simp only [quad,dslope_of_ne _ hz,dslope_of_ne _ (neg_ne_zero.mpr hz),
    _root_.slope_def_field,h₀,sub_zero]
  field_simp
  ring

theorem quad_diff (hr : 0 < r) (h : DifferentiableOn ℂ G (ball 0 r)) :
    DifferentiableOn ℂ (quad G) (ball 0 r) := by
  have hd : DifferentiableOn ℂ (dslope (dslope G 0) 0) (ball 0 r) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ hr)).mpr
      ((Complex.differentiableOn_dslope (ball_mem_nhds _ hr)).mpr h)
  exact (hd.add (hd.comp differentiableOn_id.neg (fun x hx => by simpa [mem_ball] using hx))).div_const _

theorem quad_bound (hr : 0 < r) (h₀ : G 0 = 0)
    (h : ∀ z ∈ ball (0:ℂ) r, DifferentiableAt ℂ G z ∧ ‖G z‖ ≤ c)
    (hz : z ∈ ball (0:ℂ) r) (hn : z ≠ 0) : ‖quad G z‖ ≤ c/r^2 := by
  have hp := norm_pos_iff.mpr hn
  rw [quad_eq h₀ hn,norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
  calc
    _ ≤ (2*c) * (‖z‖/r)^2 / (2 * ‖z‖^2) :=
      div_le_div_of_nonneg_right (symmetric hr h₀ h hz) (by positivity)
    _ = _ := by field_simp

theorem quad_near (hr : 0 < r) (h₀ : G 0 = 0)
    (h : ∀ z ∈ ball (0:ℂ) r, DifferentiableAt ℂ G z ∧ ‖G z‖ ≤ c)
    (hz : z ∈ ball (0:ℂ) r) : dist (quad G z) (quad G 0) ≤ (2*(c/r^2))/r*‖z‖ := by
  have hd := quad_diff hr (fun z hz => (h z hz).1.differentiableWithinAt)
  have hc : ‖quad G 0‖ ≤ c/r^2 := by
    refine le_of_tendsto (hd.continuousOn.continuousAt
      (ball_mem_nhds _ hr) |>.norm |>.tendsto |>.mono_left
      (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))) ?_
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds _ hr)] with w hw hw'
    exact quad_bound hr h₀ h hw' hw
  rw [← dist_zero_right z]
  refine Complex.dist_le_div_mul_dist_of_mapsTo_ball hd ?_ hz
  intro w hw
  rw [mem_closedBall,two_mul,dist_eq_norm_sub]
  refine (norm_sub_le _ _).trans (add_le_add ?_ hc)
  by_cases hn : w = 0
  · rwa [hn]
  exact quad_bound hr h₀ h hw hn
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform
end
