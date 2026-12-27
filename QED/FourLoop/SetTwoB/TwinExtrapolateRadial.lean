/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinExtrapolatePole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A product rule for the logarithmic radial derivative
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line.Nodes.Taylor
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

open Form (atom)
open Share (one)
open Difference (Range)
variable {h : ℝ}

variable {f g : ℝ → ℝ} {d k u v w ε : ℝ}

def Scaled (s r : ℝ) (f : ℝ → ℝ) := HasDerivAt f (r*f s/s) s

theorem start (hs : 0 < s) (c : ℝ) :
    Scaled s 2 (fun t => t^2 * c) := by
  refine (((hasDerivAt_id' s).pow 2).mul_const c).congr_deriv ?_
  norm_num
  field_simp

theorem Scaled.step (hf : Scaled s d f) (hs : 0 < s)
    (hx : 0 < x) (hk : 0 ≤ k) (hh : 0 ≤ h) :
    Scaled s (d-s*pole x k h s) (fun t => f t * pole x k h t) := by
  unfold Scaled at *
  have hp := Share.one_deriv (show 0 < (1+k*h)*x by positivity) hs.le
  refine (hf.mul hp).congr_deriv ?_
  unfold pole
  field_simp
  ring

theorem radial (r : Range A B) (ht : 4 ≤ T) (hh : 0 ≤ h) (hs : 0 < s) :
    let F := product A B T h
    s * deriv F s = 2*F s -
      s*(F s * pole A 1 h s) - s*(F s * pole B 1 h s) -
      s*(F s * pole A 2 h s) - s*(F s * pole B 2 h s) -
      s*(F s * pole T (rate B T) h s) ∧ DifferentiableAt ℝ F s := by
  have h₀ := start hs ((B-A)^2)
  have h₁ := ((h₀.step hs r.pos zero_le_one hh).step hs r.upper zero_le_one hh)
  have h₂ : (0:ℝ) ≤ 2 := by norm_num
  have hu : 0 < T := by linarith
  have h₃ := (((h₁.step hs r.pos h₂ hh).step hs r.upper h₂ hh).step hs hu
    (rate_range B T).1 hh)
  change Scaled s (2 - s*pole A 1 h s - s*pole B 1 h s - s*pole A 2 h s -
    s*pole B 2 h s - s*pole T (rate B T) h s) (product A B T h) at h₃
  unfold Scaled at h₃
  refine ⟨?_,h₃.differentiableAt⟩
  rw [h₃.deriv,mul_div_cancel₀ _ hs.ne']
  ring
end
end QED.ChainPilot.Twin.Line.Nodes.Taylor
end
