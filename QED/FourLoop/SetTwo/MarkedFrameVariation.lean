/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFrameBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The regulator difference contributes both photon parameters
-/

@[expose] public section

open MeasureTheory Filter Topology Set QED.WickModel
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Cubic (ladder_site self_site corner_site)
open QED.ChainProof.SetCUnitM QED.ChainProof.SetCRegDisp
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.TwoLoop
open QED.TwoLoop.UnitLGraphTrace QED.TwoLoop.UnitLGraphReduce
open QED.Integration.ChengWu
open scoped Real
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
noncomputable section
variable {P : Params} {C A B W H E v a b s t r u x y z : ℝ}
variable {R S : ℝ → ℝ} {f g : ℂ → ℂ}
variable {n : ℕ}

theorem Geometry.bound (h : Geometry E W H a b v) (hr : Curve C R)
    (A B : ℝ) :
    |span A B E W H a b R| ≤
      C * (b-a) * ((|A|/v^4 + |B|/v^3)*W*H) := by
  let s := (E+a*H)/W
  let t := (E+b*H)/W
  have hst : s ≤ t := h.rise
  have hd : |deriv R s - deriv R t| ≤ C*W^4/v^4 * (t-s) :=
    (hr.slope_diff h.start hst).trans
      (mul_le_mul_of_nonneg_right (h.scale 4 hr.nonneg) (sub_nonneg.mpr hst))
  have hv : |R s - R t| ≤ C*W^3/v^3 * (t-s) :=
    (hr.diff h.start hst).trans
      (mul_le_mul_of_nonneg_right (h.scale 3 hr.nonneg) (sub_nonneg.mpr hst))
  have hw := h.first
  have ht : t - s = (b-a)*H/W := by unfold s t;ring
  rw [show span A B E W H a b R =
      -(A/W^2)*(deriv R s-deriv R t) + B/W*(R s - R t) by
    simp only [span,node,s,t];ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_div,abs_div,abs_of_pos hw,abs_of_pos (sq_pos_of_pos hw)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hd (by positivity))
    (mul_le_mul_of_nonneg_left hv (by positivity))).trans_eq ?_
  rw [ht]
  have := h.pos
  field_simp
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end
