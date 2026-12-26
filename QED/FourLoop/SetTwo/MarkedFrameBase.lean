/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLineCredits
public import QED.FourLoop.SetOne.CubicCornerMove
public import QED.FourLoop.SetOne.CubicSelfMove
public import QED.FourLoop.SetOne.CubicLadderMove
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The common derivative and value pair on a normalized simplex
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

def node (A B E W H a : ℝ) (R : ℝ → ℝ) :=
  let s := (E+a*H)/W
  (-(A/W^2))*deriv R s + B/W*R s

def span (A B E W H a b : ℝ) (R : ℝ → ℝ) :=
  node A B E W H a R - node A B E W H b R

structure Geometry (E W H a b v : ℝ) : Prop where
  nonneg : 0 ≤ E
  first : 0 < W
  second : 0 < H
  photon : 0 < a
  order : a ≤ b
  pos : 0 < v
  lower : v ≤ E+a*H+W

theorem Geometry.start (h : Geometry E W H a b v) : 0 < (E+a*H)/W :=
  div_pos (add_pos_of_nonneg_of_pos h.nonneg (mul_pos h.photon h.second)) h.first

theorem Geometry.rise (h : Geometry E W H a b v) : (E+a*H)/W ≤ (E+b*H)/W :=
  div_le_div_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_right h.order h.second.le) _) h.first.le

theorem Geometry.scale (h : Geometry E W H a b v) (n : ℕ) (hc : 0 ≤ C) :
    C / (1+(E+a*H)/W)^n ≤ C * W^n / v^n := by
  have hw := h.first
  have hv := h.pos
  have he : v/W ≤ 1+(E+a*H)/W := by
    rw [← div_self hw.ne',← add_div]
    exact div_le_div_of_nonneg_right ((add_comm W _).symm ▸ h.lower) hw.le
  calc
    _ ≤ C / (v/W)^n := div_le_div_of_nonneg_left hc (by positivity)
      (pow_le_pow_left₀ (by positivity) he n)
    _ = _ := by rw [div_pow,div_div_eq_mul_div]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end
