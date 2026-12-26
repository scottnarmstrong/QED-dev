/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFrameVariation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Recover separate coefficient bounds by evaluating the trace twice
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

open QED.TwoLoop.UnitSCReduce
variable {D K : ℝ}

def Trace (A B K : ℝ) : Prop := ∀ d : ℝ, 1 ≤ d → |6*A/d^4 + 2*B/d^3| ≤ K

theorem Trace.bounds (h : Trace A B K) : |A| ≤ 3*K ∧ |B| ≤ 9*K := by
  have h₁ := abs_le.mp (h 1 le_rfl)
  have h₂ := abs_le.mp (h 2 (by norm_num))
  norm_num at h₁ h₂
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith

def price (v a b C : ℝ) := C * (b-a) * (3/v^4 + 9/v^3)

theorem Trace.major (h : Trace A B K) (hg : Geometry E W H a b v)
    (hr : Curve C R) (hD : 0 ≤ D) :
    |D * span A B E W H a b R| ≤ price v a b C * (D * (W*H)*K) := by
  rw [abs_mul,abs_of_nonneg hD]
  have hv := hg.pos
  have h' : |A|/v^4 + |B|/v^3 ≤ 3*K/v^4 + 9*K/v^3 :=
    add_le_add (div_le_div_of_nonneg_right h.bounds.1 (by positivity))
      (div_le_div_of_nonneg_right h.bounds.2 (by positivity))
  refine (mul_le_mul_of_nonneg_left (hg.bound hr _ _) hD).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h' hg.first.le) hg.second.le
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hr.nonneg (sub_nonneg.mpr hg.order))
  refine (mul_le_mul_of_nonneg_left h₂ hD).trans_eq ?_
  unfold price
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end
