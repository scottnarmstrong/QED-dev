/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DampedLineTransfer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The complete pair of crossed samples has a common bound independent of all regulator masses
-/

@[expose] public section

open MeasureTheory Filter Topology Complex Metric Set QED.WickModel
open scoped Real
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.TwoLoop.UnitVPLink (photonD)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped
noncomputable section
open Resolvent (Fits Rule)
variable {P : Params} {f g : ℂ → ℂ} {z : ℂ} {r B C K a b s t x y : ℝ}
variable {R S : ℝ → ℝ} {ι : Type} {l : Filter ι}


variable {E : ℝ → ℝ}

open QED.ChainPilot.Cubic
open QED.Integration.Feynman (simplexSet)

def crossedValue (a b : ℝ) (Q : ℝ → ℝ) :=
  (∫ z, cross a b Q z ∂Frame.Δ 4) + ∫ z, cross a b Q z ∂Frame.Δ 4

def crossCost := 2 * ∫ z, crossMajor z ∂Frame.Δ 4

theorem pair (hm : Measurable R) (h : Mild C R) (a b : ℝ) :
    Integrable (cross a b R) (Frame.Δ 4) ∧ |crossedValue a b R| ≤ C*crossCost := by
  have hi : Integrable crossMajor (Frame.Δ 4) := integrable_crossMajor
  have he : ∀ᵐ z ∂Frame.Δ 4, ‖cross a b R z‖ ≤ C * crossMajor z := by
    filter_upwards [QED.TwoLoop.UnitLGraphReduce.ae_simplexPoint_pos
      (by decide : 0 < 4)] with z hz
    rw [Real.norm_eq_abs]
    exact cross_majorant hz h a b
  refine ⟨(hi.const_mul C).mono' (cross_measurable hm a b).aestronglyMeasurable he,?_⟩
  have hb := norm_integral_le_of_norm_le (hi.const_mul C) he
  rw [Real.norm_eq_abs,integral_const_mul] at hb
  rw [crossedValue,crossCost,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem crossed_bound (h : Estimate C (error P)) :
    Integrable (cross (lo P) (hi P) (photonError P)) (Frame.Δ 4) ∧
    |crossedValue (lo P) (hi P) (photonError P)| ≤ C * crossCost := by
  refine pair ?_ (physical h) _ _
  rw [insert_eq]
  exact h.measurable _ _
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped
end
