/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinTrimSquare
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Absolute coefficient sums in the crossed-graph majorant
-/

@[expose] public section
open Real MeasureTheory Filter Topology Set
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Price
noncomputable section
open QED.ChainPilot.Same (PV)
open QED.ChainPilot.Same.Folded
open QED.ChainPilot.Same.Spectral (fourth fourth_pos fourth_nn fourth_sq)
open QFT.Corner (J μ square inside both one_has)
variable {a b c d u v L : ℝ}

open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.TwoLoop
open QED.TwoLoop.UnitXClose
open QED.ChainPilot.Cubic (crossMajor integrable_crossMajor)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped (crossCost)


def total (L : List Term) : ℚ := (L.map fun t => |t.1|).sum

theorem cast_total (L : List Term) : absSum L = (total L : ℝ) := by
  induction L with
  | nil => simp [absSum,total]
  | cons x xs ih =>
    change |(x.1:ℝ)| + absSum xs = (((|x.1|+ total xs : ℚ)):ℝ)
    rw [ih,Rat.cast_add,Rat.cast_abs]

theorem first : absSum domTerms₁ = 1228 := by
  have h : total domTerms₁ = 1228 := by decide +kernel
  rw [cast_total,h]
  norm_num

theorem second : absSum domTerms₂ = 98 := by
  have h : total domTerms₂ = 98 := by decide +kernel
  rw [cast_total,h]
  norm_num
end
end QED.ChainPilot.Twin.Price
end
