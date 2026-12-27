/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinCostSimplex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An explicit ceiling for the ordinary two-mass kernel constant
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

variable {n : ℕ} {q : ℝ}
open QED.Integration.Feynman (simplexSet_subset_Icc simplexPoint_mem_stdSimplex
  measurableSet_simplexSet)

theorem major (x : Fin 4 → ℝ) : crossMajor x = 18910 * density (9/10) x := by
  rw [crossMajor,first,second]
  change 2 * ((15*1228+5*98)/2 * density (9/10) x) = _
  ring

theorem cross : crossCost ∈ Icc (0:ℝ) 1891000000 := by
  have hh := simplex (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num) 4
  change 2*(∫ x in simplexSet 4, crossMajor x) ∈ _
  simp_rw [major,integral_const_mul]
  norm_num at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem bound : Line.width ≤ 3782004778 := by
  rw [Line.width,Height.allowance,abs_of_nonneg (by linarith [cross.1])]
  linarith [cross.2]
end
end QED.ChainPilot.Twin.Price
end
