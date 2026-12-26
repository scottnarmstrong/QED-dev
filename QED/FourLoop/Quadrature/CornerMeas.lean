/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerProfiles
public import QED.Chain.ChainBLimit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measurability of both resolvent factors
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

open QED.Chain QED.Polylog
theorem li_meas : Measurable Li₂ := by
  unfold Li₂
  exact Measurable.tsum fun _ => by fun_prop

theorem lambda_meas : Measurable setCLambda := by
  have hd : Measurable setCDeltaAlpha := ChainB.measurable_piHat.comp
    (show Measurable fun x : ℝ => x^2/(1-x) by fun_prop)
  have hl : Measurable (Li 2) := li_meas
  have hf : Measurable setCF4 := by
    have h : Measurable (fun u : ℝ => Li 2 (-u)) := hl.comp measurable_id.neg
    unfold setCF4 setCR1 setCR2 setCR3 setCR4 setCR5
    fun_prop
  unfold setCLambda setCKappa
  fun_prop

theorem a_meas : Measurable A := by
  have := lambda_meas
  unfold A
  fun_prop

theorem b_meas : Measurable B := by
  have := li_meas
  unfold B ksRhoU ksDelta
  fun_prop

theorem chart_meas (b : Bool) : Measurable (chart b) := by
  unfold chart
  cases b <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> fun_prop

end
end QFT.Corner
end
