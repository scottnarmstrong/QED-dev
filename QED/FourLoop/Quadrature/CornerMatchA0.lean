/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerProfiles
public import QED.FourLoop.Quadrature.CornerA0
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Match polynomial chart A0 with the original analytic factors
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section
open QED.Chain QED.Polylog

theorem a0_law : a0.Shows (fun z => A (chart false z)) := by
  intro z hz
  have h := in_chart false hz
  have hp := hz.1
  have hq : 0 < 1-z/2 := by linarith [hz.2]
  have hr : 0 < 2-z/2 := by linarith [hz.2]
  simp only [a0,meaning,ev,source]
  rw [A_formula h]
  simp only [setCR1,setCR2,setCR3,setCR4,setCR5,piHatX,sub_sub_cancel]
  rw [show chart false z = z/2 by rfl]
  rw [show -(z/2)+1=1-z/2 by ring,show -(z/2)-1= -(1+z/2) by ring]
  push_cast
  have ht : 0 < 2-z := by linarith [hz.2]
  have hu : 0 < 4-z := by linarith [hz.2]
  field_simp
  ring

theorem a0_controls : Controls a0.poly (fun z => A (chart false z)) :=
  complete a0_check a0_positive a0_law

end
end QFT.Corner
end
