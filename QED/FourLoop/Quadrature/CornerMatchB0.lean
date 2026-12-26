/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerProfiles
public import QED.FourLoop.Quadrature.CornerB0
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Match polynomial chart B0 with the original analytic factors
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section
open QED.Chain QED.Polylog

theorem b0_law : b0.Shows (fun z => B (chart false z)) := by
  intro z hz
  have h := in_chart false hz
  have hp := hz.1
  have hq : 0 < 1-z/2 := by linarith [hz.2]
  have hr : 0 < 2-z/2 := by linarith [hz.2]
  simp only [b0,meaning,ev,source]
  rw [B,ksRhoU]
  simp only [ksDelta]
  rw [show chart false z = z/2 by rfl]
  
  push_cast
  field_simp
  ring

theorem b0_controls : Controls b0.poly (fun z => B (chart false z)) :=
  complete b0_check b0_positive b0_law

end
end QFT.Corner
end
