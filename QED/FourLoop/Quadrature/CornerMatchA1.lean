/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerProfiles
public import QED.FourLoop.Quadrature.CornerA1
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Match polynomial chart A1 with the original analytic factors
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section
open QED.Chain QED.Polylog

theorem a1_law : a1.Shows (fun z => A (chart true z)) := by
  intro z hz
  have h := in_chart true hz
  have hp := hz.1
  have hq : 0 < 1-z/2 := by linarith [hz.2]
  have hr : 0 < 2-z/2 := by linarith [hz.2]
  simp only [a1,meaning,ev,source]
  rw [A_formula h]
  simp only [setCR1,setCR2,setCR3,setCR4,setCR5,piHatX,sub_sub_cancel]
  rw [show chart true z = 1-z/2 by rfl]
  simp only [sub_sub_cancel,show 1+(1-z/2)=2-z/2 by ring,li_reflect hz,
    show z/2-1 = -(1-z/2) by ring, show -(1-z/2)+1=z/2 by ring,
    show -(1-z/2)-1 = -(2-z/2) by ring]
  push_cast
  have ht : 0 < 2-z := by linarith [hz.2]
  have hu : 0 < 4-z := by linarith [hz.2]
  simp only [show 2-z/2=(4-z)/2 by ring,show 1-z/2=(2-z)/2 by ring]
  field_simp [ht.ne',hu.ne']
  ring

theorem a1_controls : Controls a1.poly (fun z => A (chart true z)) :=
  complete a1_check a1_positive a1_law

end
end QFT.Corner
end
