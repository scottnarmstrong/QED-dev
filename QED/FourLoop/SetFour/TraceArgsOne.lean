/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceArgsOk
public import QED.FourLoop.SetFour.TraceMassRun

/-!
# The numbers of the loop without inner photon are those of its trace

* `RunOne.args_ok`: the packed scalar products;
* `RunOne.lines_ok`, `RunOne.lines_eq`: the factors of the lines;
* `RunOne.rd_eq`, `RunOne.stepsO_eq`: the reading of a label and the list of steps.
-/

public section

open QED.FourLoop.LoopB.Link

namespace QED.FourLoop.TraceModel

theorem RunOne.stepsO_eq : RunOne.stepsO = TraceModel.stepsO := rfl

/-- **The reading of a label.** -/
theorem RunOne.rd_eq : RunOne.rd = oneReader := rfl

/-- **The packed scalar products of the run are those of the momenta.** -/
theorem RunOne.args_ok : argsOk (2 ^ 9801 - 1) oneColKey oneColWidth gramMC 0
    RunOne.basis RunOne.k1 RunOne.k3 RunOne.pv RunOne.lineV RunOne.lineD = true := by
  decide +kernel

/-- The factors of the lines. The line `0` has the numbers of the line `5`. -/
theorem RunOne.lines_ok : ∀ i < 6,
    RunOne.kx i = oneKey (some (some (lineVar 0 (Fin.ofNat 5 (i + 4))))) ∧
      RunOne.sx i = oneWidth (some (some (lineVar 0 (Fin.ofNat 5 (i + 4))))) := by
  decide +kernel

/-- **The packed factors of the lines.** -/
theorem RunOne.lines_eq (N : ℕ) : ∀ i < 6, onePack N (massX i) =
    .single (RunOne.kx i) (2 * 2 ^ RunOne.sx i) := fun i hi => by
  rw [onePack_massX, (RunOne.lines_ok i hi).1, (RunOne.lines_ok i hi).2]

end QED.FourLoop.TraceModel

end
