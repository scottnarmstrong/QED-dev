/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndShiftChecks1
public import QED.FourLoop.GroupV.OtherFive.EndShiftChecks2
public import QED.FourLoop.GroupV.OtherFive.EndShiftChecks3
import Mathlib.Tactic.FinCases

/-!
# Families with shifted loop momenta

For some labels the bound on the mass shell needs another choice of the loop momenta, so that the
external momentum goes through fewer lines.

* `shiftSecs`: the families; a line that no label of the family uses may have the mass one and no
  external momentum;
* `shellShift`: they satisfy the conditions on the mass shell.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert

namespace QED.FourLoop.GroupV.OtherFive

/-- The checks of the families. -/
theorem shiftSecs_ok (k : Fin 13) :
    (⟨4, -1, 0, shiftSecs⟩ : Prob).shellOk k 0 1 [0, 1, 2, 3] = true := by
  fin_cases k
  exacts [shiftSec0_ok, shiftSec1_ok, shiftSec2_ok, shiftSec3_ok, shiftSec4_ok, shiftSec5_ok,
    shiftSec6_ok, shiftSec7_ok, shiftSec8_ok, shiftSec9_ok, shiftSec10_ok, shiftSec11_ok,
    shiftSec12_ok]

/-- The families satisfy the conditions on the mass shell. -/
theorem shellShift (k : Fin 13) : (⟨4, -1, 0, shiftSecs⟩ : Prob).Shell k 0 1 :=
  Prob.shell_of_check (shiftSecs_ok k)

end QED.FourLoop.GroupV.OtherFive
