/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import @@NS@@.EndHosts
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

namespace @@NS@@

/-- The families with shifted loop momenta. -/
def shiftSecs : List Sec := [
@@families@@]

/-- The checks of the families. -/
theorem shiftSecs_ok : ∀ k : Fin @@NSHIFT@@,
    (⟨4, -1, 0, shiftSecs⟩ : Prob).shellOk k 0 1 [0, 1, 2, 3] = true := by
  decide +kernel

/-- The families satisfy the conditions on the mass shell. -/
theorem shellShift (k : Fin @@NSHIFT@@) : (⟨4, -1, 0, shiftSecs⟩ : Prob).Shell k 0 1 :=
  Prob.shell_of_check (shiftSecs_ok k)

end @@NS@@
