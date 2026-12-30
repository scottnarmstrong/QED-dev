/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FormC.ReadNumerators
public import QED.FourLoop.GroupV.Path.FormC.MultiplyCodes
public import QED.FourLoop.GroupV.Path.FormC.ScaleCodes
public import QED.FourLoop.GroupV.Path.FormC.CompareCodes

/-!
# Arithmetic for Form C certificates

The four proved operations supply the arithmetic contract used by the certificate checkers.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC

/-- The packed arithmetic operations satisfy the four soundness conditions. -/
theorem library : Arithmetic :=
  ⟨P1.num_reads, P2.mul_reads, P3.scale_reads, P4.equal_sound⟩

end QED.FourLoop.GroupV.Path.FormC

end
