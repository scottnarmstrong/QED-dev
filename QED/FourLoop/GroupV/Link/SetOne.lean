/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetOneFamily
import QED.FourLoop.GroupV.Link.SidesFamily
import QED.FourLoop.GroupV.RemainderConditions

/-!
# The link of set 1
-/

public section

open QED.WickModel QED.OrderNine

namespace QED.FourLoop.GroupV.Link

/-- **The link of set 1**: at fixed regulators the graphs of set 1, with the counterterms of group
V, have the magnetic moment that is given by the regulated integral. -/
theorem isSetOneLink : GroupV.IsSetOneLink := by
  intro P D x hP hD hx r hr
  have hcond : SetConditions 0 P (x.remainder D) := by
    rw [SetConditions, ite_eq_left rfl]
    exact isOpenLineOnShell_remainder hP hD hx
  exact isCloseTo_regulatedValue (s := 0) rfl hP hcond hr

end QED.FourLoop.GroupV.Link
