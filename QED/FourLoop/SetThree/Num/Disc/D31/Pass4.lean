/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D31.Data2
public import QED.FourLoop.SetThree.Num.Disc.D31.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 31/16`, part 4
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed31c15 : disc31c15.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed31c16 : disc31c16.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed31c17 : disc31c17.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed31c18 : disc31c18.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed31c19 : disc31c19.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
