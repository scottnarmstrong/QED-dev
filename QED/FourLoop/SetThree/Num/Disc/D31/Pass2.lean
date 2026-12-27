/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D31.Data1
public import QED.FourLoop.SetThree.Num.Disc.D31.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 31/16`, part 2
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed31c5 : disc31c5.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed31c6 : disc31c6.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed31c7 : disc31c7.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed31c8 : disc31c8.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed31c9 : disc31c9.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
