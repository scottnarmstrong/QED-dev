/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D31.Data1
public import QED.FourLoop.SetThree.Num.Disc.D31.Data2
public import QED.FourLoop.SetThree.Num.Disc.D31.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 31/16`, part 3
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed31c10 : disc31c10.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed31c11 : disc31c11.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed31c12 : disc31c12.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed31c13 : disc31c13.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed31c14 : disc31c14.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
