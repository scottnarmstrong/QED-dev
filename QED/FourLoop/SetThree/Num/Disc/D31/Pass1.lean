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
# Tests of the columns on the disc around `T = 31/16`, part 1
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed31c0 : disc31c0.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed31c1 : disc31c1.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed31c2 : disc31c2.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed31c3 : disc31c3.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed31c4 : disc31c4.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
