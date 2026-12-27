/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D59.Data1
public import QED.FourLoop.SetThree.Num.Disc.D59.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 59/8`, part 2
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed59c5 : disc59c5.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed59c6 : disc59c6.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed59c7 : disc59c7.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed59c8 : disc59c8.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed59c9 : disc59c9.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
