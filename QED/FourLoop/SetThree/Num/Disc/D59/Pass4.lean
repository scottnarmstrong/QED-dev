/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D59.Data2
public import QED.FourLoop.SetThree.Num.Disc.D59.Data3
public import QED.FourLoop.SetThree.Num.Disc.D59.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 59/8`, part 4
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed59c15 : disc59c15.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed59c16 : disc59c16.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed59c17 : disc59c17.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed59c18 : disc59c18.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed59c19 : disc59c19.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
