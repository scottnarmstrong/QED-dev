/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D59.Data1
public import QED.FourLoop.SetThree.Num.Disc.D59.Data2
public import QED.FourLoop.SetThree.Num.Disc.D59.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 59/8`, part 3
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed59c10 : disc59c10.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed59c11 : disc59c11.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed59c12 : disc59c12.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed59c13 : disc59c13.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed59c14 : disc59c14.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
