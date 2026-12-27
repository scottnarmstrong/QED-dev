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
# Tests of the columns on the disc around `T = 59/8`, part 1
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed59c0 : disc59c0.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed59c1 : disc59c1.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed59c2 : disc59c2.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed59c3 : disc59c3.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed59c4 : disc59c4.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
