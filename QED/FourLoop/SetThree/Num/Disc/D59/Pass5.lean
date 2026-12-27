/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D59.Data3
public import QED.FourLoop.SetThree.Num.Disc.D59.Data4
public import QED.FourLoop.SetThree.Num.Disc.D59.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 59/8`, part 5
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed59c20 : disc59c20.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed59c21 : disc59c21.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed59c22 : disc59c22.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed59c23 : disc59c23.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed59c24 : disc59c24.Passed base59 sysRows 51 path59 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
