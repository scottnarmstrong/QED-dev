/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D1.Data1
public import QED.FourLoop.SetThree.Num.Disc.D1.Data2
public import QED.FourLoop.SetThree.Num.Disc.D1.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 1`, part 2
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed1c5 : disc1c5.Passed base1 sysRows 50 path1 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed1c6 : disc1c6.Passed base1 sysRows 50 path1 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed1c7 : disc1c7.Passed base1 sysRows 50 path1 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed1c8 : disc1c8.Passed base1 sysRows 50 path1 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed1c9 : disc1c9.Passed base1 sysRows 50 path1 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
