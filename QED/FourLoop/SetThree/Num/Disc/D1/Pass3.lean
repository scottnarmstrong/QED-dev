/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D1.Data3
public import QED.FourLoop.SetThree.Num.Disc.D1.Data4
public import QED.FourLoop.SetThree.Num.Disc.D1.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 1`, part 3
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed1c10 : disc1c10.Passed base1 sysRows 50 path1 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed1c11 : disc1c11.Passed base1 sysRows 50 path1 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed1c12 : disc1c12.Passed base1 sysRows 50 path1 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed1c13 : disc1c13.Passed base1 sysRows 50 path1 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed1c14 : disc1c14.Passed base1 sysRows 50 path1 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
