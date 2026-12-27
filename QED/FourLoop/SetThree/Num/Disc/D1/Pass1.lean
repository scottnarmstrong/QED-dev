/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D1.Data1
public import QED.FourLoop.SetThree.Num.Disc.D1.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 1`, part 1
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed1c0 : disc1c0.Passed base1 sysRows 50 path1 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed1c1 : disc1c1.Passed base1 sysRows 50 path1 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed1c2 : disc1c2.Passed base1 sysRows 50 path1 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed1c3 : disc1c3.Passed base1 sysRows 50 path1 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed1c4 : disc1c4.Passed base1 sysRows 50 path1 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
