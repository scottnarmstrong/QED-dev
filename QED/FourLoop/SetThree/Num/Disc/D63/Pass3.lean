/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D63.Data1
public import QED.FourLoop.SetThree.Num.Disc.D63.Data2
public import QED.FourLoop.SetThree.Num.Disc.D63.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 63/2`, part 3
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed63c10 : disc63c10.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed63c11 : disc63c11.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed63c12 : disc63c12.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed63c13 : disc63c13.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed63c14 : disc63c14.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
