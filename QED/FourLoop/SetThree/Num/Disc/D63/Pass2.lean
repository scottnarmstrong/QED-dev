/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D63.Data1
public import QED.FourLoop.SetThree.Num.Disc.D63.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 63/2`, part 2
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed63c5 : disc63c5.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed63c6 : disc63c6.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed63c7 : disc63c7.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed63c8 : disc63c8.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed63c9 : disc63c9.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
