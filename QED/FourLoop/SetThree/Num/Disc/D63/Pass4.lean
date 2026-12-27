/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D63.Data2
public import QED.FourLoop.SetThree.Num.Disc.D63.Data3
public import QED.FourLoop.SetThree.Num.Disc.D63.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 63/2`, part 4
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed63c15 : disc63c15.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed63c16 : disc63c16.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed63c17 : disc63c17.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed63c18 : disc63c18.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed63c19 : disc63c19.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
