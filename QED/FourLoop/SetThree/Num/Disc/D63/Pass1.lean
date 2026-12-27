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
# Tests of the columns on the disc around `T = 63/2`, part 1
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed63c0 : disc63c0.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed63c1 : disc63c1.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed63c2 : disc63c2.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed63c3 : disc63c3.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed63c4 : disc63c4.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
