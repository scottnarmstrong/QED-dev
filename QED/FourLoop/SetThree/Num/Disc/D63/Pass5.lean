/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D63.Data3
public import QED.FourLoop.SetThree.Num.Disc.D63.Data4
public import QED.FourLoop.SetThree.Num.Disc.D63.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 63/2`, part 5
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed63c20 : disc63c20.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed63c21 : disc63c21.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed63c22 : disc63c22.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed63c23 : disc63c23.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed63c24 : disc63c24.Passed base63 sysRows 51 path63 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
