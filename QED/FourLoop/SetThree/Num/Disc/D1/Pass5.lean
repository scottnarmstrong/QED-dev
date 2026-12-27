/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D1.Data6
public import QED.FourLoop.SetThree.Num.Disc.D1.Data7
public import QED.FourLoop.SetThree.Num.Disc.D1.Data8
public import QED.FourLoop.SetThree.Num.Disc.D1.Data9
public import QED.FourLoop.SetThree.Num.Disc.D1.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 1`, part 5
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed1c20 : disc1c20.Passed base1 sysRows 50 path1 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed1c21 : disc1c21.Passed base1 sysRows 50 path1 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed1c22 : disc1c22.Passed base1 sysRows 50 path1 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed1c23 : disc1c23.Passed base1 sysRows 50 path1 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed1c24 : disc1c24.Passed base1 sysRows 50 path1 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
