/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D31.Data3
public import QED.FourLoop.SetThree.Num.Disc.D31.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 31/16`, part 5
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed31c20 : disc31c20.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed31c21 : disc31c21.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed31c22 : disc31c22.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed31c23 : disc31c23.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed31c24 : disc31c24.Passed base31 sysRows 50 path31 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
