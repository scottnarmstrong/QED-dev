/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D4.Data3
public import QED.FourLoop.SetThree.Num.Disc.D4.Data4
public import QED.FourLoop.SetThree.Num.Disc.D4.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 4`, part 4
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed4c15 : disc4c15.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed4c16 : disc4c16.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed4c17 : disc4c17.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed4c18 : disc4c18.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed4c19 : disc4c19.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
