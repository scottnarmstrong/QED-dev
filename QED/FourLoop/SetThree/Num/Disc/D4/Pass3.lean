/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D4.Data2
public import QED.FourLoop.SetThree.Num.Disc.D4.Data3
public import QED.FourLoop.SetThree.Num.Disc.D4.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 4`, part 3
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed4c10 : disc4c10.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed4c11 : disc4c11.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed4c12 : disc4c12.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed4c13 : disc4c13.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed4c14 : disc4c14.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
