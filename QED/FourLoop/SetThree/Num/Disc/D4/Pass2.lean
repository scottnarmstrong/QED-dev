/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D4.Data1
public import QED.FourLoop.SetThree.Num.Disc.D4.Data2
public import QED.FourLoop.SetThree.Num.Disc.D4.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 4`, part 2
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed4c5 : disc4c5.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed4c6 : disc4c6.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed4c7 : disc4c7.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed4c8 : disc4c8.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed4c9 : disc4c9.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
