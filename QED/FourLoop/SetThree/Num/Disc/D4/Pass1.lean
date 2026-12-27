/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D4.Data1
public import QED.FourLoop.SetThree.Num.Disc.D4.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 4`, part 1
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed4c0 : disc4c0.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed4c1 : disc4c1.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed4c2 : disc4c2.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed4c3 : disc4c3.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed4c4 : disc4c4.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
