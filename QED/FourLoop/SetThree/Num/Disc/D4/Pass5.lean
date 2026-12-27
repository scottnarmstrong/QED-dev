/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D4.Data5
public import QED.FourLoop.SetThree.Num.Disc.D4.Data6
public import QED.FourLoop.SetThree.Num.Disc.D4.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 4`, part 5
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed4c20 : disc4c20.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed4c21 : disc4c21.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed4c22 : disc4c22.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed4c23 : disc4c23.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed4c24 : disc4c24.Passed base4 sysRows 51 path4 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
