/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D16.Data2
public import QED.FourLoop.SetThree.Num.Disc.D16.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 16`, part 3
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed16c10 : disc16c10.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed16c11 : disc16c11.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed16c12 : disc16c12.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed16c13 : disc16c13.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed16c14 : disc16c14.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
