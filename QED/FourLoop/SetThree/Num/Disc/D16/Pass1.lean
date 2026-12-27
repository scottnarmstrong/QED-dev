/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D16.Data1
public import QED.FourLoop.SetThree.Num.Disc.D16.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 16`, part 1
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed16c0 : disc16c0.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed16c1 : disc16c1.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed16c2 : disc16c2.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed16c3 : disc16c3.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed16c4 : disc16c4.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
