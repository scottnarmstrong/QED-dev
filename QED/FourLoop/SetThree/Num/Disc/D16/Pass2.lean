/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D16.Data1
public import QED.FourLoop.SetThree.Num.Disc.D16.Data2
public import QED.FourLoop.SetThree.Num.Disc.D16.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 16`, part 2
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed16c5 : disc16c5.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed16c6 : disc16c6.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed16c7 : disc16c7.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed16c8 : disc16c8.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed16c9 : disc16c9.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
