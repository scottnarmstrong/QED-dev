/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D16.Data3
public import QED.FourLoop.SetThree.Num.Disc.D16.Data4
public import QED.FourLoop.SetThree.Num.Disc.D16.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 16`, part 4
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed16c15 : disc16c15.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed16c16 : disc16c16.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed16c17 : disc16c17.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed16c18 : disc16c18.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed16c19 : disc16c19.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
