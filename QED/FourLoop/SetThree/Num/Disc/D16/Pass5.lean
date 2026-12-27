/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D16.Data4
public import QED.FourLoop.SetThree.Num.Disc.D16.Data5
public import QED.FourLoop.SetThree.Num.Disc.D16.Data6
public import QED.FourLoop.SetThree.Num.Disc.D16.Path
public import QED.FourLoop.SetThree.Num.CentreRows

/-!
# Tests of the columns on the disc around `T = 16`, part 5
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem passed16c20 : disc16c20.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed16c21 : disc16c21.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed16c22 : disc16c22.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed16c23 : disc16c23.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

theorem passed16c24 : disc16c24.Passed base16 sysRows 51 path16 :=
  ComplexPanel.Column.passed (by decide +kernel)

end QED.FourLoop.SetThree.Num.Final
