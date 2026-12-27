/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D4.Data2
public import QED.FourLoop.SetThree.Num.Disc.D4.Data3
public import QED.FourLoop.SetThree.Num.Disc.D4.Pass3
public import QED.FourLoop.SetThree.Num.Disc.D4Down.Side
public import QED.Quadrature.ColumnEnd

/-!
# Residuals of the columns around `T = 4` on the way down, part 3
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem solves4Downc10 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c10).fnC
    (base4Down.col disc4c10).derC (1 : ℕ) :=
  passed4c10.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

theorem solves4Downc11 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c11).fnC
    (base4Down.col disc4c11).derC (1 : ℕ) :=
  passed4c11.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

theorem solves4Downc12 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c12).fnC
    (base4Down.col disc4c12).derC (1 : ℕ) :=
  passed4c12.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

theorem solves4Downc13 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c13).fnC
    (base4Down.col disc4c13).derC (1 : ℕ) :=
  passed4c13.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

theorem solves4Downc14 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c14).fnC
    (base4Down.col disc4c14).derC (1 : ℕ) :=
  passed4c14.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

end QED.FourLoop.SetThree.Num.Final
