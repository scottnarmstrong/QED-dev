/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D4.Data1
public import QED.FourLoop.SetThree.Num.Disc.D4.Pass1
public import QED.FourLoop.SetThree.Num.Disc.D4Down.Side
public import QED.Quadrature.ColumnEnd

/-!
# Residuals of the columns around `T = 4` on the way down, part 1
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem solves4Downc0 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c0).fnC
    (base4Down.col disc4c0).derC (1 : ℕ) :=
  passed4c0.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

theorem solves4Downc1 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c1).fnC
    (base4Down.col disc4c1).derC (1 : ℕ) :=
  passed4c1.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

theorem solves4Downc2 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c2).fnC
    (base4Down.col disc4c2).derC (1 : ℕ) :=
  passed4c2.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

theorem solves4Downc3 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c3).fnC
    (base4Down.col disc4c3).derC (1 : ℕ) :=
  passed4c3.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

theorem solves4Downc4 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c4).fnC
    (base4Down.col disc4c4).derC (1 : ℕ) :=
  passed4c4.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

end QED.FourLoop.SetThree.Num.Final
