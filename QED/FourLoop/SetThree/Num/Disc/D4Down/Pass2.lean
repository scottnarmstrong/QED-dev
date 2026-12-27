/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D4.Data1
public import QED.FourLoop.SetThree.Num.Disc.D4.Data2
public import QED.FourLoop.SetThree.Num.Disc.D4.Pass2
public import QED.FourLoop.SetThree.Num.Disc.D4Down.Side
public import QED.Quadrature.ColumnEnd

/-!
# Residuals of the columns around `T = 4` on the way down, part 2
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem solves4Downc5 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c5).fnC
    (base4Down.col disc4c5).derC (1 : ℕ) :=
  passed4c5.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

theorem solves4Downc6 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c6).fnC
    (base4Down.col disc4c6).derC (1 : ℕ) :=
  passed4c6.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

theorem solves4Downc7 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c7).fnC
    (base4Down.col disc4c7).derC (1 : ℕ) :=
  passed4c7.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

theorem solves4Downc8 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c8).fnC
    (base4Down.col disc4c8).derC (1 : ℕ) :=
  passed4c8.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

theorem solves4Downc9 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c9).fnC
    (base4Down.col disc4c9).derC (1 : ℕ) :=
  passed4c9.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

end QED.FourLoop.SetThree.Num.Final
