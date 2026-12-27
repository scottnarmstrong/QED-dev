/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D4.Data7
public import QED.FourLoop.SetThree.Num.Disc.D4.Pass6
public import QED.FourLoop.SetThree.Num.Disc.D4Down.Side
public import QED.Quadrature.ColumnEnd

/-!
# Residuals of the columns around `T = 4` on the way down, part 6
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem solves4Downc25 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c25).fnC
    (base4Down.col disc4c25).derC (0x104 : ℕ) :=
  passed4c25.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

end QED.FourLoop.SetThree.Num.Final
