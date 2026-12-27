/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D4.Data5
public import QED.FourLoop.SetThree.Num.Disc.D4.Data6
public import QED.FourLoop.SetThree.Num.Disc.D4.Pass5
public import QED.FourLoop.SetThree.Num.Disc.D4Down.Side
public import QED.Quadrature.ColumnEnd

/-!
# Residuals of the columns around `T = 4` on the way down, part 5
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem solves4Downc20 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c20).fnC
    (base4Down.col disc4c20).derC (0x3f : ℕ) :=
  passed4c20.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

theorem solves4Downc21 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c21).fnC
    (base4Down.col disc4c21).derC (0x3e : ℕ) :=
  passed4c21.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

theorem solves4Downc22 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c22).fnC
    (base4Down.col disc4c22).derC (0x3e : ℕ) :=
  passed4c22.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

theorem solves4Downc23 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c23).fnC
    (base4Down.col disc4c23).derC (0x3f : ℕ) :=
  passed4c23.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

theorem solves4Downc24 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c24).fnC
    (base4Down.col disc4c24).derC (1 : ℕ) :=
  passed4c24.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

end QED.FourLoop.SetThree.Num.Final
