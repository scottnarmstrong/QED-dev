/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D4.Data3
public import QED.FourLoop.SetThree.Num.Disc.D4.Data4
public import QED.FourLoop.SetThree.Num.Disc.D4.Pass4
public import QED.FourLoop.SetThree.Num.Disc.D4Down.Side
public import QED.Quadrature.ColumnEnd

/-!
# Residuals of the columns around `T = 4` on the way down, part 4
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem solves4Downc15 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c15).fnC
    (base4Down.col disc4c15).derC (1 : ℕ) :=
  passed4c15.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

theorem solves4Downc16 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c16).fnC
    (base4Down.col disc4c16).derC (1 : ℕ) :=
  passed4c16.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

theorem solves4Downc17 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c17).fnC
    (base4Down.col disc4c17).derC (6 : ℕ) :=
  passed4c17.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

theorem solves4Downc18 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c18).fnC
    (base4Down.col disc4c18).derC (6 : ℕ) :=
  passed4c18.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

theorem solves4Downc19 : Solves' base4Down sysRows 50 path4Down (base4Down.col disc4c19).fnC
    (base4Down.col disc4c19).derC (0x3e : ℕ) :=
  passed4c19.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down

end QED.FourLoop.SetThree.Num.Final
