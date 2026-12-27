/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D1.Data1
public import QED.FourLoop.SetThree.Num.Disc.D1.Data2
public import QED.FourLoop.SetThree.Num.Disc.D1.Data3
public import QED.FourLoop.SetThree.Num.Disc.D1.Data4
public import QED.FourLoop.SetThree.Num.Disc.D1.Data5
public import QED.FourLoop.SetThree.Num.Disc.D1.Data6
public import QED.FourLoop.SetThree.Num.Disc.D1.Data7
public import QED.FourLoop.SetThree.Num.Disc.D1.Data8
public import QED.FourLoop.SetThree.Num.Disc.D1.Data9
public import QED.FourLoop.SetThree.Num.Disc.D1.Data10
public import QED.FourLoop.SetThree.Num.Disc.D1.Data11

/-!
# The columns on the disc around `T = 1`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The columns. The last one is the approximate solution. -/
def disc1 : List ComplexPanel.Column :=
  [disc1c0, disc1c1, disc1c2, disc1c3, disc1c4, disc1c5, disc1c6, disc1c7, disc1c8, disc1c9,
   disc1c10, disc1c11, disc1c12, disc1c13, disc1c14, disc1c15, disc1c16, disc1c17, disc1c18,
   disc1c19, disc1c20, disc1c21, disc1c22, disc1c23, disc1c24, disc1c25]

end QED.FourLoop.SetThree.Num.Final
