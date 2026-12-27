/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D16.Data1
public import QED.FourLoop.SetThree.Num.Disc.D16.Data2
public import QED.FourLoop.SetThree.Num.Disc.D16.Data3
public import QED.FourLoop.SetThree.Num.Disc.D16.Data4
public import QED.FourLoop.SetThree.Num.Disc.D16.Data5
public import QED.FourLoop.SetThree.Num.Disc.D16.Data6
public import QED.FourLoop.SetThree.Num.Disc.D16.Data7

/-!
# The columns on the disc around `T = 16`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The columns. The last one is the approximate solution. -/
def disc16 : List ComplexPanel.Column :=
  [disc16c0, disc16c1, disc16c2, disc16c3, disc16c4, disc16c5, disc16c6, disc16c7, disc16c8,
   disc16c9, disc16c10, disc16c11, disc16c12, disc16c13, disc16c14, disc16c15, disc16c16,
   disc16c17, disc16c18, disc16c19, disc16c20, disc16c21, disc16c22, disc16c23, disc16c24,
   disc16c25]

end QED.FourLoop.SetThree.Num.Final
