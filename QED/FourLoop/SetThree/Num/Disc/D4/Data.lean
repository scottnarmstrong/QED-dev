/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D4.Data1
public import QED.FourLoop.SetThree.Num.Disc.D4.Data2
public import QED.FourLoop.SetThree.Num.Disc.D4.Data3
public import QED.FourLoop.SetThree.Num.Disc.D4.Data4
public import QED.FourLoop.SetThree.Num.Disc.D4.Data5
public import QED.FourLoop.SetThree.Num.Disc.D4.Data6
public import QED.FourLoop.SetThree.Num.Disc.D4.Data7

/-!
# The columns on the disc around `T = 4`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The columns. The last one is the approximate solution. -/
def disc4 : List ComplexPanel.Column :=
  [disc4c0, disc4c1, disc4c2, disc4c3, disc4c4, disc4c5, disc4c6, disc4c7, disc4c8, disc4c9,
   disc4c10, disc4c11, disc4c12, disc4c13, disc4c14, disc4c15, disc4c16, disc4c17, disc4c18,
   disc4c19, disc4c20, disc4c21, disc4c22, disc4c23, disc4c24, disc4c25]

end QED.FourLoop.SetThree.Num.Final
