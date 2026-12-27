/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D59.Data1
public import QED.FourLoop.SetThree.Num.Disc.D59.Data2
public import QED.FourLoop.SetThree.Num.Disc.D59.Data3
public import QED.FourLoop.SetThree.Num.Disc.D59.Data4
public import QED.FourLoop.SetThree.Num.Disc.D59.Data5

/-!
# The columns on the disc around `T = 59/8`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The columns. The last one is the approximate solution. -/
def disc59 : List ComplexPanel.Column :=
  [disc59c0, disc59c1, disc59c2, disc59c3, disc59c4, disc59c5, disc59c6, disc59c7, disc59c8,
   disc59c9, disc59c10, disc59c11, disc59c12, disc59c13, disc59c14, disc59c15, disc59c16,
   disc59c17, disc59c18, disc59c19, disc59c20, disc59c21, disc59c22, disc59c23, disc59c24,
   disc59c25]

end QED.FourLoop.SetThree.Num.Final
