/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D63.Data1
public import QED.FourLoop.SetThree.Num.Disc.D63.Data2
public import QED.FourLoop.SetThree.Num.Disc.D63.Data3
public import QED.FourLoop.SetThree.Num.Disc.D63.Data4
public import QED.FourLoop.SetThree.Num.Disc.D63.Data5

/-!
# The columns on the disc around `T = 63/2`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The columns. The last one is the approximate solution. -/
def disc63 : List ComplexPanel.Column :=
  [disc63c0, disc63c1, disc63c2, disc63c3, disc63c4, disc63c5, disc63c6, disc63c7, disc63c8,
   disc63c9, disc63c10, disc63c11, disc63c12, disc63c13, disc63c14, disc63c15, disc63c16,
   disc63c17, disc63c18, disc63c19, disc63c20, disc63c21, disc63c22, disc63c23, disc63c24,
   disc63c25]

end QED.FourLoop.SetThree.Num.Final
