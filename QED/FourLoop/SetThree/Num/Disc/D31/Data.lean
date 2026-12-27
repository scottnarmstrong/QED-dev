/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.D31.Data1
public import QED.FourLoop.SetThree.Num.Disc.D31.Data2
public import QED.FourLoop.SetThree.Num.Disc.D31.Data3
public import QED.FourLoop.SetThree.Num.Disc.D31.Data4

/-!
# The columns on the disc around `T = 31/16`
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The columns. The last one is the approximate solution. -/
def disc31 : List ComplexPanel.Column :=
  [disc31c0, disc31c1, disc31c2, disc31c3, disc31c4, disc31c5, disc31c6, disc31c7, disc31c8,
   disc31c9, disc31c10, disc31c11, disc31c12, disc31c13, disc31c14, disc31c15, disc31c16,
   disc31c17, disc31c18, disc31c19, disc31c20, disc31c21, disc31c22, disc31c23, disc31c24,
   disc31c25]

end QED.FourLoop.SetThree.Num.Final
