/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleKey.Table1
public import QED.FourLoop.SetThree.Num.PoleSquare

/-!
# The pole orders of labels of the sector 31 of `square`

If the look-up `faces31.bound` finds the order `p` for a label of the sector, then its value is
`O((d - 4)⁻ᵖ)`, for `d → 4` and locally uniformly in the parameter `t > 0`.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleKey

/-- The two polynomials of the sector 31 in all nine variables. -/
def tau31 : GaussCert.Tab := ⟨[([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1)], [([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  2), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 2),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 2), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 2), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 2), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 0, 1)]⟩

theorem full31 : tau31.fullOk square 31 = true := by decide +kernel

/-- The packed monomials of the sector 31. -/
def Ds31 : List (ℕ × ℕ) := [((nat_lit 4312793088), (nat_lit 11)), ((nat_lit 286261248), (nat_lit
  11)), ((nat_lit
  4311810048), (nat_lit 11)), ((nat_lit 285278208), (nat_lit 11)), ((nat_lit 4296081408), (nat_lit
  11)), ((nat_lit 269549568), (nat_lit 11)), ((nat_lit 17829888), (nat_lit 11)), ((nat_lit
  16846848), (nat_lit 11)), ((nat_lit 1118208), (nat_lit 11)), ((nat_lit 4296016128), (nat_lit
  11)), ((nat_lit 269484288), (nat_lit 11)), ((nat_lit 4295033088), (nat_lit 11)), ((nat_lit
  268501248), (nat_lit 11)), ((nat_lit 1052928), (nat_lit 11)), ((nat_lit 69888), (nat_lit 11)),
  ((nat_lit 4311744528), (nat_lit 11)), ((nat_lit 285212688), (nat_lit 11)), ((nat_lit
  4296015888), (nat_lit 11)), ((nat_lit 269484048), (nat_lit 11)), ((nat_lit 16781328), (nat_lit
  11)), ((nat_lit 1052688), (nat_lit 11)), ((nat_lit 4294967568), (nat_lit 11)), ((nat_lit
  268435728), (nat_lit 11)), ((nat_lit 4368), (nat_lit 11)), ((nat_lit 17825793), (nat_lit 11)),
  ((nat_lit 16842753), (nat_lit 11)), ((nat_lit 1114113), (nat_lit 11)), ((nat_lit 1048833),
  (nat_lit 11)), ((nat_lit 65793), (nat_lit 11)), ((nat_lit 16777233), (nat_lit 11)), ((nat_lit
  1048593), (nat_lit 11)), ((nat_lit 273), (nat_lit 11)), ((nat_lit 4329570304), (nat_lit 12)),
  ((nat_lit 303038464), (nat_lit 12)), ((nat_lit 4313841664), (nat_lit 12)), ((nat_lit 287309824),
  (nat_lit 12)), ((nat_lit 4328587264), (nat_lit 12)), ((nat_lit 302055424), (nat_lit 12)),
  ((nat_lit 4312858624), (nat_lit 12)), ((nat_lit 286326784), (nat_lit 12)), ((nat_lit
  4297129984), (nat_lit 12)), ((nat_lit 270598144), (nat_lit 12)), ((nat_lit 4311875584), (nat_lit
  12)), ((nat_lit 285343744), (nat_lit 12)), ((nat_lit 4296146944), (nat_lit 12)), ((nat_lit
  269615104), (nat_lit 12)), ((nat_lit 34607104), (nat_lit 12)), ((nat_lit 18878464), (nat_lit
  12)), ((nat_lit 33624064), (nat_lit 12)), ((nat_lit 17895424), (nat_lit 12)), ((nat_lit
  2166784), (nat_lit 12)), ((nat_lit 16912384), (nat_lit 12)), ((nat_lit 1183744), (nat_lit 12)),
  ((nat_lit 17833984), (nat_lit 12)), ((nat_lit 16850944), (nat_lit 12)), ((nat_lit 1122304),
  (nat_lit 12)), ((nat_lit 4297064704), (nat_lit 12)), ((nat_lit 270532864), (nat_lit 12)),
  ((nat_lit 4296081664), (nat_lit 12)), ((nat_lit 269549824), (nat_lit 12)), ((nat_lit
  4295098624), (nat_lit 12)), ((nat_lit 268566784), (nat_lit 12)), ((nat_lit 2101504), (nat_lit
  12)), ((nat_lit 1118464), (nat_lit 12)), ((nat_lit 135424), (nat_lit 12)), ((nat_lit 1057024),
  (nat_lit 12)), ((nat_lit 73984), (nat_lit 12)), ((nat_lit 4328521744), (nat_lit 12)), ((nat_lit
  301989904), (nat_lit 12)), ((nat_lit 4312793104), (nat_lit 12)), ((nat_lit 286261264), (nat_lit
  12)), ((nat_lit 4297064464), (nat_lit 12)), ((nat_lit 270532624), (nat_lit 12)), ((nat_lit
  33558544), (nat_lit 12)), ((nat_lit 17829904), (nat_lit 12)), ((nat_lit 2101264), (nat_lit 12)),
  ((nat_lit 16785424), (nat_lit 12)), ((nat_lit 1056784), (nat_lit 12)), ((nat_lit 8464), (nat_lit
  12)), ((nat_lit 4312793089), (nat_lit 12)), ((nat_lit 286261249), (nat_lit 12)), ((nat_lit
  34603009), (nat_lit 12)), ((nat_lit 18874369), (nat_lit 12)), ((nat_lit 4311810049), (nat_lit
  12)), ((nat_lit 285278209), (nat_lit 12)), ((nat_lit 33619969), (nat_lit 12)), ((nat_lit
  4296081409), (nat_lit 12)), ((nat_lit 269549569), (nat_lit 12)), ((nat_lit 17891329), (nat_lit
  12)), ((nat_lit 2162689), (nat_lit 12)), ((nat_lit 16908289), (nat_lit 12)), ((nat_lit 1179649),
  (nat_lit 12)), ((nat_lit 17829889), (nat_lit 12)), ((nat_lit 16846849), (nat_lit 12)), ((nat_lit
  1118209), (nat_lit 12)), ((nat_lit 4296016129), (nat_lit 12)), ((nat_lit 269484289), (nat_lit
  12)), ((nat_lit 2097409), (nat_lit 12)), ((nat_lit 4295033089), (nat_lit 12)), ((nat_lit
  268501249), (nat_lit 12)), ((nat_lit 1114369), (nat_lit 12)), ((nat_lit 131329), (nat_lit 12)),
  ((nat_lit 1052929), (nat_lit 12)), ((nat_lit 69889), (nat_lit 12)), ((nat_lit 4311744529),
  (nat_lit 12)), ((nat_lit 285212689), (nat_lit 12)), ((nat_lit 33554449), (nat_lit 12)),
  ((nat_lit 4296015889), (nat_lit 12)), ((nat_lit 269484049), (nat_lit 12)), ((nat_lit 17825809),
  (nat_lit 12)), ((nat_lit 2097169), (nat_lit 12)), ((nat_lit 16781329), (nat_lit 12)), ((nat_lit
  1052689), (nat_lit 12)), ((nat_lit 4294967569), (nat_lit 12)), ((nat_lit 268435729), (nat_lit
  12)), ((nat_lit 4369), (nat_lit 12)), ((nat_lit 17825794), (nat_lit 12)), ((nat_lit 16842754),
  (nat_lit 12)), ((nat_lit 1114114), (nat_lit 12)), ((nat_lit 1048834), (nat_lit 12)), ((nat_lit
  65794), (nat_lit 12)), ((nat_lit 16777234), (nat_lit 12)), ((nat_lit 1048594), (nat_lit 12)),
  ((nat_lit 274), (nat_lit 12))]

theorem sec31 : tau31.sectorOk 9 Ds31 := by
  unfold GaussCert.Tab.sectorOk
  decide +kernel

/-- The faces of the sector 31 with their classes. -/
noncomputable def faces31 : FaceTree 3 := (.node (.node (.node (.node .leaf (nat_lit 39) cert1
  [(nat_lit 1), (nat_lit 2), (nat_lit 5),
  (nat_lit 0)] [(nat_lit 3), (nat_lit 4), (nat_lit 6), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit
  46) cert1 [(nat_lit 1), (nat_lit 2), (nat_lit 5), (nat_lit 3)] [(nat_lit 0), (nat_lit 4),
  (nat_lit 6), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 47) cert7 [(nat_lit 0), (nat_lit 3),
  (nat_lit 1), (nat_lit 2), (nat_lit 5)] [(nat_lit 4), (nat_lit 6), (nat_lit 7), (nat_lit 8)]
  (.node .leaf (nat_lit 81) cert0 [(nat_lit 0), (nat_lit 4), (nat_lit 6)] [(nat_lit 1), (nat_lit
  2), (nat_lit 3), (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf)) (nat_lit 88) cert0 [(nat_lit 3),
  (nat_lit 4), (nat_lit 6)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 5), (nat_lit 7),
  (nat_lit 8)] (.node (.node (.node .leaf (nat_lit 89) cert2 [(nat_lit 0), (nat_lit 3), (nat_lit
  4), (nat_lit 6)] [(nat_lit 1), (nat_lit 2), (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf)
  (nat_lit 113) cert4 [(nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 0)] [(nat_lit 1), (nat_lit
  2), (nat_lit 3), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 120) cert4 [(nat_lit 4), (nat_lit 5),
  (nat_lit 6), (nat_lit 3)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 7), (nat_lit 8)]
  (.node .leaf (nat_lit 121) cert12 [(nat_lit 0), (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit
  6)] [(nat_lit 1), (nat_lit 2), (nat_lit 7), (nat_lit 8)] .leaf)))

theorem okFaces31 : faces31.ok 7 9 Ds31 = true := by decide +kernel

/-- **The pole orders of the labels of the sector 31 of `square`**, for `d → 4` and locally
  uniformly in `t > 0`. -/
theorem isBigO31 {κ p : ℕ} (h : faces31.bound 31 κ p = true) {l : Filter ℝ} (hl : l ≤ 𝓝 4)
    (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (fun x : ℝ × ℝ => square.value x.1 x.2 κ) =O[l ×ˢ 𝓝 t₀] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p :=
  Prob.isBigO_value_of_bound (fun _ _ hd ht => fine31 hd ht) full31 sec31 okFaces31 h hl hi ht₀

end QED.FourLoop.SetThree.Num.PoleKey
