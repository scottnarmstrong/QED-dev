/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Table1
public import QED.FourLoop.SetThree.Num.PoleAll.Table2
public import QED.FourLoop.SetThree.Num.PoleAll.Table3
public import QED.FourLoop.SetThree.Num.PoleAll.Table4
public import QED.FourLoop.SetThree.Num.PoleAll.Table5
public import QED.FourLoop.SetThree.Num.PoleAll.Table7
public import QED.FourLoop.SetThree.Num.PoleAll.Table9
public import QED.FourLoop.SetThree.Num.PoleAll.Table12
public import QED.FourLoop.SetThree.Num.PoleAll.Table14
public import QED.FourLoop.SetThree.Num.PoleAll.Table17
public import QED.FourLoop.SetThree.Num.PoleAll.Table22
public import QED.FourLoop.SetThree.Num.PoleAll.Table29
public import QED.FourLoop.SetThree.Num.ExistG

/-!
# The pole orders of labels of the sector 14

If the look-up `faces14.bound` finds the order `p` for a label of the sector, then its value is
`O((d - 4)⁻ᵖ)`, for `d → 4` and locally uniformly in the parameter `t > 0`.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The two polynomials of the sector 14 in all nine variables. -/
def tau14 : GaussCert.Tab := ⟨[([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 4), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 1),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1)],
  [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2),
  (nat_lit 1), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1)], 4,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 4,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 4, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  2), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 4, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1)], 0, 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 0,
  1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 0, 4), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2,
  1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 2, 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 2,
  1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 2, 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 0, 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2, 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 2, 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 2, 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 0, 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 2), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 2,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 0,
  1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 2, 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 2,
  1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 2), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0,
  1), ([(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1)], 2, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 2,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 0,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 2, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1)]⟩

theorem full14 : tau14.fullOk prob 14 = true := by decide +kernel

/-- The packed monomials of the sector 14. -/
def Ds14 : List (ℕ × ℕ) := [((nat_lit 4580179968), (nat_lit 11)), ((nat_lit 4564451328), (nat_lit
  11)), ((nat_lit
  4312793088), (nat_lit 11)), ((nat_lit 4563468288), (nat_lit 11)), ((nat_lit 4311810048),
  (nat_lit 11)), ((nat_lit 285278208), (nat_lit 11)), ((nat_lit 4296081408), (nat_lit 11)),
  ((nat_lit 269549568), (nat_lit 11)), ((nat_lit 17891328), (nat_lit 11)), ((nat_lit 4563406848),
  (nat_lit 11)), ((nat_lit 4311748608), (nat_lit 11)), ((nat_lit 285216768), (nat_lit 11)),
  ((nat_lit 269488128), (nat_lit 11)), ((nat_lit 17829888), (nat_lit 11)), ((nat_lit 4295036928),
  (nat_lit 11)), ((nat_lit 268505088), (nat_lit 11)), ((nat_lit 1118208), (nat_lit 11)), ((nat_lit
  4563403008), (nat_lit 11)), ((nat_lit 285212928), (nat_lit 11)), ((nat_lit 4296016128), (nat_lit
  11)), ((nat_lit 269484288), (nat_lit 11)), ((nat_lit 17826048), (nat_lit 11)), ((nat_lit
  4295033088), (nat_lit 11)), ((nat_lit 268501248), (nat_lit 11)), ((nat_lit 16843008), (nat_lit
  11)), ((nat_lit 4294971648), (nat_lit 11)), ((nat_lit 16781568), (nat_lit 11)), ((nat_lit
  1052928), (nat_lit 11)), ((nat_lit 69888), (nat_lit 11)), ((nat_lit 4563402768), (nat_lit 11)),
  ((nat_lit 4296015888), (nat_lit 11)), ((nat_lit 4295032848), (nat_lit 11)), ((nat_lit
  268501008), (nat_lit 11)), ((nat_lit 1114128), (nat_lit 11)), ((nat_lit 4294971408), (nat_lit
  11)), ((nat_lit 268439568), (nat_lit 11)), ((nat_lit 1052688), (nat_lit 11)), ((nat_lit
  268435728), (nat_lit 11)), ((nat_lit 1048848), (nat_lit 11)), ((nat_lit 65808), (nat_lit 11)),
  ((nat_lit 4368), (nat_lit 11)), ((nat_lit 4563402753), (nat_lit 11)), ((nat_lit 4311744513),
  (nat_lit 11)), ((nat_lit 285212673), (nat_lit 11)), ((nat_lit 269484033), (nat_lit 11)),
  ((nat_lit 17825793), (nat_lit 11)), ((nat_lit 4295032833), (nat_lit 11)), ((nat_lit 268500993),
  (nat_lit 11)), ((nat_lit 1114113), (nat_lit 11)), ((nat_lit 4294967553), (nat_lit 11)),
  ((nat_lit 16777473), (nat_lit 11)), ((nat_lit 1048833), (nat_lit 11)), ((nat_lit 65793),
  (nat_lit 11)), ((nat_lit 4294967313), (nat_lit 11)), ((nat_lit 268435473), (nat_lit 11)),
  ((nat_lit 1048593), (nat_lit 11)), ((nat_lit 273), (nat_lit 11)), ((nat_lit 4596957184),
  (nat_lit 12)), ((nat_lit 4581228544), (nat_lit 12)), ((nat_lit 4329570304), (nat_lit 12)),
  ((nat_lit 4565499904), (nat_lit 12)), ((nat_lit 4313841664), (nat_lit 12)), ((nat_lit
  4580245504), (nat_lit 12)), ((nat_lit 4328587264), (nat_lit 12)), ((nat_lit 302055424), (nat_lit
  12)), ((nat_lit 4564516864), (nat_lit 12)), ((nat_lit 4312858624), (nat_lit 12)), ((nat_lit
  286326784), (nat_lit 12)), ((nat_lit 34668544), (nat_lit 12)), ((nat_lit 4297129984), (nat_lit
  12)), ((nat_lit 270598144), (nat_lit 12)), ((nat_lit 18939904), (nat_lit 12)), ((nat_lit
  4563533824), (nat_lit 12)), ((nat_lit 4311875584), (nat_lit 12)), ((nat_lit 285343744), (nat_lit
  12)), ((nat_lit 4296146944), (nat_lit 12)), ((nat_lit 269615104), (nat_lit 12)), ((nat_lit
  17956864), (nat_lit 12)), ((nat_lit 4580184064), (nat_lit 12)), ((nat_lit 4328525824), (nat_lit
  12)), ((nat_lit 301993984), (nat_lit 12)), ((nat_lit 4564455424), (nat_lit 12)), ((nat_lit
  4312797184), (nat_lit 12)), ((nat_lit 286265344), (nat_lit 12)), ((nat_lit 34607104), (nat_lit
  12)), ((nat_lit 270536704), (nat_lit 12)), ((nat_lit 18878464), (nat_lit 12)), ((nat_lit
  4563472384), (nat_lit 12)), ((nat_lit 4311814144), (nat_lit 12)), ((nat_lit 285282304), (nat_lit
  12)), ((nat_lit 4296085504), (nat_lit 12)), ((nat_lit 269553664), (nat_lit 12)), ((nat_lit
  17895424), (nat_lit 12)), ((nat_lit 2166784), (nat_lit 12)), ((nat_lit 4295102464), (nat_lit
  12)), ((nat_lit 268570624), (nat_lit 12)), ((nat_lit 1183744), (nat_lit 12)), ((nat_lit
  4563410944), (nat_lit 12)), ((nat_lit 4311752704), (nat_lit 12)), ((nat_lit 285220864), (nat_lit
  12)), ((nat_lit 269492224), (nat_lit 12)), ((nat_lit 17833984), (nat_lit 12)), ((nat_lit
  4295041024), (nat_lit 12)), ((nat_lit 268509184), (nat_lit 12)), ((nat_lit 1122304), (nat_lit
  12)), ((nat_lit 4580180224), (nat_lit 12)), ((nat_lit 301990144), (nat_lit 12)), ((nat_lit
  4564451584), (nat_lit 12)), ((nat_lit 4312793344), (nat_lit 12)), ((nat_lit 286261504), (nat_lit
  12)), ((nat_lit 34603264), (nat_lit 12)), ((nat_lit 4297064704), (nat_lit 12)), ((nat_lit
  270532864), (nat_lit 12)), ((nat_lit 18874624), (nat_lit 12)), ((nat_lit 4563468544), (nat_lit
  12)), ((nat_lit 4311810304), (nat_lit 12)), ((nat_lit 285278464), (nat_lit 12)), ((nat_lit
  33620224), (nat_lit 12)), ((nat_lit 4296081664), (nat_lit 12)), ((nat_lit 269549824), (nat_lit
  12)), ((nat_lit 17891584), (nat_lit 12)), ((nat_lit 4295098624), (nat_lit 12)), ((nat_lit
  268566784), (nat_lit 12)), ((nat_lit 16908544), (nat_lit 12)), ((nat_lit 4563407104), (nat_lit
  12)), ((nat_lit 4311748864), (nat_lit 12)), ((nat_lit 285217024), (nat_lit 12)), ((nat_lit
  33558784), (nat_lit 12)), ((nat_lit 4296020224), (nat_lit 12)), ((nat_lit 269488384), (nat_lit
  12)), ((nat_lit 17830144), (nat_lit 12)), ((nat_lit 2101504), (nat_lit 12)), ((nat_lit
  4295037184), (nat_lit 12)), ((nat_lit 268505344), (nat_lit 12)), ((nat_lit 16847104), (nat_lit
  12)), ((nat_lit 1118464), (nat_lit 12)), ((nat_lit 135424), (nat_lit 12)), ((nat_lit
  4294975744), (nat_lit 12)), ((nat_lit 16785664), (nat_lit 12)), ((nat_lit 1057024), (nat_lit
  12)), ((nat_lit 73984), (nat_lit 12)), ((nat_lit 4563403264), (nat_lit 12)), ((nat_lit
  285213184), (nat_lit 12)), ((nat_lit 4296016384), (nat_lit 12)), ((nat_lit 269484544), (nat_lit
  12)), ((nat_lit 17826304), (nat_lit 12)), ((nat_lit 4295033344), (nat_lit 12)), ((nat_lit
  268501504), (nat_lit 12)), ((nat_lit 16843264), (nat_lit 12)), ((nat_lit 4294971904), (nat_lit
  12)), ((nat_lit 16781824), (nat_lit 12)), ((nat_lit 1053184), (nat_lit 12)), ((nat_lit 70144),
  (nat_lit 12)), ((nat_lit 4297064464), (nat_lit 12)), ((nat_lit 4296081424), (nat_lit 12)),
  ((nat_lit 2162704), (nat_lit 12)), ((nat_lit 4295098384), (nat_lit 12)), ((nat_lit 268566544),
  (nat_lit 12)), ((nat_lit 1179664), (nat_lit 12)), ((nat_lit 4296019984), (nat_lit 12)),
  ((nat_lit 2101264), (nat_lit 12)), ((nat_lit 4295036944), (nat_lit 12)), ((nat_lit 268505104),
  (nat_lit 12)), ((nat_lit 1118224), (nat_lit 12)), ((nat_lit 4294975504), (nat_lit 12)),
  ((nat_lit 268443664), (nat_lit 12)), ((nat_lit 1056784), (nat_lit 12)), ((nat_lit 4563403024),
  (nat_lit 12)), ((nat_lit 4296016144), (nat_lit 12)), ((nat_lit 2097424), (nat_lit 12)),
  ((nat_lit 4295033104), (nat_lit 12)), ((nat_lit 268501264), (nat_lit 12)), ((nat_lit 1114384),
  (nat_lit 12)), ((nat_lit 131344), (nat_lit 12)), ((nat_lit 4294971664), (nat_lit 12)), ((nat_lit
  268439824), (nat_lit 12)), ((nat_lit 1052944), (nat_lit 12)), ((nat_lit 69904), (nat_lit 12)),
  ((nat_lit 8464), (nat_lit 12)), ((nat_lit 268435984), (nat_lit 12)), ((nat_lit 1049104),
  (nat_lit 12)), ((nat_lit 66064), (nat_lit 12)), ((nat_lit 4624), (nat_lit 12)), ((nat_lit
  4328521729), (nat_lit 12)), ((nat_lit 301989889), (nat_lit 12)), ((nat_lit 286261249), (nat_lit
  12)), ((nat_lit 34603009), (nat_lit 12)), ((nat_lit 270532609), (nat_lit 12)), ((nat_lit
  18874369), (nat_lit 12)), ((nat_lit 4311810049), (nat_lit 12)), ((nat_lit 285278209), (nat_lit
  12)), ((nat_lit 269549569), (nat_lit 12)), ((nat_lit 17891329), (nat_lit 12)), ((nat_lit
  2162689), (nat_lit 12)), ((nat_lit 4295098369), (nat_lit 12)), ((nat_lit 268566529), (nat_lit
  12)), ((nat_lit 1179649), (nat_lit 12)), ((nat_lit 4563403009), (nat_lit 12)), ((nat_lit
  4311744769), (nat_lit 12)), ((nat_lit 285212929), (nat_lit 12)), ((nat_lit 33554689), (nat_lit
  12)), ((nat_lit 269484289), (nat_lit 12)), ((nat_lit 17826049), (nat_lit 12)), ((nat_lit
  2097409), (nat_lit 12)), ((nat_lit 4295033089), (nat_lit 12)), ((nat_lit 268501249), (nat_lit
  12)), ((nat_lit 16843009), (nat_lit 12)), ((nat_lit 1114369), (nat_lit 12)), ((nat_lit 131329),
  (nat_lit 12)), ((nat_lit 4294967809), (nat_lit 12)), ((nat_lit 16777729), (nat_lit 12)),
  ((nat_lit 1049089), (nat_lit 12)), ((nat_lit 66049), (nat_lit 12)), ((nat_lit 2097169), (nat_lit
  12)), ((nat_lit 4294967569), (nat_lit 12)), ((nat_lit 268435729), (nat_lit 12)), ((nat_lit
  1048849), (nat_lit 12)), ((nat_lit 529), (nat_lit 12))]

theorem sec14 : tau14.sectorOk 9 Ds14 := by
  unfold GaussCert.Tab.sectorOk
  decide +kernel

/-- The faces of the sector 14 with their classes. -/
noncomputable def faces14 : FaceTree 3 := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  23) cert2 [(nat_lit 0), (nat_lit 1),
  (nat_lit 4), (nat_lit 2)] [(nat_lit 3), (nat_lit 5), (nat_lit 6), (nat_lit 7), (nat_lit 8)]
  .leaf) (nat_lit 28) cert0 [(nat_lit 2), (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 1),
  (nat_lit 5), (nat_lit 6), (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 29) cert1 [(nat_lit
  0), (nat_lit 3), (nat_lit 2), (nat_lit 4)] [(nat_lit 1), (nat_lit 5), (nat_lit 6), (nat_lit 7),
  (nat_lit 8)] .leaf)) (nat_lit 30) cert4 [(nat_lit 1), (nat_lit 3), (nat_lit 4), (nat_lit 2)]
  [(nat_lit 0), (nat_lit 5), (nat_lit 6), (nat_lit 7), (nat_lit 8)] (.node (.node .leaf (nat_lit
  31) cert10 [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 4), (nat_lit 2)] [(nat_lit 5),
  (nat_lit 6), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 39) cert5 [(nat_lit 0), (nat_lit 1),
  (nat_lit 2), (nat_lit 5)] [(nat_lit 3), (nat_lit 4), (nat_lit 6), (nat_lit 7), (nat_lit 8)]
  (.node .leaf (nat_lit 44) cert0 [(nat_lit 2), (nat_lit 3), (nat_lit 5)] [(nat_lit 0), (nat_lit
  1), (nat_lit 4), (nat_lit 6), (nat_lit 7), (nat_lit 8)] .leaf))) (nat_lit 45) cert1 [(nat_lit
  0), (nat_lit 3), (nat_lit 2), (nat_lit 5)] [(nat_lit 1), (nat_lit 4), (nat_lit 6), (nat_lit 7),
  (nat_lit 8)] (.node (.node (.node .leaf (nat_lit 46) cert7 [(nat_lit 1), (nat_lit 2), (nat_lit
  3), (nat_lit 5)] [(nat_lit 0), (nat_lit 4), (nat_lit 6), (nat_lit 7), (nat_lit 8)] .leaf)
  (nat_lit 47) cert16 [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 2), (nat_lit 5)] [(nat_lit
  4), (nat_lit 6), (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 51) cert2 [(nat_lit 0),
  (nat_lit 1), (nat_lit 4), (nat_lit 5)] [(nat_lit 2), (nat_lit 3), (nat_lit 6), (nat_lit 7),
  (nat_lit 8)] .leaf)) (nat_lit 55) cert21 [(nat_lit 4), (nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 5)] [(nat_lit 3), (nat_lit 6), (nat_lit 7), (nat_lit 8)] (.node (.node .leaf (nat_lit
  56) cert0 [(nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 6), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 57) cert1 [(nat_lit 0), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 1), (nat_lit 2), (nat_lit 6), (nat_lit 7), (nat_lit 8)]
  (.node .leaf (nat_lit 58) cert4 [(nat_lit 1), (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit
  0), (nat_lit 2), (nat_lit 6), (nat_lit 7), (nat_lit 8)] .leaf)))) (nat_lit 59) cert10 [(nat_lit
  0), (nat_lit 3), (nat_lit 1), (nat_lit 4), (nat_lit 5)] [(nat_lit 2), (nat_lit 6), (nat_lit 7),
  (nat_lit 8)] (.node (.node (.node (.node .leaf (nat_lit 60) cert6 [(nat_lit 2), (nat_lit 4),
  (nat_lit 5), (nat_lit 3)] [(nat_lit 0), (nat_lit 1), (nat_lit 6), (nat_lit 7), (nat_lit 8)]
  .leaf) (nat_lit 61) cert17 [(nat_lit 0), (nat_lit 3), (nat_lit 2), (nat_lit 4), (nat_lit 5)]
  [(nat_lit 1), (nat_lit 6), (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 62) cert27 [(nat_lit
  4), (nat_lit 1), (nat_lit 2), (nat_lit 5), (nat_lit 3)] [(nat_lit 0), (nat_lit 6), (nat_lit 7),
  (nat_lit 8)] .leaf)) (nat_lit 63) cert44 [(nat_lit 0), (nat_lit 3), (nat_lit 4), (nat_lit 1),
  (nat_lit 2), (nat_lit 5)] [(nat_lit 6), (nat_lit 7), (nat_lit 8)] (.node (.node .leaf (nat_lit
  76) cert0 [(nat_lit 2), (nat_lit 3), (nat_lit 6)] [(nat_lit 0), (nat_lit 1), (nat_lit 4),
  (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 77) cert1 [(nat_lit 0), (nat_lit 3),
  (nat_lit 2), (nat_lit 6)] [(nat_lit 1), (nat_lit 4), (nat_lit 5), (nat_lit 7), (nat_lit 8)]
  (.node .leaf (nat_lit 78) cert1 [(nat_lit 1), (nat_lit 6), (nat_lit 2), (nat_lit 3)] [(nat_lit
  0), (nat_lit 4), (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf))) (nat_lit 79) cert9 [(nat_lit
  0), (nat_lit 1), (nat_lit 6), (nat_lit 3), (nat_lit 2)] [(nat_lit 4), (nat_lit 5), (nat_lit 7),
  (nat_lit 8)] (.node (.node (.node .leaf (nat_lit 84) cert0 [(nat_lit 2), (nat_lit 4), (nat_lit
  6)] [(nat_lit 0), (nat_lit 1), (nat_lit 3), (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf)
  (nat_lit 85) cert4 [(nat_lit 0), (nat_lit 4), (nat_lit 6), (nat_lit 2)] [(nat_lit 1), (nat_lit
  3), (nat_lit 5), (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 86) cert1 [(nat_lit 1),
  (nat_lit 6), (nat_lit 2), (nat_lit 4)] [(nat_lit 0), (nat_lit 3), (nat_lit 5), (nat_lit 7),
  (nat_lit 8)] .leaf)) (nat_lit 87) cert10 [(nat_lit 1), (nat_lit 6), (nat_lit 0), (nat_lit 4),
  (nat_lit 2)] [(nat_lit 3), (nat_lit 5), (nat_lit 7), (nat_lit 8)] (.node (.node .leaf (nat_lit
  92) cert6 [(nat_lit 3), (nat_lit 4), (nat_lit 6), (nat_lit 2)] [(nat_lit 0), (nat_lit 1),
  (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 93) cert14 [(nat_lit 0), (nat_lit 3),
  (nat_lit 4), (nat_lit 6), (nat_lit 2)] [(nat_lit 1), (nat_lit 5), (nat_lit 7), (nat_lit 8)]
  .leaf)))) (nat_lit 94) cert14 [(nat_lit 1), (nat_lit 6), (nat_lit 3), (nat_lit 4), (nat_lit 2)]
  [(nat_lit 0), (nat_lit 5), (nat_lit 7), (nat_lit 8)] (.node (.node (.node (.node (.node .leaf
  (nat_lit 95) cert32 [(nat_lit 0), (nat_lit 1), (nat_lit 6), (nat_lit 3), (nat_lit 4), (nat_lit
  2)] [(nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 100) cert0 [(nat_lit 2), (nat_lit
  5), (nat_lit 6)] [(nat_lit 0), (nat_lit 1), (nat_lit 3), (nat_lit 4), (nat_lit 7), (nat_lit 8)]
  (.node .leaf (nat_lit 101) cert7 [(nat_lit 0), (nat_lit 2), (nat_lit 5), (nat_lit 6)] [(nat_lit
  1), (nat_lit 3), (nat_lit 4), (nat_lit 7), (nat_lit 8)] .leaf)) (nat_lit 102) cert1 [(nat_lit
  1), (nat_lit 6), (nat_lit 2), (nat_lit 5)] [(nat_lit 0), (nat_lit 3), (nat_lit 4), (nat_lit 7),
  (nat_lit 8)] (.node (.node .leaf (nat_lit 103) cert16 [(nat_lit 1), (nat_lit 6), (nat_lit 0),
  (nat_lit 2), (nat_lit 5)] [(nat_lit 3), (nat_lit 4), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit
  104) cert0 [(nat_lit 3), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 4), (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 105) cert1 [(nat_lit 0), (nat_lit
  3), (nat_lit 5), (nat_lit 6)] [(nat_lit 1), (nat_lit 2), (nat_lit 4), (nat_lit 7), (nat_lit 8)]
  .leaf))) (nat_lit 106) cert1 [(nat_lit 1), (nat_lit 6), (nat_lit 3), (nat_lit 5)] [(nat_lit 0),
  (nat_lit 2), (nat_lit 4), (nat_lit 7), (nat_lit 8)] (.node (.node (.node .leaf (nat_lit 107)
  cert9 [(nat_lit 0), (nat_lit 1), (nat_lit 6), (nat_lit 3), (nat_lit 5)] [(nat_lit 2), (nat_lit
  4), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 108) cert8 [(nat_lit 2), (nat_lit 3), (nat_lit 5),
  (nat_lit 6)] [(nat_lit 0), (nat_lit 1), (nat_lit 4), (nat_lit 7), (nat_lit 8)] (.node .leaf
  (nat_lit 109) cert23 [(nat_lit 0), (nat_lit 3), (nat_lit 2), (nat_lit 5), (nat_lit 6)] [(nat_lit
  1), (nat_lit 4), (nat_lit 7), (nat_lit 8)] .leaf)) (nat_lit 110) cert23 [(nat_lit 1), (nat_lit
  6), (nat_lit 2), (nat_lit 3), (nat_lit 5)] [(nat_lit 0), (nat_lit 4), (nat_lit 7), (nat_lit 8)]
  (.node (.node .leaf (nat_lit 111) cert37 [(nat_lit 0), (nat_lit 1), (nat_lit 6), (nat_lit 3),
  (nat_lit 2), (nat_lit 5)] [(nat_lit 4), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 112) cert0
  [(nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 7), (nat_lit 8)] .leaf))) (nat_lit 113) cert4 [(nat_lit 0), (nat_lit 4), (nat_lit 6),
  (nat_lit 5)] [(nat_lit 1), (nat_lit 2), (nat_lit 3), (nat_lit 7), (nat_lit 8)] (.node (.node
  (.node (.node .leaf (nat_lit 114) cert1 [(nat_lit 1), (nat_lit 6), (nat_lit 4), (nat_lit 5)]
  [(nat_lit 0), (nat_lit 2), (nat_lit 3), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 115) cert10
  [(nat_lit 1), (nat_lit 6), (nat_lit 0), (nat_lit 4), (nat_lit 5)] [(nat_lit 2), (nat_lit 3),
  (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 116) cert6 [(nat_lit 2), (nat_lit 4), (nat_lit
  5), (nat_lit 6)] [(nat_lit 0), (nat_lit 1), (nat_lit 3), (nat_lit 7), (nat_lit 8)] .leaf))
  (nat_lit 117) cert27 [(nat_lit 4), (nat_lit 0), (nat_lit 2), (nat_lit 5), (nat_lit 6)] [(nat_lit
  1), (nat_lit 3), (nat_lit 7), (nat_lit 8)] (.node (.node .leaf (nat_lit 118) cert17 [(nat_lit
  1), (nat_lit 6), (nat_lit 2), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 3), (nat_lit 7),
  (nat_lit 8)] .leaf) (nat_lit 119) cert44 [(nat_lit 1), (nat_lit 6), (nat_lit 4), (nat_lit 0),
  (nat_lit 2), (nat_lit 5)] [(nat_lit 3), (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 120)
  cert6 [(nat_lit 3), (nat_lit 4), (nat_lit 6), (nat_lit 5)] [(nat_lit 0), (nat_lit 1), (nat_lit
  2), (nat_lit 7), (nat_lit 8)] .leaf))) (nat_lit 121) cert14 [(nat_lit 0), (nat_lit 3), (nat_lit
  4), (nat_lit 6), (nat_lit 5)] [(nat_lit 1), (nat_lit 2), (nat_lit 7), (nat_lit 8)] (.node (.node
  (.node .leaf (nat_lit 122) cert14 [(nat_lit 1), (nat_lit 6), (nat_lit 3), (nat_lit 4), (nat_lit
  5)] [(nat_lit 0), (nat_lit 2), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 123) cert32 [(nat_lit
  0), (nat_lit 1), (nat_lit 6), (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 2), (nat_lit 7),
  (nat_lit 8)] (.node .leaf (nat_lit 124) cert30 [(nat_lit 4), (nat_lit 2), (nat_lit 3), (nat_lit
  6), (nat_lit 5)] [(nat_lit 0), (nat_lit 1), (nat_lit 7), (nat_lit 8)] .leaf)) (nat_lit 125)
  cert52 [(nat_lit 0), (nat_lit 3), (nat_lit 4), (nat_lit 6), (nat_lit 2), (nat_lit 5)] [(nat_lit
  1), (nat_lit 7), (nat_lit 8)] (.node (.node .leaf (nat_lit 126) cert52 [(nat_lit 1), (nat_lit
  6), (nat_lit 4), (nat_lit 3), (nat_lit 2), (nat_lit 5)] [(nat_lit 0), (nat_lit 7), (nat_lit 8)]
  .leaf) (nat_lit 127) cert67 [(nat_lit 0), (nat_lit 1), (nat_lit 6), (nat_lit 3), (nat_lit 4),
  (nat_lit 2), (nat_lit 5)] [(nat_lit 7), (nat_lit 8)] .leaf)))))

theorem okFaces14 : faces14.ok 7 9 Ds14 = true := by decide +kernel

/-- **The pole orders of the labels of the sector 14**, for `d → 4` and locally uniformly in `t >
  0`. -/
theorem isBigO14 {κ p : ℕ} (h : faces14.bound 14 κ p = true) {l : Filter ℝ} (hl : l ≤ 𝓝 4)
    (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (fun x : ℝ × ℝ => prob.value x.1 x.2 κ) =O[l ×ˢ 𝓝 t₀] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p :=
  Prob.isBigO_value_of_bound (fun _ _ hd ht => fine14 hd ht) full14 sec14 okFaces14 h hl hi ht₀

end QED.FourLoop.SetThree.Num.PoleAll
