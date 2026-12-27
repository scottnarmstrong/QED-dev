/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleBGHJ.Table1
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Table2
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Table3
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Table4
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Table5
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Table7
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Table8
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Table9
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Table10
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Table12
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Table13
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Table15
public import QED.FourLoop.SetThree.Num.ExistB

/-!
# The pole orders of labels of the sector 4

If the look-up `faces4.bound` finds the order `p` for a label of the sector, then its value is
`O((d - 4)⁻ᵖ)`, for `d → 4` and locally uniformly in the parameter `t > 0`.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-- The two polynomials of the sector 4 in all nine variables. -/
def tau4 : GaussCert.Tab := ⟨[([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 4),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 4), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1)], [([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 2), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0)], 4,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 4, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 6, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 4, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  2), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 4, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  2), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 4, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit
  1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 0,
  1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 0, 4), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], -2,
  4), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0,
  1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 0, 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], -2,
  1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0,
  1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 2, 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 2,
  1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 2, 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 0, 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 0,
  1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0,
  1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 2, 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 2), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 2),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 0,
  1), ([(nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 0), (nat_lit 2),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0,
  1), ([(nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 0), (nat_lit 2),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0,
  1), ([(nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 2),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 2, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 2),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1)]⟩

theorem full4 : tau4.fullOk prob 4 = true := by decide +kernel

/-- The packed monomials of the sector 4. -/
def Ds4 : List (ℕ × ℕ) := [((nat_lit 4564451328), (nat_lit 11)), ((nat_lit 286261248), (nat_lit
  11)), ((nat_lit
  4563468288), (nat_lit 11)), ((nat_lit 285278208), (nat_lit 11)), ((nat_lit 4296081408), (nat_lit
  11)), ((nat_lit 269549568), (nat_lit 11)), ((nat_lit 17891328), (nat_lit 11)), ((nat_lit
  4563406848), (nat_lit 11)), ((nat_lit 285216768), (nat_lit 11)), ((nat_lit 4296019968), (nat_lit
  11)), ((nat_lit 269488128), (nat_lit 11)), ((nat_lit 17829888), (nat_lit 11)), ((nat_lit
  4295036928), (nat_lit 11)), ((nat_lit 268505088), (nat_lit 11)), ((nat_lit 16846848), (nat_lit
  11)), ((nat_lit 4563403008), (nat_lit 11)), ((nat_lit 285212928), (nat_lit 11)), ((nat_lit
  269484288), (nat_lit 11)), ((nat_lit 4295033088), (nat_lit 11)), ((nat_lit 268501248), (nat_lit
  11)), ((nat_lit 16843008), (nat_lit 11)), ((nat_lit 1114368), (nat_lit 11)), ((nat_lit
  4294971648), (nat_lit 11)), ((nat_lit 16781568), (nat_lit 11)), ((nat_lit 1052928), (nat_lit
  11)), ((nat_lit 69888), (nat_lit 11)), ((nat_lit 4563402768), (nat_lit 11)), ((nat_lit
  285212688), (nat_lit 11)), ((nat_lit 4295032848), (nat_lit 11)), ((nat_lit 268501008), (nat_lit
  11)), ((nat_lit 16842768), (nat_lit 11)), ((nat_lit 4294971408), (nat_lit 11)), ((nat_lit
  268439568), (nat_lit 11)), ((nat_lit 16781328), (nat_lit 11)), ((nat_lit 268435728), (nat_lit
  11)), ((nat_lit 65808), (nat_lit 11)), ((nat_lit 4368), (nat_lit 11)), ((nat_lit 4563402753),
  (nat_lit 11)), ((nat_lit 285212673), (nat_lit 11)), ((nat_lit 4296015873), (nat_lit 11)),
  ((nat_lit 269484033), (nat_lit 11)), ((nat_lit 17825793), (nat_lit 11)), ((nat_lit 4295032833),
  (nat_lit 11)), ((nat_lit 268500993), (nat_lit 11)), ((nat_lit 16842753), (nat_lit 11)),
  ((nat_lit 4294967553), (nat_lit 11)), ((nat_lit 16777473), (nat_lit 11)), ((nat_lit 1048833),
  (nat_lit 11)), ((nat_lit 65793), (nat_lit 11)), ((nat_lit 4294967313), (nat_lit 11)), ((nat_lit
  268435473), (nat_lit 11)), ((nat_lit 16777233), (nat_lit 11)), ((nat_lit 273), (nat_lit 11)),
  ((nat_lit 303038464), (nat_lit 12)), ((nat_lit 4565499904), (nat_lit 12)), ((nat_lit 287309824),
  (nat_lit 12)), ((nat_lit 302055424), (nat_lit 12)), ((nat_lit 4564516864), (nat_lit 12)),
  ((nat_lit 286326784), (nat_lit 12)), ((nat_lit 34668544), (nat_lit 12)), ((nat_lit 4297129984),
  (nat_lit 12)), ((nat_lit 270598144), (nat_lit 12)), ((nat_lit 18939904), (nat_lit 12)),
  ((nat_lit 4563533824), (nat_lit 12)), ((nat_lit 285343744), (nat_lit 12)), ((nat_lit
  4296146944), (nat_lit 12)), ((nat_lit 269615104), (nat_lit 12)), ((nat_lit 17956864), (nat_lit
  12)), ((nat_lit 301993984), (nat_lit 12)), ((nat_lit 4564455424), (nat_lit 12)), ((nat_lit
  286265344), (nat_lit 12)), ((nat_lit 34607104), (nat_lit 12)), ((nat_lit 4297068544), (nat_lit
  12)), ((nat_lit 270536704), (nat_lit 12)), ((nat_lit 18878464), (nat_lit 12)), ((nat_lit
  4563472384), (nat_lit 12)), ((nat_lit 285282304), (nat_lit 12)), ((nat_lit 33624064), (nat_lit
  12)), ((nat_lit 4296085504), (nat_lit 12)), ((nat_lit 269553664), (nat_lit 12)), ((nat_lit
  17895424), (nat_lit 12)), ((nat_lit 4295102464), (nat_lit 12)), ((nat_lit 268570624), (nat_lit
  12)), ((nat_lit 16912384), (nat_lit 12)), ((nat_lit 4563410944), (nat_lit 12)), ((nat_lit
  285220864), (nat_lit 12)), ((nat_lit 4296024064), (nat_lit 12)), ((nat_lit 269492224), (nat_lit
  12)), ((nat_lit 17833984), (nat_lit 12)), ((nat_lit 4295041024), (nat_lit 12)), ((nat_lit
  268509184), (nat_lit 12)), ((nat_lit 16850944), (nat_lit 12)), ((nat_lit 301990144), (nat_lit
  12)), ((nat_lit 286261504), (nat_lit 12)), ((nat_lit 270532864), (nat_lit 12)), ((nat_lit
  285278464), (nat_lit 12)), ((nat_lit 33620224), (nat_lit 12)), ((nat_lit 269549824), (nat_lit
  12)), ((nat_lit 17891584), (nat_lit 12)), ((nat_lit 2162944), (nat_lit 12)), ((nat_lit
  4295098624), (nat_lit 12)), ((nat_lit 268566784), (nat_lit 12)), ((nat_lit 16908544), (nat_lit
  12)), ((nat_lit 1179904), (nat_lit 12)), ((nat_lit 33558784), (nat_lit 12)), ((nat_lit
  17830144), (nat_lit 12)), ((nat_lit 2101504), (nat_lit 12)), ((nat_lit 4295037184), (nat_lit
  12)), ((nat_lit 16847104), (nat_lit 12)), ((nat_lit 1118464), (nat_lit 12)), ((nat_lit 135424),
  (nat_lit 12)), ((nat_lit 4294975744), (nat_lit 12)), ((nat_lit 16785664), (nat_lit 12)),
  ((nat_lit 1057024), (nat_lit 12)), ((nat_lit 73984), (nat_lit 12)), ((nat_lit 301989904),
  (nat_lit 12)), ((nat_lit 4564451344), (nat_lit 12)), ((nat_lit 286261264), (nat_lit 12)),
  ((nat_lit 4563468304), (nat_lit 12)), ((nat_lit 285278224), (nat_lit 4)), ((nat_lit 33619984),
  (nat_lit 12)), ((nat_lit 4296081424), (nat_lit 12)), ((nat_lit 269549584), (nat_lit 12)),
  ((nat_lit 17891344), (nat_lit 12)), ((nat_lit 4295098384), (nat_lit 12)), ((nat_lit 268566544),
  (nat_lit 12)), ((nat_lit 16908304), (nat_lit 12)), ((nat_lit 4563406864), (nat_lit 12)),
  ((nat_lit 285216784), (nat_lit 4)), ((nat_lit 33558544), (nat_lit 12)), ((nat_lit 4296019984),
  (nat_lit 12)), ((nat_lit 269488144), (nat_lit 12)), ((nat_lit 17829904), (nat_lit 12)),
  ((nat_lit 4295036944), (nat_lit 12)), ((nat_lit 268505104), (nat_lit 12)), ((nat_lit 16846864),
  (nat_lit 12)), ((nat_lit 4294975504), (nat_lit 12)), ((nat_lit 268443664), (nat_lit 12)),
  ((nat_lit 16785424), (nat_lit 12)), ((nat_lit 4563403024), (nat_lit 12)), ((nat_lit 285212944),
  (nat_lit 12)), ((nat_lit 269484304), (nat_lit 12)), ((nat_lit 4295033104), (nat_lit 12)),
  ((nat_lit 268501264), (nat_lit 12)), ((nat_lit 16843024), (nat_lit 12)), ((nat_lit 1114384),
  (nat_lit 12)), ((nat_lit 131344), (nat_lit 12)), ((nat_lit 4294971664), (nat_lit 12)), ((nat_lit
  16781584), (nat_lit 12)), ((nat_lit 1052944), (nat_lit 12)), ((nat_lit 69904), (nat_lit 12)),
  ((nat_lit 8464), (nat_lit 12)), ((nat_lit 4563402784), (nat_lit 12)), ((nat_lit 285212704),
  (nat_lit 12)), ((nat_lit 4295032864), (nat_lit 12)), ((nat_lit 268501024), (nat_lit 12)),
  ((nat_lit 16842784), (nat_lit 12)), ((nat_lit 4294971424), (nat_lit 12)), ((nat_lit 268439584),
  (nat_lit 12)), ((nat_lit 16781344), (nat_lit 12)), ((nat_lit 268435744), (nat_lit 12)),
  ((nat_lit 65824), (nat_lit 12)), ((nat_lit 4384), (nat_lit 12)), ((nat_lit 301989889), (nat_lit
  12)), ((nat_lit 286261249), (nat_lit 12)), ((nat_lit 34603009), (nat_lit 12)), ((nat_lit
  4297064449), (nat_lit 12)), ((nat_lit 270532609), (nat_lit 12)), ((nat_lit 18874369), (nat_lit
  12)), ((nat_lit 285278209), (nat_lit 12)), ((nat_lit 33619969), (nat_lit 12)), ((nat_lit
  4296081409), (nat_lit 12)), ((nat_lit 269549569), (nat_lit 12)), ((nat_lit 17891329), (nat_lit
  12)), ((nat_lit 4295098369), (nat_lit 12)), ((nat_lit 268566529), (nat_lit 12)), ((nat_lit
  16908289), (nat_lit 12)), ((nat_lit 33554689), (nat_lit 12)), ((nat_lit 17826049), (nat_lit
  12)), ((nat_lit 2097409), (nat_lit 12)), ((nat_lit 16843009), (nat_lit 12)), ((nat_lit 1114369),
  (nat_lit 12)), ((nat_lit 131329), (nat_lit 12)), ((nat_lit 4563402769), (nat_lit 12)), ((nat_lit
  285212689), (nat_lit 12)), ((nat_lit 33554449), (nat_lit 12)), ((nat_lit 4296015889), (nat_lit
  12)), ((nat_lit 269484049), (nat_lit 12)), ((nat_lit 17825809), (nat_lit 12)), ((nat_lit
  4295032849), (nat_lit 12)), ((nat_lit 268501009), (nat_lit 12)), ((nat_lit 16842769), (nat_lit
  12)), ((nat_lit 4294967569), (nat_lit 12)), ((nat_lit 16777489), (nat_lit 12)), ((nat_lit
  1048849), (nat_lit 12)), ((nat_lit 65809), (nat_lit 12)), ((nat_lit 4294967329), (nat_lit 12)),
  ((nat_lit 268435489), (nat_lit 12)), ((nat_lit 16777249), (nat_lit 12)), ((nat_lit 289),
  (nat_lit 12))]

theorem sec4 : tau4.sectorOk 9 Ds4 := by
  unfold GaussCert.Tab.sectorOk
  decide +kernel

/-- The faces of the sector 4 with their classes. -/
noncomputable def faces4 : FaceTree 3 := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  74) cert0 [(nat_lit 1), (nat_lit 3),
  (nat_lit 6)] [(nat_lit 0), (nat_lit 2), (nat_lit 4), (nat_lit 5), (nat_lit 7), (nat_lit 8)]
  .leaf) (nat_lit 75) cert1 [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 6)] [(nat_lit 2),
  (nat_lit 4), (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 78) cert4 [(nat_lit 2),
  (nat_lit 1), (nat_lit 6), (nat_lit 3)] [(nat_lit 0), (nat_lit 4), (nat_lit 5), (nat_lit 7),
  (nat_lit 8)] (.node (.node .leaf (nat_lit 79) cert13 [(nat_lit 0), (nat_lit 3), (nat_lit 2),
  (nat_lit 1), (nat_lit 6)] [(nat_lit 4), (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit
  82) cert0 [(nat_lit 1), (nat_lit 4), (nat_lit 6)] [(nat_lit 0), (nat_lit 2), (nat_lit 3),
  (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf)) (nat_lit 83) cert4 [(nat_lit 0), (nat_lit 1),
  (nat_lit 4), (nat_lit 6)] [(nat_lit 2), (nat_lit 3), (nat_lit 5), (nat_lit 7), (nat_lit 8)]
  (.node (.node (.node .leaf (nat_lit 85) cert5 [(nat_lit 0), (nat_lit 2), (nat_lit 4), (nat_lit
  6)] [(nat_lit 1), (nat_lit 3), (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 86) cert4
  [(nat_lit 2), (nat_lit 1), (nat_lit 6), (nat_lit 4)] [(nat_lit 0), (nat_lit 3), (nat_lit 5),
  (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 87) cert23 [(nat_lit 1), (nat_lit 0), (nat_lit 2),
  (nat_lit 6), (nat_lit 4)] [(nat_lit 3), (nat_lit 5), (nat_lit 7), (nat_lit 8)] (.node .leaf
  (nat_lit 88) cert0 [(nat_lit 3), (nat_lit 4), (nat_lit 6)] [(nat_lit 0), (nat_lit 1), (nat_lit
  2), (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf))) (nat_lit 89) cert1 [(nat_lit 0), (nat_lit
  3), (nat_lit 4), (nat_lit 6)] [(nat_lit 1), (nat_lit 2), (nat_lit 5), (nat_lit 7), (nat_lit 8)]
  (.node (.node (.node (.node .leaf (nat_lit 90) cert6 [(nat_lit 1), (nat_lit 3), (nat_lit 4),
  (nat_lit 6)] [(nat_lit 0), (nat_lit 2), (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit
  91) cert14 [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 4), (nat_lit 6)] [(nat_lit 2),
  (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 92) cert7 [(nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 6)] [(nat_lit 0), (nat_lit 1), (nat_lit 5), (nat_lit 7), (nat_lit 8)]
  (.node .leaf (nat_lit 93) cert16 [(nat_lit 0), (nat_lit 3), (nat_lit 2), (nat_lit 4), (nat_lit
  6)] [(nat_lit 1), (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf)) (nat_lit 94) cert26 [(nat_lit
  1), (nat_lit 2), (nat_lit 3), (nat_lit 4), (nat_lit 6)] [(nat_lit 0), (nat_lit 5), (nat_lit 7),
  (nat_lit 8)] (.node (.node (.node .leaf (nat_lit 95) cert39 [(nat_lit 0), (nat_lit 3), (nat_lit
  1), (nat_lit 4), (nat_lit 2), (nat_lit 6)] [(nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf)
  (nat_lit 104) cert0 [(nat_lit 3), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 1), (nat_lit
  2), (nat_lit 4), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 105) cert1 [(nat_lit 0), (nat_lit 3),
  (nat_lit 5), (nat_lit 6)] [(nat_lit 1), (nat_lit 2), (nat_lit 4), (nat_lit 7), (nat_lit 8)]
  (.node .leaf (nat_lit 106) cert3 [(nat_lit 1), (nat_lit 5), (nat_lit 3), (nat_lit 6)] [(nat_lit
  0), (nat_lit 2), (nat_lit 4), (nat_lit 7), (nat_lit 8)] .leaf)))) (nat_lit 107) cert11 [(nat_lit
  0), (nat_lit 1), (nat_lit 5), (nat_lit 3), (nat_lit 6)] [(nat_lit 2), (nat_lit 4), (nat_lit 7),
  (nat_lit 8)] (.node (.node (.node (.node (.node .leaf (nat_lit 108) cert4 [(nat_lit 2), (nat_lit
  5), (nat_lit 6), (nat_lit 3)] [(nat_lit 0), (nat_lit 1), (nat_lit 4), (nat_lit 7), (nat_lit 8)]
  .leaf) (nat_lit 109) cert13 [(nat_lit 0), (nat_lit 3), (nat_lit 2), (nat_lit 5), (nat_lit 6)]
  [(nat_lit 1), (nat_lit 4), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 110) cert15 [(nat_lit 1),
  (nat_lit 5), (nat_lit 2), (nat_lit 6), (nat_lit 3)] [(nat_lit 0), (nat_lit 4), (nat_lit 7),
  (nat_lit 8)] (.node (.node .leaf (nat_lit 111) cert33 [(nat_lit 1), (nat_lit 5), (nat_lit 0),
  (nat_lit 3), (nat_lit 2), (nat_lit 6)] [(nat_lit 4), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit
  112) cert0 [(nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 7), (nat_lit 8)] .leaf)) (nat_lit 113) cert4 [(nat_lit 0), (nat_lit 4),
  (nat_lit 5), (nat_lit 6)] [(nat_lit 1), (nat_lit 2), (nat_lit 3), (nat_lit 7), (nat_lit 8)]
  (.node (.node (.node .leaf (nat_lit 114) cert3 [(nat_lit 1), (nat_lit 5), (nat_lit 4), (nat_lit
  6)] [(nat_lit 0), (nat_lit 2), (nat_lit 3), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 115)
  cert15 [(nat_lit 1), (nat_lit 5), (nat_lit 0), (nat_lit 4), (nat_lit 6)] [(nat_lit 2), (nat_lit
  3), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 116) cert4 [(nat_lit 2), (nat_lit 5), (nat_lit 6),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 1), (nat_lit 3), (nat_lit 7), (nat_lit 8)] (.node .leaf
  (nat_lit 117) cert23 [(nat_lit 5), (nat_lit 0), (nat_lit 2), (nat_lit 6), (nat_lit 4)] [(nat_lit
  1), (nat_lit 3), (nat_lit 7), (nat_lit 8)] .leaf))) (nat_lit 118) cert15 [(nat_lit 1), (nat_lit
  5), (nat_lit 2), (nat_lit 6), (nat_lit 4)] [(nat_lit 0), (nat_lit 3), (nat_lit 7), (nat_lit 8)]
  (.node (.node (.node (.node .leaf (nat_lit 119) cert37 [(nat_lit 1), (nat_lit 5), (nat_lit 0),
  (nat_lit 2), (nat_lit 6), (nat_lit 4)] [(nat_lit 3), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit
  120) cert6 [(nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 1),
  (nat_lit 2), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 121) cert14 [(nat_lit 0), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 1), (nat_lit 2), (nat_lit 7), (nat_lit 8)]
  (.node .leaf (nat_lit 122) cert19 [(nat_lit 1), (nat_lit 5), (nat_lit 3), (nat_lit 4), (nat_lit
  6)] [(nat_lit 0), (nat_lit 2), (nat_lit 7), (nat_lit 8)] .leaf)) (nat_lit 123) cert31 [(nat_lit
  0), (nat_lit 1), (nat_lit 5), (nat_lit 3), (nat_lit 4), (nat_lit 6)] [(nat_lit 2), (nat_lit 7),
  (nat_lit 8)] (.node (.node (.node .leaf (nat_lit 124) cert26 [(nat_lit 5), (nat_lit 2), (nat_lit
  3), (nat_lit 4), (nat_lit 6)] [(nat_lit 0), (nat_lit 1), (nat_lit 7), (nat_lit 8)] .leaf)
  (nat_lit 125) cert39 [(nat_lit 0), (nat_lit 3), (nat_lit 5), (nat_lit 4), (nat_lit 2), (nat_lit
  6)] [(nat_lit 1), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 126) cert44 [(nat_lit 1), (nat_lit
  5), (nat_lit 2), (nat_lit 3), (nat_lit 4), (nat_lit 6)] [(nat_lit 0), (nat_lit 7), (nat_lit 8)]
  (.node .leaf (nat_lit 127) cert49 [(nat_lit 1), (nat_lit 5), (nat_lit 0), (nat_lit 3), (nat_lit
  4), (nat_lit 2), (nat_lit 6)] [(nat_lit 7), (nat_lit 8)] .leaf)))))

theorem okFaces4 : faces4.ok 7 9 Ds4 = true := by decide +kernel

/-- **The pole orders of the labels of the sector 4**, for `d → 4` and locally uniformly in `t >
  0`. -/
theorem isBigO4 {κ p : ℕ} (h : faces4.bound 4 κ p = true) {l : Filter ℝ} (hl : l ≤ 𝓝 4)
    (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (fun x : ℝ × ℝ => prob.value x.1 x.2 κ) =O[l ×ˢ 𝓝 t₀] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p :=
  Prob.isBigO_value_of_bound (fun _ _ hd ht => fine4 hd ht) full4 sec4 okFaces4 h hl hi ht₀

end QED.FourLoop.SetThree.Num.PoleBGHJ
