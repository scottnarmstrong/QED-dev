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
public import QED.FourLoop.SetThree.Num.PoleAll.Table6
public import QED.FourLoop.SetThree.Num.PoleAll.Table7
public import QED.FourLoop.SetThree.Num.PoleAll.Table8
public import QED.FourLoop.SetThree.Num.PoleAll.Table9
public import QED.FourLoop.SetThree.Num.PoleAll.Table10
public import QED.FourLoop.SetThree.Num.PoleAll.Table12
public import QED.FourLoop.SetThree.Num.PoleAll.Table13
public import QED.FourLoop.SetThree.Num.PoleAll.Table14
public import QED.FourLoop.SetThree.Num.PoleAll.Table15
public import QED.FourLoop.SetThree.Num.PoleAll.Table17
public import QED.FourLoop.SetThree.Num.PoleAll.Table18
public import QED.FourLoop.SetThree.Num.PoleAll.Table19
public import QED.FourLoop.SetThree.Num.PoleAll.Table21
public import QED.FourLoop.SetThree.Num.PoleAll.Table22
public import QED.FourLoop.SetThree.Num.PoleAll.Table25
public import QED.FourLoop.SetThree.Num.PoleAll.Table27
public import QED.FourLoop.SetThree.Num.PoleAll.Table28
public import QED.FourLoop.SetThree.Num.PoleAll.Table29
public import QED.FourLoop.SetThree.Num.PoleAll.Table30
public import QED.FourLoop.SetThree.Num.PoleAll.Table34
public import QED.FourLoop.SetThree.Num.PoleAll.Table38
public import QED.FourLoop.SetThree.Num.PoleAll.Table40
public import QED.FourLoop.SetThree.Num.ExistD

/-!
# The pole orders of labels of the sector 11

If the look-up `faces11.bound` finds the order `p` for a label of the sector, then its value is
`O((d - 4)⁻ᵖ)`, for `d → 4` and locally uniformly in the parameter `t > 0`.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The two polynomials of the sector 11 in all nine variables. -/
def tau11 : GaussCert.Tab := ⟨[([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 1),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1)], [([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 2), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 2), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2),
  (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 4, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2),
  (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit
  1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 0, 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2,
  1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 0, 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 2, 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 2,
  1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 2, 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2, 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 0,
  1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2, 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 2, 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 2, 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 2, 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 2, 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 2,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 2,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 2,
  1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 2, 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2), (nat_lit 1)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 2), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 2, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 2, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 2,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 2, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 2, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0,
  1)]⟩

theorem full11 : tau11.fullOk prob 11 = true := by decide +kernel

/-- The packed monomials of the sector 11. -/
def Ds11 : List (ℕ × ℕ) := [((nat_lit 4564451328), (nat_lit 11)), ((nat_lit 286261248), (nat_lit
  11)), ((nat_lit
  4563468288), (nat_lit 11)), ((nat_lit 285278208), (nat_lit 11)), ((nat_lit 4296081408), (nat_lit
  11)), ((nat_lit 269549568), (nat_lit 11)), ((nat_lit 17891328), (nat_lit 11)), ((nat_lit
  4563406848), (nat_lit 11)), ((nat_lit 285216768), (nat_lit 11)), ((nat_lit 269488128), (nat_lit
  11)), ((nat_lit 4295036928), (nat_lit 11)), ((nat_lit 16846848), (nat_lit 11)), ((nat_lit
  1118208), (nat_lit 11)), ((nat_lit 4296016128), (nat_lit 11)), ((nat_lit 269484288), (nat_lit
  11)), ((nat_lit 17826048), (nat_lit 11)), ((nat_lit 4295033088), (nat_lit 11)), ((nat_lit
  268501248), (nat_lit 11)), ((nat_lit 16843008), (nat_lit 11)), ((nat_lit 4294971648), (nat_lit
  11)), ((nat_lit 268439808), (nat_lit 11)), ((nat_lit 16781568), (nat_lit 11)), ((nat_lit
  1052928), (nat_lit 11)), ((nat_lit 69888), (nat_lit 11)), ((nat_lit 4296015888), (nat_lit 11)),
  ((nat_lit 17825808), (nat_lit 11)), ((nat_lit 4295032848), (nat_lit 11)), ((nat_lit 16842768),
  (nat_lit 11)), ((nat_lit 1114128), (nat_lit 11)), ((nat_lit 4294971408), (nat_lit 11)),
  ((nat_lit 16781328), (nat_lit 11)), ((nat_lit 1052688), (nat_lit 11)), ((nat_lit 1048848),
  (nat_lit 11)), ((nat_lit 65808), (nat_lit 11)), ((nat_lit 4368), (nat_lit 11)), ((nat_lit
  4563402753), (nat_lit 11)), ((nat_lit 285212673), (nat_lit 11)), ((nat_lit 269484033), (nat_lit
  11)), ((nat_lit 4295032833), (nat_lit 11)), ((nat_lit 16842753), (nat_lit 11)), ((nat_lit
  1114113), (nat_lit 11)), ((nat_lit 4294967553), (nat_lit 11)), ((nat_lit 268435713), (nat_lit
  11)), ((nat_lit 16777473), (nat_lit 11)), ((nat_lit 1048833), (nat_lit 11)), ((nat_lit 65793),
  (nat_lit 11)), ((nat_lit 4294967313), (nat_lit 11)), ((nat_lit 16777233), (nat_lit 11)),
  ((nat_lit 1048593), (nat_lit 11)), ((nat_lit 273), (nat_lit 11)), ((nat_lit 4832886784),
  (nat_lit 12)), ((nat_lit 554696704), (nat_lit 12)), ((nat_lit 303038464), (nat_lit 12)),
  ((nat_lit 4565499904), (nat_lit 12)), ((nat_lit 287309824), (nat_lit 12)), ((nat_lit
  4831903744), (nat_lit 12)), ((nat_lit 553713664), (nat_lit 12)), ((nat_lit 302055424), (nat_lit
  12)), ((nat_lit 4564516864), (nat_lit 12)), ((nat_lit 537985024), (nat_lit 12)), ((nat_lit
  286326784), (nat_lit 12)), ((nat_lit 34668544), (nat_lit 12)), ((nat_lit 4297129984), (nat_lit
  12)), ((nat_lit 270598144), (nat_lit 12)), ((nat_lit 18939904), (nat_lit 12)), ((nat_lit
  4563533824), (nat_lit 12)), ((nat_lit 285343744), (nat_lit 12)), ((nat_lit 4296146944), (nat_lit
  12)), ((nat_lit 269615104), (nat_lit 12)), ((nat_lit 17956864), (nat_lit 12)), ((nat_lit
  4831842304), (nat_lit 12)), ((nat_lit 553652224), (nat_lit 12)), ((nat_lit 301993984), (nat_lit
  12)), ((nat_lit 4564455424), (nat_lit 12)), ((nat_lit 537923584), (nat_lit 12)), ((nat_lit
  286265344), (nat_lit 12)), ((nat_lit 270536704), (nat_lit 12)), ((nat_lit 4563472384), (nat_lit
  12)), ((nat_lit 285282304), (nat_lit 12)), ((nat_lit 33624064), (nat_lit 12)), ((nat_lit
  4296085504), (nat_lit 12)), ((nat_lit 269553664), (nat_lit 12)), ((nat_lit 17895424), (nat_lit
  12)), ((nat_lit 2166784), (nat_lit 12)), ((nat_lit 4295102464), (nat_lit 12)), ((nat_lit
  16912384), (nat_lit 12)), ((nat_lit 1183744), (nat_lit 12)), ((nat_lit 4563410944), (nat_lit
  12)), ((nat_lit 285220864), (nat_lit 12)), ((nat_lit 269492224), (nat_lit 12)), ((nat_lit
  4295041024), (nat_lit 12)), ((nat_lit 16850944), (nat_lit 12)), ((nat_lit 1122304), (nat_lit
  12)), ((nat_lit 4564451584), (nat_lit 12)), ((nat_lit 537919744), (nat_lit 12)), ((nat_lit
  286261504), (nat_lit 12)), ((nat_lit 34603264), (nat_lit 12)), ((nat_lit 4297064704), (nat_lit
  12)), ((nat_lit 270532864), (nat_lit 12)), ((nat_lit 18874624), (nat_lit 12)), ((nat_lit
  4563468544), (nat_lit 12)), ((nat_lit 536936704), (nat_lit 12)), ((nat_lit 285278464), (nat_lit
  12)), ((nat_lit 33620224), (nat_lit 12)), ((nat_lit 4296081664), (nat_lit 12)), ((nat_lit
  269549824), (nat_lit 12)), ((nat_lit 17891584), (nat_lit 12)), ((nat_lit 4295098624), (nat_lit
  12)), ((nat_lit 268566784), (nat_lit 12)), ((nat_lit 16908544), (nat_lit 12)), ((nat_lit
  4563407104), (nat_lit 12)), ((nat_lit 536875264), (nat_lit 12)), ((nat_lit 285217024), (nat_lit
  12)), ((nat_lit 33558784), (nat_lit 12)), ((nat_lit 4296020224), (nat_lit 12)), ((nat_lit
  269488384), (nat_lit 12)), ((nat_lit 17830144), (nat_lit 12)), ((nat_lit 2101504), (nat_lit
  12)), ((nat_lit 4295037184), (nat_lit 12)), ((nat_lit 268505344), (nat_lit 12)), ((nat_lit
  16847104), (nat_lit 12)), ((nat_lit 1118464), (nat_lit 12)), ((nat_lit 135424), (nat_lit 12)),
  ((nat_lit 4294975744), (nat_lit 12)), ((nat_lit 268443904), (nat_lit 12)), ((nat_lit 16785664),
  (nat_lit 12)), ((nat_lit 1057024), (nat_lit 12)), ((nat_lit 73984), (nat_lit 12)), ((nat_lit
  4296016384), (nat_lit 12)), ((nat_lit 269484544), (nat_lit 12)), ((nat_lit 17826304), (nat_lit
  12)), ((nat_lit 4295033344), (nat_lit 12)), ((nat_lit 268501504), (nat_lit 12)), ((nat_lit
  16843264), (nat_lit 12)), ((nat_lit 4294971904), (nat_lit 12)), ((nat_lit 268440064), (nat_lit
  12)), ((nat_lit 16781824), (nat_lit 12)), ((nat_lit 1053184), (nat_lit 12)), ((nat_lit 70144),
  (nat_lit 12)), ((nat_lit 34603024), (nat_lit 12)), ((nat_lit 4297064464), (nat_lit 12)),
  ((nat_lit 18874384), (nat_lit 12)), ((nat_lit 33619984), (nat_lit 12)), ((nat_lit 4296081424),
  (nat_lit 12)), ((nat_lit 17891344), (nat_lit 12)), ((nat_lit 2162704), (nat_lit 12)), ((nat_lit
  4295098384), (nat_lit 12)), ((nat_lit 16908304), (nat_lit 12)), ((nat_lit 1179664), (nat_lit
  12)), ((nat_lit 33558544), (nat_lit 12)), ((nat_lit 4296019984), (nat_lit 12)), ((nat_lit
  17829904), (nat_lit 12)), ((nat_lit 2101264), (nat_lit 12)), ((nat_lit 4295036944), (nat_lit
  12)), ((nat_lit 16846864), (nat_lit 12)), ((nat_lit 1118224), (nat_lit 12)), ((nat_lit
  4294975504), (nat_lit 12)), ((nat_lit 16785424), (nat_lit 12)), ((nat_lit 1056784), (nat_lit
  12)), ((nat_lit 4296016144), (nat_lit 12)), ((nat_lit 17826064), (nat_lit 12)), ((nat_lit
  2097424), (nat_lit 12)), ((nat_lit 4295033104), (nat_lit 12)), ((nat_lit 16843024), (nat_lit
  12)), ((nat_lit 1114384), (nat_lit 12)), ((nat_lit 131344), (nat_lit 12)), ((nat_lit
  4294971664), (nat_lit 12)), ((nat_lit 16781584), (nat_lit 12)), ((nat_lit 1052944), (nat_lit
  12)), ((nat_lit 69904), (nat_lit 12)), ((nat_lit 8464), (nat_lit 12)), ((nat_lit 1049104),
  (nat_lit 12)), ((nat_lit 66064), (nat_lit 12)), ((nat_lit 4624), (nat_lit 12)), ((nat_lit
  4831838209), (nat_lit 12)), ((nat_lit 553648129), (nat_lit 12)), ((nat_lit 301989889), (nat_lit
  12)), ((nat_lit 537919489), (nat_lit 12)), ((nat_lit 286261249), (nat_lit 12)), ((nat_lit
  270532609), (nat_lit 12)), ((nat_lit 4563468289), (nat_lit 12)), ((nat_lit 285278209), (nat_lit
  12)), ((nat_lit 33619969), (nat_lit 12)), ((nat_lit 269549569), (nat_lit 12)), ((nat_lit
  17891329), (nat_lit 12)), ((nat_lit 2162689), (nat_lit 12)), ((nat_lit 4295098369), (nat_lit
  12)), ((nat_lit 16908289), (nat_lit 12)), ((nat_lit 1179649), (nat_lit 12)), ((nat_lit
  4563403009), (nat_lit 12)), ((nat_lit 536871169), (nat_lit 12)), ((nat_lit 285212929), (nat_lit
  12)), ((nat_lit 33554689), (nat_lit 12)), ((nat_lit 269484289), (nat_lit 12)), ((nat_lit
  17826049), (nat_lit 12)), ((nat_lit 2097409), (nat_lit 12)), ((nat_lit 4295033089), (nat_lit
  12)), ((nat_lit 268501249), (nat_lit 12)), ((nat_lit 16843009), (nat_lit 12)), ((nat_lit
  1114369), (nat_lit 12)), ((nat_lit 131329), (nat_lit 12)), ((nat_lit 4294967809), (nat_lit 12)),
  ((nat_lit 268435969), (nat_lit 12)), ((nat_lit 16777729), (nat_lit 12)), ((nat_lit 1049089),
  (nat_lit 12)), ((nat_lit 66049), (nat_lit 12)), ((nat_lit 33554449), (nat_lit 12)), ((nat_lit
  17825809), (nat_lit 12)), ((nat_lit 2097169), (nat_lit 12)), ((nat_lit 4294967569), (nat_lit
  12)), ((nat_lit 16777489), (nat_lit 12)), ((nat_lit 1048849), (nat_lit 12)), ((nat_lit 529),
  (nat_lit 12))]

theorem sec11 : tau11.sectorOk 9 Ds11 := by
  unfold GaussCert.Tab.sectorOk
  decide +kernel

/-- The faces of the sector 11 with their classes. -/
noncomputable def faces11 : FaceTree 3 := (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 23) cert2 [(nat_lit 0),
  (nat_lit 1), (nat_lit 4), (nat_lit 2)] [(nat_lit 3), (nat_lit 5), (nat_lit 6), (nat_lit 7),
  (nat_lit 8)] .leaf) (nat_lit 28) cert0 [(nat_lit 2), (nat_lit 3), (nat_lit 4)] [(nat_lit 0),
  (nat_lit 1), (nat_lit 5), (nat_lit 6), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 29) cert1
  [(nat_lit 0), (nat_lit 3), (nat_lit 2), (nat_lit 4)] [(nat_lit 1), (nat_lit 5), (nat_lit 6),
  (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 30) cert4 [(nat_lit 1), (nat_lit 3), (nat_lit
  4), (nat_lit 2)] [(nat_lit 0), (nat_lit 5), (nat_lit 6), (nat_lit 7), (nat_lit 8)] .leaf))
  (nat_lit 31) cert10 [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 4), (nat_lit 2)] [(nat_lit
  5), (nat_lit 6), (nat_lit 7), (nat_lit 8)] (.node (.node (.node .leaf (nat_lit 39) cert5
  [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 5)] [(nat_lit 3), (nat_lit 4), (nat_lit 6),
  (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 44) cert0 [(nat_lit 2), (nat_lit 3), (nat_lit 5)]
  [(nat_lit 0), (nat_lit 1), (nat_lit 4), (nat_lit 6), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit
  45) cert1 [(nat_lit 0), (nat_lit 3), (nat_lit 2), (nat_lit 5)] [(nat_lit 1), (nat_lit 4),
  (nat_lit 6), (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 46) cert7 [(nat_lit 1), (nat_lit
  2), (nat_lit 3), (nat_lit 5)] [(nat_lit 0), (nat_lit 4), (nat_lit 6), (nat_lit 7), (nat_lit 8)]
  .leaf))) (nat_lit 47) cert16 [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 2), (nat_lit 5)]
  [(nat_lit 4), (nat_lit 6), (nat_lit 7), (nat_lit 8)] (.node (.node (.node (.node .leaf (nat_lit
  51) cert2 [(nat_lit 0), (nat_lit 1), (nat_lit 4), (nat_lit 5)] [(nat_lit 2), (nat_lit 3),
  (nat_lit 6), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 55) cert21 [(nat_lit 4), (nat_lit 0),
  (nat_lit 1), (nat_lit 2), (nat_lit 5)] [(nat_lit 3), (nat_lit 6), (nat_lit 7), (nat_lit 8)]
  .leaf) (nat_lit 56) cert0 [(nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 1),
  (nat_lit 2), (nat_lit 6), (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 57) cert1 [(nat_lit
  0), (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 1), (nat_lit 2), (nat_lit 6), (nat_lit 7),
  (nat_lit 8)] .leaf)) (nat_lit 58) cert4 [(nat_lit 1), (nat_lit 3), (nat_lit 4), (nat_lit 5)]
  [(nat_lit 0), (nat_lit 2), (nat_lit 6), (nat_lit 7), (nat_lit 8)] (.node (.node (.node .leaf
  (nat_lit 59) cert10 [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 4), (nat_lit 5)] [(nat_lit
  2), (nat_lit 6), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 60) cert6 [(nat_lit 2), (nat_lit 4),
  (nat_lit 5), (nat_lit 3)] [(nat_lit 0), (nat_lit 1), (nat_lit 6), (nat_lit 7), (nat_lit 8)]
  .leaf) (nat_lit 61) cert17 [(nat_lit 0), (nat_lit 3), (nat_lit 2), (nat_lit 4), (nat_lit 5)]
  [(nat_lit 1), (nat_lit 6), (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 62) cert27 [(nat_lit
  4), (nat_lit 1), (nat_lit 2), (nat_lit 5), (nat_lit 3)] [(nat_lit 0), (nat_lit 6), (nat_lit 7),
  (nat_lit 8)] .leaf)))) (nat_lit 63) cert44 [(nat_lit 0), (nat_lit 3), (nat_lit 4), (nat_lit 1),
  (nat_lit 2), (nat_lit 5)] [(nat_lit 6), (nat_lit 7), (nat_lit 8)] (.node (.node (.node (.node
  (.node .leaf (nat_lit 76) cert0 [(nat_lit 2), (nat_lit 3), (nat_lit 6)] [(nat_lit 0), (nat_lit
  1), (nat_lit 4), (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 77) cert1 [(nat_lit 0),
  (nat_lit 3), (nat_lit 2), (nat_lit 6)] [(nat_lit 1), (nat_lit 4), (nat_lit 5), (nat_lit 7),
  (nat_lit 8)] .leaf) (nat_lit 78) cert4 [(nat_lit 1), (nat_lit 2), (nat_lit 6), (nat_lit 3)]
  [(nat_lit 0), (nat_lit 4), (nat_lit 5), (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 79)
  cert13 [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 2), (nat_lit 6)] [(nat_lit 4), (nat_lit
  5), (nat_lit 7), (nat_lit 8)] .leaf)) (nat_lit 83) cert2 [(nat_lit 0), (nat_lit 1), (nat_lit 4),
  (nat_lit 6)] [(nat_lit 2), (nat_lit 3), (nat_lit 5), (nat_lit 7), (nat_lit 8)] (.node (.node
  (.node .leaf (nat_lit 84) cert0 [(nat_lit 2), (nat_lit 4), (nat_lit 6)] [(nat_lit 0), (nat_lit
  1), (nat_lit 3), (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 85) cert7 [(nat_lit 0),
  (nat_lit 2), (nat_lit 4), (nat_lit 6)] [(nat_lit 1), (nat_lit 3), (nat_lit 5), (nat_lit 7),
  (nat_lit 8)] .leaf) (nat_lit 86) cert4 [(nat_lit 1), (nat_lit 2), (nat_lit 6), (nat_lit 4)]
  [(nat_lit 0), (nat_lit 3), (nat_lit 5), (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 87)
  cert22 [(nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 6), (nat_lit 4)] [(nat_lit 3), (nat_lit
  5), (nat_lit 7), (nat_lit 8)] .leaf))) (nat_lit 88) cert0 [(nat_lit 3), (nat_lit 4), (nat_lit
  6)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 5), (nat_lit 7), (nat_lit 8)] (.node (.node
  (.node (.node .leaf (nat_lit 89) cert1 [(nat_lit 0), (nat_lit 3), (nat_lit 4), (nat_lit 6)]
  [(nat_lit 1), (nat_lit 2), (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 90) cert4
  [(nat_lit 1), (nat_lit 3), (nat_lit 4), (nat_lit 6)] [(nat_lit 0), (nat_lit 2), (nat_lit 5),
  (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 91) cert10 [(nat_lit 0), (nat_lit 3), (nat_lit 1),
  (nat_lit 4), (nat_lit 6)] [(nat_lit 2), (nat_lit 5), (nat_lit 7), (nat_lit 8)] (.node .leaf
  (nat_lit 92) cert8 [(nat_lit 2), (nat_lit 3), (nat_lit 4), (nat_lit 6)] [(nat_lit 0), (nat_lit
  1), (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf)) (nat_lit 93) cert23 [(nat_lit 0), (nat_lit
  3), (nat_lit 2), (nat_lit 4), (nat_lit 6)] [(nat_lit 1), (nat_lit 5), (nat_lit 7), (nat_lit 8)]
  (.node (.node (.node .leaf (nat_lit 94) cert28 [(nat_lit 1), (nat_lit 2), (nat_lit 3), (nat_lit
  4), (nat_lit 6)] [(nat_lit 0), (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 95) cert45
  [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 4), (nat_lit 2), (nat_lit 6)] [(nat_lit 5),
  (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 100) cert0 [(nat_lit 2), (nat_lit 5), (nat_lit 6)]
  [(nat_lit 0), (nat_lit 1), (nat_lit 3), (nat_lit 4), (nat_lit 7), (nat_lit 8)] (.node .leaf
  (nat_lit 101) cert4 [(nat_lit 0), (nat_lit 5), (nat_lit 6), (nat_lit 2)] [(nat_lit 1), (nat_lit
  3), (nat_lit 4), (nat_lit 7), (nat_lit 8)] .leaf))))) (nat_lit 102) cert4 [(nat_lit 1), (nat_lit
  2), (nat_lit 6), (nat_lit 5)] [(nat_lit 0), (nat_lit 3), (nat_lit 4), (nat_lit 7), (nat_lit 8)]
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 103) cert24 [(nat_lit 6), (nat_lit 0),
  (nat_lit 1), (nat_lit 2), (nat_lit 5)] [(nat_lit 3), (nat_lit 4), (nat_lit 7), (nat_lit 8)]
  .leaf) (nat_lit 108) cert6 [(nat_lit 3), (nat_lit 5), (nat_lit 6), (nat_lit 2)] [(nat_lit 0),
  (nat_lit 1), (nat_lit 4), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 109) cert14 [(nat_lit 0),
  (nat_lit 3), (nat_lit 5), (nat_lit 6), (nat_lit 2)] [(nat_lit 1), (nat_lit 4), (nat_lit 7),
  (nat_lit 8)] (.node .leaf (nat_lit 110) cert27 [(nat_lit 6), (nat_lit 1), (nat_lit 3), (nat_lit
  5), (nat_lit 2)] [(nat_lit 0), (nat_lit 4), (nat_lit 7), (nat_lit 8)] .leaf)) (nat_lit 111)
  cert46 [(nat_lit 0), (nat_lit 3), (nat_lit 6), (nat_lit 5), (nat_lit 1), (nat_lit 2)] [(nat_lit
  4), (nat_lit 7), (nat_lit 8)] (.node (.node (.node .leaf (nat_lit 112) cert0 [(nat_lit 4),
  (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3), (nat_lit 7),
  (nat_lit 8)] .leaf) (nat_lit 113) cert4 [(nat_lit 0), (nat_lit 5), (nat_lit 6), (nat_lit 4)]
  [(nat_lit 1), (nat_lit 2), (nat_lit 3), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 114) cert7
  [(nat_lit 1), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 2), (nat_lit 3),
  (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 115) cert22 [(nat_lit 0), (nat_lit 1), (nat_lit
  5), (nat_lit 6), (nat_lit 4)] [(nat_lit 2), (nat_lit 3), (nat_lit 7), (nat_lit 8)] .leaf)))
  (nat_lit 116) cert6 [(nat_lit 2), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit
  1), (nat_lit 3), (nat_lit 7), (nat_lit 8)] (.node (.node (.node (.node .leaf (nat_lit 117)
  cert27 [(nat_lit 5), (nat_lit 0), (nat_lit 2), (nat_lit 4), (nat_lit 6)] [(nat_lit 1), (nat_lit
  3), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 118) cert27 [(nat_lit 2), (nat_lit 1), (nat_lit
  4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 3), (nat_lit 7), (nat_lit 8)] .leaf)
  (nat_lit 119) cert56 [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 5), (nat_lit 4), (nat_lit
  6)] [(nat_lit 3), (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 120) cert6 [(nat_lit 3),
  (nat_lit 5), (nat_lit 6), (nat_lit 4)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 7),
  (nat_lit 8)] .leaf)) (nat_lit 121) cert14 [(nat_lit 0), (nat_lit 3), (nat_lit 5), (nat_lit 6),
  (nat_lit 4)] [(nat_lit 1), (nat_lit 2), (nat_lit 7), (nat_lit 8)] (.node (.node (.node .leaf
  (nat_lit 122) cert27 [(nat_lit 3), (nat_lit 1), (nat_lit 5), (nat_lit 6), (nat_lit 4)] [(nat_lit
  0), (nat_lit 2), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 123) cert39 [(nat_lit 0), (nat_lit
  3), (nat_lit 1), (nat_lit 5), (nat_lit 6), (nat_lit 4)] [(nat_lit 2), (nat_lit 7), (nat_lit 8)]
  .leaf) (nat_lit 124) cert30 [(nat_lit 5), (nat_lit 2), (nat_lit 3), (nat_lit 6), (nat_lit 4)]
  [(nat_lit 0), (nat_lit 1), (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 125) cert52 [(nat_lit
  0), (nat_lit 3), (nat_lit 5), (nat_lit 6), (nat_lit 2), (nat_lit 4)] [(nat_lit 1), (nat_lit 7),
  (nat_lit 8)] .leaf)))) (nat_lit 126) cert60 [(nat_lit 1), (nat_lit 5), (nat_lit 2), (nat_lit 3),
  (nat_lit 6), (nat_lit 4)] [(nat_lit 0), (nat_lit 7), (nat_lit 8)] (.node (.node (.node (.node
  (.node .leaf (nat_lit 127) cert75 [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 5), (nat_lit
  6), (nat_lit 4), (nat_lit 2)] [(nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 140) cert0 [(nat_lit
  2), (nat_lit 3), (nat_lit 7)] [(nat_lit 0), (nat_lit 1), (nat_lit 4), (nat_lit 5), (nat_lit 6),
  (nat_lit 8)] .leaf) (nat_lit 141) cert1 [(nat_lit 0), (nat_lit 3), (nat_lit 2), (nat_lit 7)]
  [(nat_lit 1), (nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 8)] (.node .leaf (nat_lit 142)
  cert1 [(nat_lit 1), (nat_lit 7), (nat_lit 2), (nat_lit 3)] [(nat_lit 0), (nat_lit 4), (nat_lit
  5), (nat_lit 6), (nat_lit 8)] .leaf)) (nat_lit 143) cert9 [(nat_lit 0), (nat_lit 1), (nat_lit
  7), (nat_lit 3), (nat_lit 2)] [(nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 8)] (.node (.node
  (.node .leaf (nat_lit 148) cert0 [(nat_lit 2), (nat_lit 4), (nat_lit 7)] [(nat_lit 0), (nat_lit
  1), (nat_lit 3), (nat_lit 5), (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit 149) cert4 [(nat_lit 0),
  (nat_lit 4), (nat_lit 7), (nat_lit 2)] [(nat_lit 1), (nat_lit 3), (nat_lit 5), (nat_lit 6),
  (nat_lit 8)] .leaf) (nat_lit 150) cert1 [(nat_lit 1), (nat_lit 7), (nat_lit 2), (nat_lit 4)]
  [(nat_lit 0), (nat_lit 3), (nat_lit 5), (nat_lit 6), (nat_lit 8)] (.node .leaf (nat_lit 151)
  cert10 [(nat_lit 1), (nat_lit 7), (nat_lit 0), (nat_lit 4), (nat_lit 2)] [(nat_lit 3), (nat_lit
  5), (nat_lit 6), (nat_lit 8)] .leaf))) (nat_lit 156) cert6 [(nat_lit 3), (nat_lit 4), (nat_lit
  7), (nat_lit 2)] [(nat_lit 0), (nat_lit 1), (nat_lit 5), (nat_lit 6), (nat_lit 8)] (.node (.node
  (.node (.node .leaf (nat_lit 157) cert14 [(nat_lit 0), (nat_lit 3), (nat_lit 4), (nat_lit 7),
  (nat_lit 2)] [(nat_lit 1), (nat_lit 5), (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit 158) cert14
  [(nat_lit 1), (nat_lit 7), (nat_lit 3), (nat_lit 4), (nat_lit 2)] [(nat_lit 0), (nat_lit 5),
  (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit 159) cert32 [(nat_lit 0), (nat_lit 1), (nat_lit 7),
  (nat_lit 3), (nat_lit 4), (nat_lit 2)] [(nat_lit 5), (nat_lit 6), (nat_lit 8)] (.node .leaf
  (nat_lit 164) cert0 [(nat_lit 2), (nat_lit 5), (nat_lit 7)] [(nat_lit 0), (nat_lit 1), (nat_lit
  3), (nat_lit 4), (nat_lit 6), (nat_lit 8)] .leaf)) (nat_lit 165) cert7 [(nat_lit 0), (nat_lit
  2), (nat_lit 5), (nat_lit 7)] [(nat_lit 1), (nat_lit 3), (nat_lit 4), (nat_lit 6), (nat_lit 8)]
  (.node (.node .leaf (nat_lit 166) cert1 [(nat_lit 1), (nat_lit 7), (nat_lit 2), (nat_lit 5)]
  [(nat_lit 0), (nat_lit 3), (nat_lit 4), (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit 167) cert16
  [(nat_lit 1), (nat_lit 7), (nat_lit 0), (nat_lit 2), (nat_lit 5)] [(nat_lit 3), (nat_lit 4),
  (nat_lit 6), (nat_lit 8)] (.node .leaf (nat_lit 168) cert0 [(nat_lit 3), (nat_lit 5), (nat_lit
  7)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 4), (nat_lit 6), (nat_lit 8)] .leaf))))))
  (nat_lit 169) cert1 [(nat_lit 0), (nat_lit 3), (nat_lit 5), (nat_lit 7)] [(nat_lit 1), (nat_lit
  2), (nat_lit 4), (nat_lit 6), (nat_lit 8)] (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 170) cert1 [(nat_lit 1), (nat_lit 7), (nat_lit 3), (nat_lit 5)] [(nat_lit 0),
  (nat_lit 2), (nat_lit 4), (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit 171) cert9 [(nat_lit 0),
  (nat_lit 1), (nat_lit 7), (nat_lit 3), (nat_lit 5)] [(nat_lit 2), (nat_lit 4), (nat_lit 6),
  (nat_lit 8)] .leaf) (nat_lit 172) cert8 [(nat_lit 2), (nat_lit 3), (nat_lit 5), (nat_lit 7)]
  [(nat_lit 0), (nat_lit 1), (nat_lit 4), (nat_lit 6), (nat_lit 8)] (.node .leaf (nat_lit 173)
  cert23 [(nat_lit 0), (nat_lit 3), (nat_lit 2), (nat_lit 5), (nat_lit 7)] [(nat_lit 1), (nat_lit
  4), (nat_lit 6), (nat_lit 8)] .leaf)) (nat_lit 174) cert23 [(nat_lit 1), (nat_lit 7), (nat_lit
  2), (nat_lit 3), (nat_lit 5)] [(nat_lit 0), (nat_lit 4), (nat_lit 6), (nat_lit 8)] (.node (.node
  (.node .leaf (nat_lit 175) cert37 [(nat_lit 0), (nat_lit 1), (nat_lit 7), (nat_lit 3), (nat_lit
  2), (nat_lit 5)] [(nat_lit 4), (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit 176) cert0 [(nat_lit
  4), (nat_lit 5), (nat_lit 7)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3), (nat_lit 6),
  (nat_lit 8)] .leaf) (nat_lit 177) cert4 [(nat_lit 0), (nat_lit 4), (nat_lit 7), (nat_lit 5)]
  [(nat_lit 1), (nat_lit 2), (nat_lit 3), (nat_lit 6), (nat_lit 8)] (.node .leaf (nat_lit 178)
  cert1 [(nat_lit 1), (nat_lit 7), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 2), (nat_lit
  3), (nat_lit 6), (nat_lit 8)] .leaf))) (nat_lit 179) cert10 [(nat_lit 1), (nat_lit 7), (nat_lit
  0), (nat_lit 4), (nat_lit 5)] [(nat_lit 2), (nat_lit 3), (nat_lit 6), (nat_lit 8)] (.node (.node
  (.node (.node .leaf (nat_lit 180) cert6 [(nat_lit 2), (nat_lit 4), (nat_lit 5), (nat_lit 7)]
  [(nat_lit 0), (nat_lit 1), (nat_lit 3), (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit 181) cert27
  [(nat_lit 4), (nat_lit 0), (nat_lit 2), (nat_lit 5), (nat_lit 7)] [(nat_lit 1), (nat_lit 3),
  (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit 182) cert17 [(nat_lit 1), (nat_lit 7), (nat_lit 2),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 3), (nat_lit 6), (nat_lit 8)] (.node .leaf
  (nat_lit 183) cert44 [(nat_lit 1), (nat_lit 7), (nat_lit 4), (nat_lit 0), (nat_lit 2), (nat_lit
  5)] [(nat_lit 3), (nat_lit 6), (nat_lit 8)] .leaf)) (nat_lit 184) cert6 [(nat_lit 3), (nat_lit
  4), (nat_lit 7), (nat_lit 5)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 6), (nat_lit 8)]
  (.node (.node (.node .leaf (nat_lit 185) cert14 [(nat_lit 0), (nat_lit 3), (nat_lit 4), (nat_lit
  7), (nat_lit 5)] [(nat_lit 1), (nat_lit 2), (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit 186)
  cert14 [(nat_lit 1), (nat_lit 7), (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit
  2), (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit 187) cert32 [(nat_lit 0), (nat_lit 1), (nat_lit
  7), (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 2), (nat_lit 6), (nat_lit 8)] (.node .leaf
  (nat_lit 188) cert30 [(nat_lit 4), (nat_lit 2), (nat_lit 3), (nat_lit 7), (nat_lit 5)] [(nat_lit
  0), (nat_lit 1), (nat_lit 6), (nat_lit 8)] .leaf)))) (nat_lit 189) cert52 [(nat_lit 0), (nat_lit
  3), (nat_lit 4), (nat_lit 7), (nat_lit 2), (nat_lit 5)] [(nat_lit 1), (nat_lit 6), (nat_lit 8)]
  (.node (.node (.node (.node (.node .leaf (nat_lit 190) cert52 [(nat_lit 1), (nat_lit 7),
  (nat_lit 4), (nat_lit 3), (nat_lit 2), (nat_lit 5)] [(nat_lit 0), (nat_lit 6), (nat_lit 8)]
  .leaf) (nat_lit 191) cert67 [(nat_lit 0), (nat_lit 1), (nat_lit 7), (nat_lit 3), (nat_lit 4),
  (nat_lit 2), (nat_lit 5)] [(nat_lit 6), (nat_lit 8)] .leaf) (nat_lit 200) cert0 [(nat_lit 3),
  (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 4), (nat_lit 5),
  (nat_lit 8)] (.node .leaf (nat_lit 201) cert1 [(nat_lit 0), (nat_lit 3), (nat_lit 6), (nat_lit
  7)] [(nat_lit 1), (nat_lit 2), (nat_lit 4), (nat_lit 5), (nat_lit 8)] .leaf)) (nat_lit 202)
  cert1 [(nat_lit 1), (nat_lit 7), (nat_lit 3), (nat_lit 6)] [(nat_lit 0), (nat_lit 2), (nat_lit
  4), (nat_lit 5), (nat_lit 8)] (.node (.node (.node .leaf (nat_lit 203) cert9 [(nat_lit 0),
  (nat_lit 1), (nat_lit 7), (nat_lit 3), (nat_lit 6)] [(nat_lit 2), (nat_lit 4), (nat_lit 5),
  (nat_lit 8)] .leaf) (nat_lit 204) cert6 [(nat_lit 2), (nat_lit 6), (nat_lit 7), (nat_lit 3)]
  [(nat_lit 0), (nat_lit 1), (nat_lit 4), (nat_lit 5), (nat_lit 8)] .leaf) (nat_lit 205) cert17
  [(nat_lit 0), (nat_lit 3), (nat_lit 2), (nat_lit 6), (nat_lit 7)] [(nat_lit 1), (nat_lit 4),
  (nat_lit 5), (nat_lit 8)] (.node .leaf (nat_lit 206) cert14 [(nat_lit 1), (nat_lit 7), (nat_lit
  2), (nat_lit 6), (nat_lit 3)] [(nat_lit 0), (nat_lit 4), (nat_lit 5), (nat_lit 8)] .leaf)))
  (nat_lit 207) cert33 [(nat_lit 1), (nat_lit 7), (nat_lit 0), (nat_lit 3), (nat_lit 2), (nat_lit
  6)] [(nat_lit 4), (nat_lit 5), (nat_lit 8)] (.node (.node (.node (.node .leaf (nat_lit 208)
  cert0 [(nat_lit 4), (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit
  3), (nat_lit 5), (nat_lit 8)] .leaf) (nat_lit 209) cert4 [(nat_lit 0), (nat_lit 4), (nat_lit 7),
  (nat_lit 6)] [(nat_lit 1), (nat_lit 2), (nat_lit 3), (nat_lit 5), (nat_lit 8)] .leaf) (nat_lit
  210) cert1 [(nat_lit 1), (nat_lit 7), (nat_lit 4), (nat_lit 6)] [(nat_lit 0), (nat_lit 2),
  (nat_lit 3), (nat_lit 5), (nat_lit 8)] (.node .leaf (nat_lit 211) cert10 [(nat_lit 1), (nat_lit
  7), (nat_lit 0), (nat_lit 4), (nat_lit 6)] [(nat_lit 2), (nat_lit 3), (nat_lit 5), (nat_lit 8)]
  .leaf)) (nat_lit 212) cert6 [(nat_lit 2), (nat_lit 6), (nat_lit 7), (nat_lit 4)] [(nat_lit 0),
  (nat_lit 1), (nat_lit 3), (nat_lit 5), (nat_lit 8)] (.node (.node (.node .leaf (nat_lit 213)
  cert27 [(nat_lit 7), (nat_lit 0), (nat_lit 2), (nat_lit 6), (nat_lit 4)] [(nat_lit 1), (nat_lit
  3), (nat_lit 5), (nat_lit 8)] .leaf) (nat_lit 214) cert14 [(nat_lit 1), (nat_lit 7), (nat_lit
  2), (nat_lit 6), (nat_lit 4)] [(nat_lit 0), (nat_lit 3), (nat_lit 5), (nat_lit 8)] .leaf)
  (nat_lit 215) cert39 [(nat_lit 1), (nat_lit 7), (nat_lit 0), (nat_lit 2), (nat_lit 6), (nat_lit
  4)] [(nat_lit 3), (nat_lit 5), (nat_lit 8)] (.node .leaf (nat_lit 216) cert6 [(nat_lit 3),
  (nat_lit 4), (nat_lit 7), (nat_lit 6)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 5),
  (nat_lit 8)] .leaf))))) (nat_lit 217) cert14 [(nat_lit 0), (nat_lit 3), (nat_lit 4), (nat_lit
  7), (nat_lit 6)] [(nat_lit 1), (nat_lit 2), (nat_lit 5), (nat_lit 8)] (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 218) cert14 [(nat_lit 1), (nat_lit 7), (nat_lit 3), (nat_lit
  4), (nat_lit 6)] [(nat_lit 0), (nat_lit 2), (nat_lit 5), (nat_lit 8)] .leaf) (nat_lit 219)
  cert32 [(nat_lit 0), (nat_lit 1), (nat_lit 7), (nat_lit 3), (nat_lit 4), (nat_lit 6)] [(nat_lit
  2), (nat_lit 5), (nat_lit 8)] .leaf) (nat_lit 220) cert30 [(nat_lit 7), (nat_lit 2), (nat_lit
  3), (nat_lit 4), (nat_lit 6)] [(nat_lit 0), (nat_lit 1), (nat_lit 5), (nat_lit 8)] (.node .leaf
  (nat_lit 221) cert52 [(nat_lit 0), (nat_lit 3), (nat_lit 7), (nat_lit 4), (nat_lit 2), (nat_lit
  6)] [(nat_lit 1), (nat_lit 5), (nat_lit 8)] .leaf)) (nat_lit 222) cert50 [(nat_lit 1), (nat_lit
  7), (nat_lit 2), (nat_lit 3), (nat_lit 4), (nat_lit 6)] [(nat_lit 0), (nat_lit 5), (nat_lit 8)]
  (.node (.node (.node .leaf (nat_lit 223) cert64 [(nat_lit 1), (nat_lit 7), (nat_lit 0), (nat_lit
  3), (nat_lit 4), (nat_lit 2), (nat_lit 6)] [(nat_lit 5), (nat_lit 8)] .leaf) (nat_lit 224) cert0
  [(nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 8)] .leaf) (nat_lit 225) cert4 [(nat_lit 0), (nat_lit 5), (nat_lit 6),
  (nat_lit 7)] [(nat_lit 1), (nat_lit 2), (nat_lit 3), (nat_lit 4), (nat_lit 8)] (.node .leaf
  (nat_lit 226) cert1 [(nat_lit 1), (nat_lit 7), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit
  2), (nat_lit 3), (nat_lit 4), (nat_lit 8)] .leaf))) (nat_lit 227) cert13 [(nat_lit 1), (nat_lit
  7), (nat_lit 0), (nat_lit 5), (nat_lit 6)] [(nat_lit 2), (nat_lit 3), (nat_lit 4), (nat_lit 8)]
  (.node (.node (.node (.node .leaf (nat_lit 228) cert6 [(nat_lit 2), (nat_lit 6), (nat_lit 7),
  (nat_lit 5)] [(nat_lit 0), (nat_lit 1), (nat_lit 3), (nat_lit 4), (nat_lit 8)] .leaf) (nat_lit
  229) cert27 [(nat_lit 6), (nat_lit 0), (nat_lit 2), (nat_lit 7), (nat_lit 5)] [(nat_lit 1),
  (nat_lit 3), (nat_lit 4), (nat_lit 8)] .leaf) (nat_lit 230) cert14 [(nat_lit 1), (nat_lit 7),
  (nat_lit 2), (nat_lit 6), (nat_lit 5)] [(nat_lit 0), (nat_lit 3), (nat_lit 4), (nat_lit 8)]
  (.node .leaf (nat_lit 231) cert46 [(nat_lit 1), (nat_lit 7), (nat_lit 6), (nat_lit 2), (nat_lit
  0), (nat_lit 5)] [(nat_lit 3), (nat_lit 4), (nat_lit 8)] .leaf)) (nat_lit 232) cert6 [(nat_lit
  3), (nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 4),
  (nat_lit 8)] (.node (.node (.node .leaf (nat_lit 233) cert14 [(nat_lit 0), (nat_lit 3), (nat_lit
  5), (nat_lit 6), (nat_lit 7)] [(nat_lit 1), (nat_lit 2), (nat_lit 4), (nat_lit 8)] .leaf)
  (nat_lit 234) cert17 [(nat_lit 1), (nat_lit 7), (nat_lit 3), (nat_lit 5), (nat_lit 6)] [(nat_lit
  0), (nat_lit 2), (nat_lit 4), (nat_lit 8)] .leaf) (nat_lit 235) cert33 [(nat_lit 0), (nat_lit
  3), (nat_lit 1), (nat_lit 7), (nat_lit 5), (nat_lit 6)] [(nat_lit 2), (nat_lit 4), (nat_lit 8)]
  (.node .leaf (nat_lit 236) cert30 [(nat_lit 6), (nat_lit 2), (nat_lit 3), (nat_lit 5), (nat_lit
  7)] [(nat_lit 0), (nat_lit 1), (nat_lit 4), (nat_lit 8)] .leaf)))) (nat_lit 237) cert52
  [(nat_lit 0), (nat_lit 3), (nat_lit 6), (nat_lit 5), (nat_lit 2), (nat_lit 7)] [(nat_lit 1),
  (nat_lit 4), (nat_lit 8)] (.node (.node (.node (.node (.node .leaf (nat_lit 238) cert52
  [(nat_lit 1), (nat_lit 7), (nat_lit 6), (nat_lit 2), (nat_lit 3), (nat_lit 5)] [(nat_lit 0),
  (nat_lit 4), (nat_lit 8)] .leaf) (nat_lit 239) cert68 [(nat_lit 0), (nat_lit 1), (nat_lit 3),
  (nat_lit 7), (nat_lit 6), (nat_lit 2), (nat_lit 5)] [(nat_lit 4), (nat_lit 8)] .leaf) (nat_lit
  240) cert8 [(nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 1),
  (nat_lit 2), (nat_lit 3), (nat_lit 8)] (.node .leaf (nat_lit 241) cert28 [(nat_lit 0), (nat_lit
  4), (nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 1), (nat_lit 2), (nat_lit 3), (nat_lit 8)]
  .leaf)) (nat_lit 242) cert23 [(nat_lit 1), (nat_lit 7), (nat_lit 4), (nat_lit 5), (nat_lit 6)]
  [(nat_lit 0), (nat_lit 2), (nat_lit 3), (nat_lit 8)] (.node (.node (.node .leaf (nat_lit 243)
  cert45 [(nat_lit 1), (nat_lit 7), (nat_lit 0), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit
  2), (nat_lit 3), (nat_lit 8)] .leaf) (nat_lit 244) cert30 [(nat_lit 2), (nat_lit 4), (nat_lit
  6), (nat_lit 7), (nat_lit 5)] [(nat_lit 0), (nat_lit 1), (nat_lit 3), (nat_lit 8)] .leaf)
  (nat_lit 245) cert60 [(nat_lit 0), (nat_lit 2), (nat_lit 4), (nat_lit 6), (nat_lit 7), (nat_lit
  5)] [(nat_lit 1), (nat_lit 3), (nat_lit 8)] (.node .leaf (nat_lit 246) cert52 [(nat_lit 1),
  (nat_lit 7), (nat_lit 2), (nat_lit 6), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 3),
  (nat_lit 8)] .leaf))) (nat_lit 247) cert75 [(nat_lit 1), (nat_lit 7), (nat_lit 0), (nat_lit 2),
  (nat_lit 6), (nat_lit 4), (nat_lit 5)] [(nat_lit 3), (nat_lit 8)] (.node (.node (.node (.node
  .leaf (nat_lit 248) cert30 [(nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 7)]
  [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 8)] .leaf) (nat_lit 249) cert50 [(nat_lit 0),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 1), (nat_lit 2),
  (nat_lit 8)] .leaf) (nat_lit 250) cert52 [(nat_lit 1), (nat_lit 7), (nat_lit 3), (nat_lit 4),
  (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 2), (nat_lit 8)] (.node .leaf (nat_lit 251)
  cert64 [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 7), (nat_lit 4), (nat_lit 5), (nat_lit
  6)] [(nat_lit 2), (nat_lit 8)] .leaf)) (nat_lit 252) cert61 [(nat_lit 2), (nat_lit 3), (nat_lit
  4), (nat_lit 6), (nat_lit 5), (nat_lit 7)] [(nat_lit 0), (nat_lit 1), (nat_lit 8)] (.node (.node
  .leaf (nat_lit 253) cert80 [(nat_lit 0), (nat_lit 3), (nat_lit 4), (nat_lit 6), (nat_lit 7),
  (nat_lit 5), (nat_lit 2)] [(nat_lit 1), (nat_lit 8)] .leaf) (nat_lit 254) cert80 [(nat_lit 1),
  (nat_lit 7), (nat_lit 2), (nat_lit 3), (nat_lit 6), (nat_lit 4), (nat_lit 5)] [(nat_lit 0),
  (nat_lit 8)] (.node .leaf (nat_lit 255) cert85 [(nat_lit 0), (nat_lit 1), (nat_lit 3), (nat_lit
  7), (nat_lit 4), (nat_lit 6), (nat_lit 2), (nat_lit 5)] [(nat_lit 8)] .leaf)))))))

theorem okFaces11 : faces11.ok 8 9 Ds11 = true := by decide +kernel

/-- **The pole orders of the labels of the sector 11**, for `d → 4` and locally uniformly in `t >
  0`. -/
theorem isBigO11 {κ p : ℕ} (h : faces11.bound 11 κ p = true) {l : Filter ℝ} (hl : l ≤ 𝓝 4)
    (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (fun x : ℝ × ℝ => prob.value x.1 x.2 κ) =O[l ×ˢ 𝓝 t₀] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p :=
  Prob.isBigO_value_of_bound (fun _ _ hd ht => fine11 hd ht) full11 sec11 okFaces11 h hl hi ht₀

end QED.FourLoop.SetThree.Num.PoleAll
