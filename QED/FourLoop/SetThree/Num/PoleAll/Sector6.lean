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
public import QED.FourLoop.SetThree.Num.PoleAll.Table11
public import QED.FourLoop.SetThree.Num.PoleAll.Table12
public import QED.FourLoop.SetThree.Num.PoleAll.Table13
public import QED.FourLoop.SetThree.Num.PoleAll.Table14
public import QED.FourLoop.SetThree.Num.PoleAll.Table15
public import QED.FourLoop.SetThree.Num.PoleAll.Table16
public import QED.FourLoop.SetThree.Num.PoleAll.Table17
public import QED.FourLoop.SetThree.Num.PoleAll.Table18
public import QED.FourLoop.SetThree.Num.PoleAll.Table19
public import QED.FourLoop.SetThree.Num.PoleAll.Table20
public import QED.FourLoop.SetThree.Num.PoleAll.Table21
public import QED.FourLoop.SetThree.Num.PoleAll.Table22
public import QED.FourLoop.SetThree.Num.PoleAll.Table23
public import QED.FourLoop.SetThree.Num.PoleAll.Table24
public import QED.FourLoop.SetThree.Num.PoleAll.Table25
public import QED.FourLoop.SetThree.Num.PoleAll.Table26
public import QED.FourLoop.SetThree.Num.PoleAll.Table27
public import QED.FourLoop.SetThree.Num.PoleAll.Table31
public import QED.FourLoop.SetThree.Num.PoleAll.Table32
public import QED.FourLoop.SetThree.Num.PoleAll.Table33
public import QED.FourLoop.SetThree.Num.PoleAll.Table34
public import QED.FourLoop.SetThree.Num.PoleAll.Table35
public import QED.FourLoop.SetThree.Num.PoleAll.Table37
public import QED.FourLoop.SetThree.Num.PoleAll.Table39
public import QED.FourLoop.SetThree.Num.PoleAll.Table43
public import QED.FourLoop.SetThree.Num.ExistC

/-!
# The pole orders of labels of the sector 6

If the look-up `faces6.bound` finds the order `p` for a label of the sector, then its value is
`O((d - 4)⁻ᵖ)`, for `d → 4` and locally uniformly in the parameter `t > 0`.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The two polynomials of the sector 6 in all nine variables. -/
def tau6 : GaussCert.Tab := ⟨[([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 1),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1)],
  [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 2), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 2), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 2), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2),
  (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  2), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 2), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 4, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1)], -2, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 2,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 2,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 2,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 2,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 2,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 2), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1)], 2, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2),
  (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 2, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1)], 2, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 2,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 0,
  1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 2,
  0), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 2,
  1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 2, 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 0, 1), ([(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 0,
  1), ([(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0,
  1), ([(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 2), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 2), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 2), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 2), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 0, 1)]⟩

theorem full6 : tau6.fullOk prob 6 = true := by decide +kernel

/-- The packed monomials of the sector 6. -/
def Ds6 : List (ℕ × ℕ) := [((nat_lit 4580179968), (nat_lit 11)), ((nat_lit 4312793088), (nat_lit
  11)), ((nat_lit
  286261248), (nat_lit 11)), ((nat_lit 285278208), (nat_lit 11)), ((nat_lit 17891328), (nat_lit
  11)), ((nat_lit 4563406848), (nat_lit 11)), ((nat_lit 4311748608), (nat_lit 11)), ((nat_lit
  285216768), (nat_lit 11)), ((nat_lit 4296019968), (nat_lit 11)), ((nat_lit 269488128), (nat_lit
  11)), ((nat_lit 268505088), (nat_lit 11)), ((nat_lit 16846848), (nat_lit 11)), ((nat_lit
  1118208), (nat_lit 11)), ((nat_lit 4311744768), (nat_lit 11)), ((nat_lit 17826048), (nat_lit
  11)), ((nat_lit 16843008), (nat_lit 11)), ((nat_lit 4294971648), (nat_lit 11)), ((nat_lit
  16781568), (nat_lit 11)), ((nat_lit 1052928), (nat_lit 11)), ((nat_lit 69888), (nat_lit 11)),
  ((nat_lit 4563402768), (nat_lit 11)), ((nat_lit 4311744528), (nat_lit 11)), ((nat_lit
  4296015888), (nat_lit 11)), ((nat_lit 269484048), (nat_lit 11)), ((nat_lit 17825808), (nat_lit
  11)), ((nat_lit 268501008), (nat_lit 11)), ((nat_lit 16842768), (nat_lit 11)), ((nat_lit
  1114128), (nat_lit 11)), ((nat_lit 268439568), (nat_lit 11)), ((nat_lit 16781328), (nat_lit
  11)), ((nat_lit 1052688), (nat_lit 11)), ((nat_lit 4294967568), (nat_lit 11)), ((nat_lit
  1048848), (nat_lit 11)), ((nat_lit 65808), (nat_lit 11)), ((nat_lit 4368), (nat_lit 11)),
  ((nat_lit 4563402753), (nat_lit 11)), ((nat_lit 4311744513), (nat_lit 11)), ((nat_lit
  285212673), (nat_lit 11)), ((nat_lit 4296015873), (nat_lit 11)), ((nat_lit 269484033), (nat_lit
  11)), ((nat_lit 268500993), (nat_lit 11)), ((nat_lit 16842753), (nat_lit 11)), ((nat_lit
  1114113), (nat_lit 11)), ((nat_lit 4294967553), (nat_lit 11)), ((nat_lit 16777473), (nat_lit
  11)), ((nat_lit 1048833), (nat_lit 11)), ((nat_lit 65793), (nat_lit 11)), ((nat_lit 268435473),
  (nat_lit 11)), ((nat_lit 16777233), (nat_lit 11)), ((nat_lit 1048593), (nat_lit 11)), ((nat_lit
  273), (nat_lit 11)), ((nat_lit 4848615424), (nat_lit 12)), ((nat_lit 4596957184), (nat_lit 12)),
  ((nat_lit 4581228544), (nat_lit 12)), ((nat_lit 554696704), (nat_lit 12)), ((nat_lit
  4329570304), (nat_lit 12)), ((nat_lit 303038464), (nat_lit 12)), ((nat_lit 4313841664), (nat_lit
  12)), ((nat_lit 287309824), (nat_lit 12)), ((nat_lit 553713664), (nat_lit 12)), ((nat_lit
  302055424), (nat_lit 12)), ((nat_lit 286326784), (nat_lit 12)), ((nat_lit 34668544), (nat_lit
  12)), ((nat_lit 18939904), (nat_lit 12)), ((nat_lit 285343744), (nat_lit 12)), ((nat_lit
  17956864), (nat_lit 12)), ((nat_lit 4831842304), (nat_lit 12)), ((nat_lit 4580184064), (nat_lit
  12)), ((nat_lit 553652224), (nat_lit 12)), ((nat_lit 4328525824), (nat_lit 12)), ((nat_lit
  301993984), (nat_lit 12)), ((nat_lit 4564455424), (nat_lit 12)), ((nat_lit 537923584), (nat_lit
  12)), ((nat_lit 4312797184), (nat_lit 12)), ((nat_lit 286265344), (nat_lit 12)), ((nat_lit
  4297068544), (nat_lit 12)), ((nat_lit 270536704), (nat_lit 12)), ((nat_lit 536940544), (nat_lit
  12)), ((nat_lit 285282304), (nat_lit 12)), ((nat_lit 33624064), (nat_lit 12)), ((nat_lit
  269553664), (nat_lit 12)), ((nat_lit 17895424), (nat_lit 12)), ((nat_lit 2166784), (nat_lit
  12)), ((nat_lit 268570624), (nat_lit 12)), ((nat_lit 16912384), (nat_lit 12)), ((nat_lit
  1183744), (nat_lit 12)), ((nat_lit 4563410944), (nat_lit 12)), ((nat_lit 4311752704), (nat_lit
  12)), ((nat_lit 285220864), (nat_lit 12)), ((nat_lit 4296024064), (nat_lit 12)), ((nat_lit
  269492224), (nat_lit 12)), ((nat_lit 268509184), (nat_lit 12)), ((nat_lit 16850944), (nat_lit
  12)), ((nat_lit 1122304), (nat_lit 12)), ((nat_lit 4328521984), (nat_lit 12)), ((nat_lit
  34603264), (nat_lit 12)), ((nat_lit 18874624), (nat_lit 12)), ((nat_lit 33620224), (nat_lit
  12)), ((nat_lit 17891584), (nat_lit 12)), ((nat_lit 16908544), (nat_lit 12)), ((nat_lit
  4311748864), (nat_lit 4)), ((nat_lit 33558784), (nat_lit 12)), ((nat_lit 17830144), (nat_lit
  12)), ((nat_lit 2101504), (nat_lit 12)), ((nat_lit 16847104), (nat_lit 12)), ((nat_lit 1118464),
  (nat_lit 12)), ((nat_lit 135424), (nat_lit 12)), ((nat_lit 4294975744), (nat_lit 12)), ((nat_lit
  16785664), (nat_lit 12)), ((nat_lit 1057024), (nat_lit 12)), ((nat_lit 73984), (nat_lit 12)),
  ((nat_lit 4831838224), (nat_lit 12)), ((nat_lit 4580179984), (nat_lit 12)), ((nat_lit
  4328521744), (nat_lit 12)), ((nat_lit 4564451344), (nat_lit 12)), ((nat_lit 537919504), (nat_lit
  12)), ((nat_lit 4312793104), (nat_lit 12)), ((nat_lit 286261264), (nat_lit 12)), ((nat_lit
  34603024), (nat_lit 12)), ((nat_lit 4297064464), (nat_lit 12)), ((nat_lit 270532624), (nat_lit
  12)), ((nat_lit 18874384), (nat_lit 12)), ((nat_lit 536936464), (nat_lit 12)), ((nat_lit
  285278224), (nat_lit 12)), ((nat_lit 33619984), (nat_lit 12)), ((nat_lit 269549584), (nat_lit
  12)), ((nat_lit 17891344), (nat_lit 12)), ((nat_lit 2162704), (nat_lit 12)), ((nat_lit
  268566544), (nat_lit 12)), ((nat_lit 16908304), (nat_lit 12)), ((nat_lit 1179664), (nat_lit
  12)), ((nat_lit 536875024), (nat_lit 12)), ((nat_lit 285216784), (nat_lit 12)), ((nat_lit
  33558544), (nat_lit 12)), ((nat_lit 269488144), (nat_lit 12)), ((nat_lit 17829904), (nat_lit
  12)), ((nat_lit 2101264), (nat_lit 12)), ((nat_lit 268505104), (nat_lit 12)), ((nat_lit
  16846864), (nat_lit 12)), ((nat_lit 1118224), (nat_lit 12)), ((nat_lit 268443664), (nat_lit
  12)), ((nat_lit 16785424), (nat_lit 12)), ((nat_lit 1056784), (nat_lit 12)), ((nat_lit 2097424),
  (nat_lit 12)), ((nat_lit 1114384), (nat_lit 12)), ((nat_lit 131344), (nat_lit 12)), ((nat_lit
  1052944), (nat_lit 12)), ((nat_lit 69904), (nat_lit 12)), ((nat_lit 8464), (nat_lit 12)),
  ((nat_lit 4831838209), (nat_lit 12)), ((nat_lit 4580179969), (nat_lit 12)), ((nat_lit
  553648129), (nat_lit 12)), ((nat_lit 4328521729), (nat_lit 12)), ((nat_lit 301989889), (nat_lit
  12)), ((nat_lit 4564451329), (nat_lit 12)), ((nat_lit 537919489), (nat_lit 12)), ((nat_lit
  4312793089), (nat_lit 12)), ((nat_lit 286261249), (nat_lit 12)), ((nat_lit 4297064449), (nat_lit
  12)), ((nat_lit 270532609), (nat_lit 12)), ((nat_lit 536936449), (nat_lit 12)), ((nat_lit
  285278209), (nat_lit 12)), ((nat_lit 33619969), (nat_lit 12)), ((nat_lit 269549569), (nat_lit
  12)), ((nat_lit 17891329), (nat_lit 12)), ((nat_lit 2162689), (nat_lit 12)), ((nat_lit
  268566529), (nat_lit 12)), ((nat_lit 16908289), (nat_lit 12)), ((nat_lit 1179649), (nat_lit
  12)), ((nat_lit 4563406849), (nat_lit 12)), ((nat_lit 4311748609), (nat_lit 12)), ((nat_lit
  285216769), (nat_lit 12)), ((nat_lit 4296019969), (nat_lit 12)), ((nat_lit 269488129), (nat_lit
  12)), ((nat_lit 268505089), (nat_lit 12)), ((nat_lit 16846849), (nat_lit 12)), ((nat_lit
  1118209), (nat_lit 12)), ((nat_lit 4311744769), (nat_lit 12)), ((nat_lit 33554689), (nat_lit
  12)), ((nat_lit 17826049), (nat_lit 12)), ((nat_lit 2097409), (nat_lit 12)), ((nat_lit
  16843009), (nat_lit 12)), ((nat_lit 1114369), (nat_lit 12)), ((nat_lit 131329), (nat_lit 12)),
  ((nat_lit 4294971649), (nat_lit 12)), ((nat_lit 16781569), (nat_lit 12)), ((nat_lit 1052929),
  (nat_lit 12)), ((nat_lit 69889), (nat_lit 12)), ((nat_lit 4563402769), (nat_lit 12)), ((nat_lit
  536870929), (nat_lit 12)), ((nat_lit 4311744529), (nat_lit 12)), ((nat_lit 285212689), (nat_lit
  12)), ((nat_lit 33554449), (nat_lit 12)), ((nat_lit 4296015889), (nat_lit 12)), ((nat_lit
  269484049), (nat_lit 12)), ((nat_lit 17825809), (nat_lit 12)), ((nat_lit 2097169), (nat_lit
  12)), ((nat_lit 268501009), (nat_lit 12)), ((nat_lit 16842769), (nat_lit 12)), ((nat_lit
  1114129), (nat_lit 12)), ((nat_lit 268439569), (nat_lit 12)), ((nat_lit 16781329), (nat_lit
  12)), ((nat_lit 1052689), (nat_lit 12)), ((nat_lit 4294967569), (nat_lit 12)), ((nat_lit
  1048849), (nat_lit 12)), ((nat_lit 65809), (nat_lit 12)), ((nat_lit 4369), (nat_lit 12)),
  ((nat_lit 4563402754), (nat_lit 12)), ((nat_lit 4311744514), (nat_lit 12)), ((nat_lit
  285212674), (nat_lit 12)), ((nat_lit 4296015874), (nat_lit 12)), ((nat_lit 269484034), (nat_lit
  12)), ((nat_lit 268500994), (nat_lit 12)), ((nat_lit 16842754), (nat_lit 12)), ((nat_lit
  1114114), (nat_lit 12)), ((nat_lit 4294967554), (nat_lit 12)), ((nat_lit 16777474), (nat_lit
  12)), ((nat_lit 1048834), (nat_lit 12)), ((nat_lit 65794), (nat_lit 12)), ((nat_lit 268435474),
  (nat_lit 12)), ((nat_lit 16777234), (nat_lit 12)), ((nat_lit 1048594), (nat_lit 12)), ((nat_lit
  274), (nat_lit 12))]

theorem sec6 : tau6.sectorOk 9 Ds6 := by
  unfold GaussCert.Tab.sectorOk
  decide +kernel

/-- The faces of the sector 6 with their classes. -/
noncomputable def faces6 : FaceTree 3 := (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 39) cert5 [(nat_lit 1),
  (nat_lit 2), (nat_lit 0), (nat_lit 5)] [(nat_lit 3), (nat_lit 4), (nat_lit 6), (nat_lit 7),
  (nat_lit 8)] .leaf) (nat_lit 46) cert5 [(nat_lit 1), (nat_lit 2), (nat_lit 3), (nat_lit 5)]
  [(nat_lit 0), (nat_lit 4), (nat_lit 6), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 47) cert18
  [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 2), (nat_lit 5)] [(nat_lit 4), (nat_lit 6),
  (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 49) cert0 [(nat_lit 0), (nat_lit 4), (nat_lit
  5)] [(nat_lit 1), (nat_lit 2), (nat_lit 3), (nat_lit 6), (nat_lit 7), (nat_lit 8)] .leaf))
  (nat_lit 51) cert4 [(nat_lit 1), (nat_lit 0), (nat_lit 4), (nat_lit 5)] [(nat_lit 2), (nat_lit
  3), (nat_lit 6), (nat_lit 7), (nat_lit 8)] (.node (.node (.node .leaf (nat_lit 53) cert4
  [(nat_lit 2), (nat_lit 4), (nat_lit 5), (nat_lit 0)] [(nat_lit 1), (nat_lit 3), (nat_lit 6),
  (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 55) cert24 [(nat_lit 4), (nat_lit 1), (nat_lit 2),
  (nat_lit 5), (nat_lit 0)] [(nat_lit 3), (nat_lit 6), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit
  56) cert0 [(nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 6), (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 57) cert3 [(nat_lit 0), (nat_lit
  3), (nat_lit 4), (nat_lit 5)] [(nat_lit 1), (nat_lit 2), (nat_lit 6), (nat_lit 7), (nat_lit 8)]
  .leaf))) (nat_lit 58) cert4 [(nat_lit 1), (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0),
  (nat_lit 2), (nat_lit 6), (nat_lit 7), (nat_lit 8)] (.node (.node (.node (.node .leaf (nat_lit
  59) cert15 [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 4), (nat_lit 5)] [(nat_lit 2),
  (nat_lit 6), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 60) cert4 [(nat_lit 2), (nat_lit 4),
  (nat_lit 5), (nat_lit 3)] [(nat_lit 0), (nat_lit 1), (nat_lit 6), (nat_lit 7), (nat_lit 8)]
  .leaf) (nat_lit 61) cert20 [(nat_lit 0), (nat_lit 3), (nat_lit 2), (nat_lit 4), (nat_lit 5)]
  [(nat_lit 1), (nat_lit 6), (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 62) cert24 [(nat_lit
  4), (nat_lit 1), (nat_lit 2), (nat_lit 5), (nat_lit 3)] [(nat_lit 0), (nat_lit 6), (nat_lit 7),
  (nat_lit 8)] .leaf)) (nat_lit 63) cert48 [(nat_lit 0), (nat_lit 3), (nat_lit 4), (nat_lit 1),
  (nat_lit 2), (nat_lit 5)] [(nat_lit 6), (nat_lit 7), (nat_lit 8)] (.node (.node .leaf (nat_lit
  71) cert2 [(nat_lit 1), (nat_lit 2), (nat_lit 6), (nat_lit 0)] [(nat_lit 3), (nat_lit 4),
  (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 78) cert2 [(nat_lit 1), (nat_lit 2),
  (nat_lit 6), (nat_lit 3)] [(nat_lit 0), (nat_lit 4), (nat_lit 5), (nat_lit 7), (nat_lit 8)]
  (.node .leaf (nat_lit 79) cert12 [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 2), (nat_lit
  6)] [(nat_lit 4), (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf)))) (nat_lit 81) cert0 [(nat_lit
  0), (nat_lit 4), (nat_lit 6)] [(nat_lit 1), (nat_lit 2), (nat_lit 3), (nat_lit 5), (nat_lit 7),
  (nat_lit 8)] (.node (.node (.node (.node (.node .leaf (nat_lit 83) cert4 [(nat_lit 1), (nat_lit
  0), (nat_lit 4), (nat_lit 6)] [(nat_lit 2), (nat_lit 3), (nat_lit 5), (nat_lit 7), (nat_lit 8)]
  .leaf) (nat_lit 85) cert7 [(nat_lit 2), (nat_lit 0), (nat_lit 4), (nat_lit 6)] [(nat_lit 1),
  (nat_lit 3), (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 86) cert2 [(nat_lit 1),
  (nat_lit 2), (nat_lit 6), (nat_lit 4)] [(nat_lit 0), (nat_lit 3), (nat_lit 5), (nat_lit 7),
  (nat_lit 8)] (.node .leaf (nat_lit 87) cert22 [(nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit
  4), (nat_lit 6)] [(nat_lit 3), (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf)) (nat_lit 88) cert0
  [(nat_lit 3), (nat_lit 4), (nat_lit 6)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 5),
  (nat_lit 7), (nat_lit 8)] (.node (.node .leaf (nat_lit 89) cert3 [(nat_lit 0), (nat_lit 3),
  (nat_lit 4), (nat_lit 6)] [(nat_lit 1), (nat_lit 2), (nat_lit 5), (nat_lit 7), (nat_lit 8)]
  .leaf) (nat_lit 90) cert4 [(nat_lit 1), (nat_lit 3), (nat_lit 4), (nat_lit 6)] [(nat_lit 0),
  (nat_lit 2), (nat_lit 5), (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 91) cert15 [(nat_lit
  0), (nat_lit 3), (nat_lit 1), (nat_lit 4), (nat_lit 6)] [(nat_lit 2), (nat_lit 5), (nat_lit 7),
  (nat_lit 8)] .leaf))) (nat_lit 92) cert7 [(nat_lit 2), (nat_lit 3), (nat_lit 4), (nat_lit 6)]
  [(nat_lit 0), (nat_lit 1), (nat_lit 5), (nat_lit 7), (nat_lit 8)] (.node (.node (.node (.node
  .leaf (nat_lit 93) cert25 [(nat_lit 0), (nat_lit 3), (nat_lit 2), (nat_lit 4), (nat_lit 6)]
  [(nat_lit 1), (nat_lit 5), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 94) cert22 [(nat_lit 1),
  (nat_lit 2), (nat_lit 3), (nat_lit 4), (nat_lit 6)] [(nat_lit 0), (nat_lit 5), (nat_lit 7),
  (nat_lit 8)] .leaf) (nat_lit 95) cert47 [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 4),
  (nat_lit 2), (nat_lit 6)] [(nat_lit 5), (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 102)
  cert2 [(nat_lit 1), (nat_lit 2), (nat_lit 6), (nat_lit 5)] [(nat_lit 0), (nat_lit 3), (nat_lit
  4), (nat_lit 7), (nat_lit 8)] .leaf)) (nat_lit 103) cert21 [(nat_lit 6), (nat_lit 1), (nat_lit
  2), (nat_lit 0), (nat_lit 5)] [(nat_lit 3), (nat_lit 4), (nat_lit 7), (nat_lit 8)] (.node (.node
  .leaf (nat_lit 110) cert21 [(nat_lit 6), (nat_lit 1), (nat_lit 2), (nat_lit 3), (nat_lit 5)]
  [(nat_lit 0), (nat_lit 4), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 111) cert43 [(nat_lit 0),
  (nat_lit 3), (nat_lit 6), (nat_lit 5), (nat_lit 1), (nat_lit 2)] [(nat_lit 4), (nat_lit 7),
  (nat_lit 8)] (.node .leaf (nat_lit 112) cert0 [(nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit
  0), (nat_lit 1), (nat_lit 2), (nat_lit 3), (nat_lit 7), (nat_lit 8)] .leaf))))) (nat_lit 113)
  cert6 [(nat_lit 0), (nat_lit 5), (nat_lit 6), (nat_lit 4)] [(nat_lit 1), (nat_lit 2), (nat_lit
  3), (nat_lit 7), (nat_lit 8)] (.node (.node (.node (.node (.node (.node .leaf (nat_lit 114)
  cert7 [(nat_lit 1), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 2), (nat_lit
  3), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 115) cert27 [(nat_lit 0), (nat_lit 1), (nat_lit
  5), (nat_lit 6), (nat_lit 4)] [(nat_lit 2), (nat_lit 3), (nat_lit 7), (nat_lit 8)] .leaf)
  (nat_lit 116) cert4 [(nat_lit 2), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit
  1), (nat_lit 3), (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 117) cert27 [(nat_lit 5),
  (nat_lit 2), (nat_lit 0), (nat_lit 6), (nat_lit 4)] [(nat_lit 1), (nat_lit 3), (nat_lit 7),
  (nat_lit 8)] .leaf)) (nat_lit 118) cert22 [(nat_lit 2), (nat_lit 1), (nat_lit 4), (nat_lit 5),
  (nat_lit 6)] [(nat_lit 0), (nat_lit 3), (nat_lit 7), (nat_lit 8)] (.node (.node (.node .leaf
  (nat_lit 119) cert56 [(nat_lit 1), (nat_lit 2), (nat_lit 5), (nat_lit 0), (nat_lit 6), (nat_lit
  4)] [(nat_lit 3), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 120) cert6 [(nat_lit 3), (nat_lit
  5), (nat_lit 6), (nat_lit 4)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 7), (nat_lit 8)]
  .leaf) (nat_lit 121) cert19 [(nat_lit 0), (nat_lit 3), (nat_lit 5), (nat_lit 6), (nat_lit 4)]
  [(nat_lit 1), (nat_lit 2), (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 122) cert27 [(nat_lit
  3), (nat_lit 1), (nat_lit 5), (nat_lit 6), (nat_lit 4)] [(nat_lit 0), (nat_lit 2), (nat_lit 7),
  (nat_lit 8)] .leaf))) (nat_lit 123) cert51 [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 5),
  (nat_lit 6), (nat_lit 4)] [(nat_lit 2), (nat_lit 7), (nat_lit 8)] (.node (.node (.node (.node
  .leaf (nat_lit 124) cert27 [(nat_lit 5), (nat_lit 2), (nat_lit 3), (nat_lit 6), (nat_lit 4)]
  [(nat_lit 0), (nat_lit 1), (nat_lit 7), (nat_lit 8)] .leaf) (nat_lit 125) cert53 [(nat_lit 0),
  (nat_lit 3), (nat_lit 5), (nat_lit 6), (nat_lit 2), (nat_lit 4)] [(nat_lit 1), (nat_lit 7),
  (nat_lit 8)] .leaf) (nat_lit 126) cert56 [(nat_lit 1), (nat_lit 2), (nat_lit 5), (nat_lit 3),
  (nat_lit 6), (nat_lit 4)] [(nat_lit 0), (nat_lit 7), (nat_lit 8)] (.node .leaf (nat_lit 127)
  cert78 [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 5), (nat_lit 6), (nat_lit 4), (nat_lit
  2)] [(nat_lit 7), (nat_lit 8)] .leaf)) (nat_lit 145) cert0 [(nat_lit 0), (nat_lit 4), (nat_lit
  7)] [(nat_lit 1), (nat_lit 2), (nat_lit 3), (nat_lit 5), (nat_lit 6), (nat_lit 8)] (.node (.node
  .leaf (nat_lit 147) cert4 [(nat_lit 1), (nat_lit 0), (nat_lit 4), (nat_lit 7)] [(nat_lit 2),
  (nat_lit 3), (nat_lit 5), (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit 149) cert1 [(nat_lit 2),
  (nat_lit 7), (nat_lit 0), (nat_lit 4)] [(nat_lit 1), (nat_lit 3), (nat_lit 5), (nat_lit 6),
  (nat_lit 8)] (.node .leaf (nat_lit 151) cert13 [(nat_lit 2), (nat_lit 7), (nat_lit 1), (nat_lit
  0), (nat_lit 4)] [(nat_lit 3), (nat_lit 5), (nat_lit 6), (nat_lit 8)] .leaf)))) (nat_lit 152)
  cert0 [(nat_lit 3), (nat_lit 4), (nat_lit 7)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit
  5), (nat_lit 6), (nat_lit 8)] (.node (.node (.node (.node (.node .leaf (nat_lit 153) cert3
  [(nat_lit 0), (nat_lit 3), (nat_lit 4), (nat_lit 7)] [(nat_lit 1), (nat_lit 2), (nat_lit 5),
  (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit 154) cert4 [(nat_lit 1), (nat_lit 3), (nat_lit 4),
  (nat_lit 7)] [(nat_lit 0), (nat_lit 2), (nat_lit 5), (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit
  155) cert15 [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 4), (nat_lit 7)] [(nat_lit 2),
  (nat_lit 5), (nat_lit 6), (nat_lit 8)] (.node .leaf (nat_lit 156) cert1 [(nat_lit 2), (nat_lit
  7), (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 1), (nat_lit 5), (nat_lit 6), (nat_lit 8)]
  .leaf)) (nat_lit 157) cert11 [(nat_lit 2), (nat_lit 0), (nat_lit 3), (nat_lit 7), (nat_lit 4)]
  [(nat_lit 1), (nat_lit 5), (nat_lit 6), (nat_lit 8)] (.node (.node .leaf (nat_lit 158) cert13
  [(nat_lit 2), (nat_lit 7), (nat_lit 1), (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 5),
  (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit 159) cert35 [(nat_lit 0), (nat_lit 3), (nat_lit 2),
  (nat_lit 7), (nat_lit 1), (nat_lit 4)] [(nat_lit 5), (nat_lit 6), (nat_lit 8)] (.node .leaf
  (nat_lit 161) cert0 [(nat_lit 0), (nat_lit 5), (nat_lit 7)] [(nat_lit 1), (nat_lit 2), (nat_lit
  3), (nat_lit 4), (nat_lit 6), (nat_lit 8)] .leaf))) (nat_lit 163) cert7 [(nat_lit 1), (nat_lit
  0), (nat_lit 5), (nat_lit 7)] [(nat_lit 2), (nat_lit 3), (nat_lit 4), (nat_lit 6), (nat_lit 8)]
  (.node (.node (.node (.node .leaf (nat_lit 165) cert1 [(nat_lit 2), (nat_lit 7), (nat_lit 0),
  (nat_lit 5)] [(nat_lit 1), (nat_lit 3), (nat_lit 4), (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit
  167) cert16 [(nat_lit 2), (nat_lit 7), (nat_lit 1), (nat_lit 0), (nat_lit 5)] [(nat_lit 3),
  (nat_lit 4), (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit 168) cert0 [(nat_lit 3), (nat_lit 5),
  (nat_lit 7)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 4), (nat_lit 6), (nat_lit 8)]
  (.node .leaf (nat_lit 169) cert3 [(nat_lit 0), (nat_lit 3), (nat_lit 5), (nat_lit 7)] [(nat_lit
  1), (nat_lit 2), (nat_lit 4), (nat_lit 6), (nat_lit 8)] .leaf)) (nat_lit 170) cert7 [(nat_lit
  1), (nat_lit 3), (nat_lit 5), (nat_lit 7)] [(nat_lit 0), (nat_lit 2), (nat_lit 4), (nat_lit 6),
  (nat_lit 8)] (.node (.node .leaf (nat_lit 171) cert25 [(nat_lit 0), (nat_lit 3), (nat_lit 1),
  (nat_lit 5), (nat_lit 7)] [(nat_lit 2), (nat_lit 4), (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit
  172) cert1 [(nat_lit 2), (nat_lit 7), (nat_lit 3), (nat_lit 5)] [(nat_lit 0), (nat_lit 1),
  (nat_lit 4), (nat_lit 6), (nat_lit 8)] (.node .leaf (nat_lit 173) cert11 [(nat_lit 2), (nat_lit
  0), (nat_lit 3), (nat_lit 7), (nat_lit 5)] [(nat_lit 1), (nat_lit 4), (nat_lit 6), (nat_lit 8)]
  .leaf)))))) (nat_lit 174) cert16 [(nat_lit 2), (nat_lit 7), (nat_lit 1), (nat_lit 3), (nat_lit
  5)] [(nat_lit 0), (nat_lit 4), (nat_lit 6), (nat_lit 8)] (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 175) cert40 [(nat_lit 2), (nat_lit 0), (nat_lit 3), (nat_lit 7),
  (nat_lit 1), (nat_lit 5)] [(nat_lit 4), (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit 177) cert6
  [(nat_lit 4), (nat_lit 5), (nat_lit 7), (nat_lit 0)] [(nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit 179) cert27 [(nat_lit 4), (nat_lit 1), (nat_lit 5),
  (nat_lit 7), (nat_lit 0)] [(nat_lit 2), (nat_lit 3), (nat_lit 6), (nat_lit 8)] (.node .leaf
  (nat_lit 181) cert14 [(nat_lit 2), (nat_lit 7), (nat_lit 4), (nat_lit 5), (nat_lit 0)] [(nat_lit
  1), (nat_lit 3), (nat_lit 6), (nat_lit 8)] .leaf)) (nat_lit 183) cert46 [(nat_lit 2), (nat_lit
  7), (nat_lit 4), (nat_lit 5), (nat_lit 1), (nat_lit 0)] [(nat_lit 3), (nat_lit 6), (nat_lit 8)]
  (.node (.node (.node .leaf (nat_lit 184) cert6 [(nat_lit 4), (nat_lit 5), (nat_lit 7), (nat_lit
  3)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit 185)
  cert26 [(nat_lit 0), (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 7)] [(nat_lit 1), (nat_lit
  2), (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit 186) cert27 [(nat_lit 4), (nat_lit 1), (nat_lit
  5), (nat_lit 7), (nat_lit 3)] [(nat_lit 0), (nat_lit 2), (nat_lit 6), (nat_lit 8)] (.node .leaf
  (nat_lit 187) cert54 [(nat_lit 0), (nat_lit 3), (nat_lit 4), (nat_lit 1), (nat_lit 5), (nat_lit
  7)] [(nat_lit 2), (nat_lit 6), (nat_lit 8)] .leaf))) (nat_lit 188) cert14 [(nat_lit 2), (nat_lit
  7), (nat_lit 4), (nat_lit 5), (nat_lit 3)] [(nat_lit 0), (nat_lit 1), (nat_lit 6), (nat_lit 8)]
  (.node (.node (.node (.node .leaf (nat_lit 189) cert41 [(nat_lit 2), (nat_lit 7), (nat_lit 0),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 1), (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit
  190) cert46 [(nat_lit 2), (nat_lit 7), (nat_lit 4), (nat_lit 5), (nat_lit 1), (nat_lit 3)]
  [(nat_lit 0), (nat_lit 6), (nat_lit 8)] .leaf) (nat_lit 191) cert72 [(nat_lit 2), (nat_lit 0),
  (nat_lit 3), (nat_lit 7), (nat_lit 4), (nat_lit 1), (nat_lit 5)] [(nat_lit 6), (nat_lit 8)]
  (.node .leaf (nat_lit 193) cert0 [(nat_lit 0), (nat_lit 6), (nat_lit 7)] [(nat_lit 1), (nat_lit
  2), (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 8)] .leaf)) (nat_lit 195) cert4 [(nat_lit
  1), (nat_lit 6), (nat_lit 7), (nat_lit 0)] [(nat_lit 2), (nat_lit 3), (nat_lit 4), (nat_lit 5),
  (nat_lit 8)] (.node (.node .leaf (nat_lit 197) cert1 [(nat_lit 2), (nat_lit 7), (nat_lit 0),
  (nat_lit 6)] [(nat_lit 1), (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 8)] .leaf) (nat_lit
  199) cert10 [(nat_lit 2), (nat_lit 7), (nat_lit 1), (nat_lit 6), (nat_lit 0)] [(nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 8)] (.node .leaf (nat_lit 200) cert0 [(nat_lit 3), (nat_lit
  6), (nat_lit 7)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 4), (nat_lit 5), (nat_lit 8)]
  .leaf)))) (nat_lit 201) cert3 [(nat_lit 0), (nat_lit 3), (nat_lit 6), (nat_lit 7)] [(nat_lit 1),
  (nat_lit 2), (nat_lit 4), (nat_lit 5), (nat_lit 8)] (.node (.node (.node (.node (.node .leaf
  (nat_lit 202) cert4 [(nat_lit 1), (nat_lit 6), (nat_lit 7), (nat_lit 3)] [(nat_lit 0), (nat_lit
  2), (nat_lit 4), (nat_lit 5), (nat_lit 8)] .leaf) (nat_lit 203) cert20 [(nat_lit 0), (nat_lit
  3), (nat_lit 1), (nat_lit 6), (nat_lit 7)] [(nat_lit 2), (nat_lit 4), (nat_lit 5), (nat_lit 8)]
  .leaf) (nat_lit 204) cert1 [(nat_lit 2), (nat_lit 7), (nat_lit 3), (nat_lit 6)] [(nat_lit 0),
  (nat_lit 1), (nat_lit 4), (nat_lit 5), (nat_lit 8)] (.node .leaf (nat_lit 205) cert11 [(nat_lit
  2), (nat_lit 0), (nat_lit 3), (nat_lit 7), (nat_lit 6)] [(nat_lit 1), (nat_lit 4), (nat_lit 5),
  (nat_lit 8)] .leaf)) (nat_lit 206) cert10 [(nat_lit 2), (nat_lit 7), (nat_lit 1), (nat_lit 6),
  (nat_lit 3)] [(nat_lit 0), (nat_lit 4), (nat_lit 5), (nat_lit 8)] (.node (.node .leaf (nat_lit
  207) cert36 [(nat_lit 2), (nat_lit 7), (nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 6)]
  [(nat_lit 4), (nat_lit 5), (nat_lit 8)] .leaf) (nat_lit 208) cert0 [(nat_lit 4), (nat_lit 6),
  (nat_lit 7)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3), (nat_lit 5), (nat_lit 8)]
  (.node .leaf (nat_lit 209) cert8 [(nat_lit 0), (nat_lit 4), (nat_lit 6), (nat_lit 7)] [(nat_lit
  1), (nat_lit 2), (nat_lit 3), (nat_lit 5), (nat_lit 8)] .leaf))) (nat_lit 210) cert4 [(nat_lit
  1), (nat_lit 6), (nat_lit 7), (nat_lit 4)] [(nat_lit 0), (nat_lit 2), (nat_lit 3), (nat_lit 5),
  (nat_lit 8)] (.node (.node (.node (.node .leaf (nat_lit 211) cert28 [(nat_lit 1), (nat_lit 0),
  (nat_lit 6), (nat_lit 7), (nat_lit 4)] [(nat_lit 2), (nat_lit 3), (nat_lit 5), (nat_lit 8)]
  .leaf) (nat_lit 212) cert1 [(nat_lit 2), (nat_lit 7), (nat_lit 4), (nat_lit 6)] [(nat_lit 0),
  (nat_lit 1), (nat_lit 3), (nat_lit 5), (nat_lit 8)] .leaf) (nat_lit 213) cert23 [(nat_lit 2),
  (nat_lit 7), (nat_lit 0), (nat_lit 4), (nat_lit 6)] [(nat_lit 1), (nat_lit 3), (nat_lit 5),
  (nat_lit 8)] (.node .leaf (nat_lit 214) cert10 [(nat_lit 2), (nat_lit 7), (nat_lit 1), (nat_lit
  6), (nat_lit 4)] [(nat_lit 0), (nat_lit 3), (nat_lit 5), (nat_lit 8)] .leaf)) (nat_lit 215)
  cert45 [(nat_lit 2), (nat_lit 7), (nat_lit 1), (nat_lit 6), (nat_lit 0), (nat_lit 4)] [(nat_lit
  3), (nat_lit 5), (nat_lit 8)] (.node (.node .leaf (nat_lit 216) cert8 [(nat_lit 3), (nat_lit 4),
  (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 5), (nat_lit 8)]
  .leaf) (nat_lit 217) cert29 [(nat_lit 0), (nat_lit 3), (nat_lit 4), (nat_lit 6), (nat_lit 7)]
  [(nat_lit 1), (nat_lit 2), (nat_lit 5), (nat_lit 8)] (.node .leaf (nat_lit 218) cert28 [(nat_lit
  1), (nat_lit 3), (nat_lit 6), (nat_lit 7), (nat_lit 4)] [(nat_lit 0), (nat_lit 2), (nat_lit 5),
  (nat_lit 8)] .leaf))))) (nat_lit 219) cert55 [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit
  4), (nat_lit 6), (nat_lit 7)] [(nat_lit 2), (nat_lit 5), (nat_lit 8)] (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 220) cert23 [(nat_lit 2), (nat_lit 7), (nat_lit 3), (nat_lit
  4), (nat_lit 6)] [(nat_lit 0), (nat_lit 1), (nat_lit 5), (nat_lit 8)] .leaf) (nat_lit 221)
  cert49 [(nat_lit 2), (nat_lit 0), (nat_lit 3), (nat_lit 7), (nat_lit 4), (nat_lit 6)] [(nat_lit
  1), (nat_lit 5), (nat_lit 8)] .leaf) (nat_lit 222) cert45 [(nat_lit 2), (nat_lit 7), (nat_lit
  1), (nat_lit 6), (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 5), (nat_lit 8)] (.node .leaf
  (nat_lit 223) cert71 [(nat_lit 2), (nat_lit 0), (nat_lit 3), (nat_lit 7), (nat_lit 1), (nat_lit
  4), (nat_lit 6)] [(nat_lit 5), (nat_lit 8)] .leaf)) (nat_lit 224) cert0 [(nat_lit 5), (nat_lit
  6), (nat_lit 7)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3), (nat_lit 4), (nat_lit 8)]
  (.node (.node (.node .leaf (nat_lit 225) cert6 [(nat_lit 0), (nat_lit 5), (nat_lit 6), (nat_lit
  7)] [(nat_lit 1), (nat_lit 2), (nat_lit 3), (nat_lit 4), (nat_lit 8)] .leaf) (nat_lit 226) cert4
  [(nat_lit 1), (nat_lit 6), (nat_lit 7), (nat_lit 5)] [(nat_lit 0), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 8)] .leaf) (nat_lit 227) cert27 [(nat_lit 6), (nat_lit 1), (nat_lit 0),
  (nat_lit 5), (nat_lit 7)] [(nat_lit 2), (nat_lit 3), (nat_lit 4), (nat_lit 8)] (.node .leaf
  (nat_lit 228) cert1 [(nat_lit 2), (nat_lit 7), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit
  1), (nat_lit 3), (nat_lit 4), (nat_lit 8)] .leaf))) (nat_lit 229) cert17 [(nat_lit 2), (nat_lit
  7), (nat_lit 0), (nat_lit 5), (nat_lit 6)] [(nat_lit 1), (nat_lit 3), (nat_lit 4), (nat_lit 8)]
  (.node (.node (.node (.node .leaf (nat_lit 230) cert10 [(nat_lit 2), (nat_lit 7), (nat_lit 1),
  (nat_lit 6), (nat_lit 5)] [(nat_lit 0), (nat_lit 3), (nat_lit 4), (nat_lit 8)] .leaf) (nat_lit
  231) cert44 [(nat_lit 2), (nat_lit 7), (nat_lit 6), (nat_lit 1), (nat_lit 0), (nat_lit 5)]
  [(nat_lit 3), (nat_lit 4), (nat_lit 8)] .leaf) (nat_lit 232) cert6 [(nat_lit 3), (nat_lit 5),
  (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 4), (nat_lit 8)]
  (.node .leaf (nat_lit 233) cert19 [(nat_lit 0), (nat_lit 3), (nat_lit 5), (nat_lit 6), (nat_lit
  7)] [(nat_lit 1), (nat_lit 2), (nat_lit 4), (nat_lit 8)] .leaf)) (nat_lit 234) cert27 [(nat_lit
  6), (nat_lit 1), (nat_lit 3), (nat_lit 5), (nat_lit 7)] [(nat_lit 0), (nat_lit 2), (nat_lit 4),
  (nat_lit 8)] (.node (.node .leaf (nat_lit 235) cert53 [(nat_lit 0), (nat_lit 3), (nat_lit 6),
  (nat_lit 5), (nat_lit 1), (nat_lit 7)] [(nat_lit 2), (nat_lit 4), (nat_lit 8)] .leaf) (nat_lit
  236) cert17 [(nat_lit 2), (nat_lit 7), (nat_lit 3), (nat_lit 5), (nat_lit 6)] [(nat_lit 0),
  (nat_lit 1), (nat_lit 4), (nat_lit 8)] (.node .leaf (nat_lit 237) cert38 [(nat_lit 0), (nat_lit
  3), (nat_lit 2), (nat_lit 7), (nat_lit 5), (nat_lit 6)] [(nat_lit 1), (nat_lit 4), (nat_lit 8)]
  .leaf)))) (nat_lit 238) cert44 [(nat_lit 2), (nat_lit 7), (nat_lit 6), (nat_lit 1), (nat_lit 3),
  (nat_lit 5)] [(nat_lit 0), (nat_lit 4), (nat_lit 8)] (.node (.node (.node (.node (.node .leaf
  (nat_lit 239) cert70 [(nat_lit 2), (nat_lit 0), (nat_lit 3), (nat_lit 7), (nat_lit 6), (nat_lit
  1), (nat_lit 5)] [(nat_lit 4), (nat_lit 8)] .leaf) (nat_lit 240) cert6 [(nat_lit 4), (nat_lit
  5), (nat_lit 7), (nat_lit 6)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3), (nat_lit 8)]
  .leaf) (nat_lit 241) cert30 [(nat_lit 5), (nat_lit 0), (nat_lit 4), (nat_lit 7), (nat_lit 6)]
  [(nat_lit 1), (nat_lit 2), (nat_lit 3), (nat_lit 8)] (.node .leaf (nat_lit 242) cert27 [(nat_lit
  7), (nat_lit 1), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 2), (nat_lit 3),
  (nat_lit 8)] .leaf)) (nat_lit 243) cert60 [(nat_lit 1), (nat_lit 5), (nat_lit 0), (nat_lit 7),
  (nat_lit 4), (nat_lit 6)] [(nat_lit 2), (nat_lit 3), (nat_lit 8)] (.node (.node .leaf (nat_lit
  244) cert14 [(nat_lit 2), (nat_lit 7), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0),
  (nat_lit 1), (nat_lit 3), (nat_lit 8)] .leaf) (nat_lit 245) cert52 [(nat_lit 2), (nat_lit 7),
  (nat_lit 5), (nat_lit 4), (nat_lit 0), (nat_lit 6)] [(nat_lit 1), (nat_lit 3), (nat_lit 8)]
  (.node .leaf (nat_lit 246) cert39 [(nat_lit 2), (nat_lit 7), (nat_lit 1), (nat_lit 4), (nat_lit
  5), (nat_lit 6)] [(nat_lit 0), (nat_lit 3), (nat_lit 8)] .leaf))) (nat_lit 247) cert75 [(nat_lit
  2), (nat_lit 7), (nat_lit 1), (nat_lit 5), (nat_lit 4), (nat_lit 6), (nat_lit 0)] [(nat_lit 3),
  (nat_lit 8)] (.node (.node (.node (.node .leaf (nat_lit 248) cert30 [(nat_lit 5), (nat_lit 3),
  (nat_lit 4), (nat_lit 7), (nat_lit 6)] [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 8)]
  .leaf) (nat_lit 249) cert59 [(nat_lit 0), (nat_lit 3), (nat_lit 5), (nat_lit 6), (nat_lit 4),
  (nat_lit 7)] [(nat_lit 1), (nat_lit 2), (nat_lit 8)] .leaf) (nat_lit 250) cert60 [(nat_lit 1),
  (nat_lit 5), (nat_lit 3), (nat_lit 7), (nat_lit 4), (nat_lit 6)] [(nat_lit 0), (nat_lit 2),
  (nat_lit 8)] (.node .leaf (nat_lit 251) cert82 [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit
  5), (nat_lit 6), (nat_lit 4), (nat_lit 7)] [(nat_lit 2), (nat_lit 8)] .leaf)) (nat_lit 252)
  cert52 [(nat_lit 2), (nat_lit 7), (nat_lit 5), (nat_lit 4), (nat_lit 3), (nat_lit 6)] [(nat_lit
  0), (nat_lit 1), (nat_lit 8)] (.node (.node .leaf (nat_lit 253) cert76 [(nat_lit 2), (nat_lit
  0), (nat_lit 3), (nat_lit 7), (nat_lit 5), (nat_lit 6), (nat_lit 4)] [(nat_lit 1), (nat_lit 8)]
  .leaf) (nat_lit 254) cert75 [(nat_lit 2), (nat_lit 7), (nat_lit 1), (nat_lit 5), (nat_lit 4),
  (nat_lit 6), (nat_lit 3)] [(nat_lit 0), (nat_lit 8)] (.node .leaf (nat_lit 255) cert89 [(nat_lit
  2), (nat_lit 0), (nat_lit 3), (nat_lit 7), (nat_lit 1), (nat_lit 5), (nat_lit 6), (nat_lit 4)]
  [(nat_lit 8)] .leaf)))))))

theorem okFaces6 : faces6.ok 8 9 Ds6 = true := by decide +kernel

/-- **The pole orders of the labels of the sector 6**, for `d → 4` and locally uniformly in `t >
  0`. -/
theorem isBigO6 {κ p : ℕ} (h : faces6.bound 6 κ p = true) {l : Filter ℝ} (hl : l ≤ 𝓝 4)
    (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (fun x : ℝ × ℝ => prob.value x.1 x.2 κ) =O[l ×ˢ 𝓝 t₀] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p :=
  Prob.isBigO_value_of_bound (fun _ _ hd ht => fine6 hd ht) full6 sec6 okFaces6 h hl hi ht₀

end QED.FourLoop.SetThree.Num.PoleAll
