/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleH0.Table1
public import QED.FourLoop.SetThree.Num.PoleH0.Table2
public import QED.FourLoop.SetThree.Num.PoleH0.Table3
public import QED.FourLoop.SetThree.Num.ExistH

/-!
# The pole orders of labels of the sector 15

The file lists 663 labels of the sector with a bound `p` for the order of the pole at `d = 4`,
and proves that the value is `O((d - 4)⁻ᵖ)`, for `d → 4` and locally
uniformly in the parameter `t > 0`.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleH0

/-- The two polynomials of the sector 15 in all nine variables. -/
def tau15 : GaussCert.Tab := ⟨[([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1)], 4), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 4), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 4),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 4), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 1),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1)],
  [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1),
  (nat_lit 0), (nat_lit 1)], 4, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 4, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 4,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 4, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 4, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 4, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 6,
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
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 2,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 2,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 2, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 2,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 2, 0), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1)], 0, 4), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 0, 4), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 0, 4), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], -2,
  4), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 1, 0), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 1, 0), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 1,
  0), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1)], 0,
  1), ([(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], 0, 1), ([(nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0,
  1), ([(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 2), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0,
  1), ([(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 2), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], 0,
  1), ([(nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], 0, 1), ([(nat_lit 2), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], 0,
  1), ([(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], 0, 1), ([(nat_lit 2), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], 0, 1)]⟩

theorem full15 : tau15.fullOk prob 15 = true := by decide +kernel

/-- The packed monomials of the sector 15. -/
def Ds15 : List (ℕ × ℕ) := [((nat_lit 4580179968), (nat_lit 11)), ((nat_lit 4312793088), (nat_lit
  11)), ((nat_lit
  4563468288), (nat_lit 11)), ((nat_lit 4296081408), (nat_lit 11)), ((nat_lit 4563406848),
  (nat_lit 11)), ((nat_lit 4311748608), (nat_lit 11)), ((nat_lit 285216768), (nat_lit 11)),
  ((nat_lit 4296019968), (nat_lit 11)), ((nat_lit 17829888), (nat_lit 11)), ((nat_lit 4295036928),
  (nat_lit 11)), ((nat_lit 268505088), (nat_lit 11)), ((nat_lit 1118208), (nat_lit 11)), ((nat_lit
  4563403008), (nat_lit 11)), ((nat_lit 4311744768), (nat_lit 11)), ((nat_lit 285212928), (nat_lit
  11)), ((nat_lit 4296016128), (nat_lit 11)), ((nat_lit 17826048), (nat_lit 11)), ((nat_lit
  4295033088), (nat_lit 11)), ((nat_lit 268501248), (nat_lit 11)), ((nat_lit 1114368), (nat_lit
  11)), ((nat_lit 4294971648), (nat_lit 11)), ((nat_lit 16781568), (nat_lit 11)), ((nat_lit
  69888), (nat_lit 11)), ((nat_lit 4563402768), (nat_lit 11)), ((nat_lit 4311744528), (nat_lit
  11)), ((nat_lit 285212688), (nat_lit 11)), ((nat_lit 4296015888), (nat_lit 11)), ((nat_lit
  17825808), (nat_lit 11)), ((nat_lit 4295032848), (nat_lit 11)), ((nat_lit 268501008), (nat_lit
  11)), ((nat_lit 1114128), (nat_lit 11)), ((nat_lit 4294971408), (nat_lit 11)), ((nat_lit
  268439568), (nat_lit 11)), ((nat_lit 1052688), (nat_lit 11)), ((nat_lit 268435728), (nat_lit
  11)), ((nat_lit 16777488), (nat_lit 11)), ((nat_lit 1048848), (nat_lit 11)), ((nat_lit 65808),
  (nat_lit 11)), ((nat_lit 4368), (nat_lit 11)), ((nat_lit 4563402753), (nat_lit 11)), ((nat_lit
  4311744513), (nat_lit 11)), ((nat_lit 285212673), (nat_lit 11)), ((nat_lit 4296015873), (nat_lit
  11)), ((nat_lit 17825793), (nat_lit 11)), ((nat_lit 4295032833), (nat_lit 11)), ((nat_lit
  268500993), (nat_lit 11)), ((nat_lit 1114113), (nat_lit 11)), ((nat_lit 4294967553), (nat_lit
  11)), ((nat_lit 16777473), (nat_lit 11)), ((nat_lit 65793), (nat_lit 11)), ((nat_lit
  4294967313), (nat_lit 11)), ((nat_lit 268435473), (nat_lit 11)), ((nat_lit 1048593), (nat_lit
  11)), ((nat_lit 273), (nat_lit 11)), ((nat_lit 4313841664), (nat_lit 12)), ((nat_lit
  4297129984), (nat_lit 12)), ((nat_lit 4563533824), (nat_lit 12)), ((nat_lit 4296146944),
  (nat_lit 12)), ((nat_lit 4312797184), (nat_lit 12)), ((nat_lit 4297068544), (nat_lit 12)),
  ((nat_lit 18878464), (nat_lit 12)), ((nat_lit 4563472384), (nat_lit 12)), ((nat_lit 4296085504),
  (nat_lit 12)), ((nat_lit 2166784), (nat_lit 12)), ((nat_lit 4295102464), (nat_lit 12)),
  ((nat_lit 268570624), (nat_lit 12)), ((nat_lit 1183744), (nat_lit 12)), ((nat_lit 4563410944),
  (nat_lit 12)), ((nat_lit 4311752704), (nat_lit 12)), ((nat_lit 285220864), (nat_lit 12)),
  ((nat_lit 4296024064), (nat_lit 12)), ((nat_lit 17833984), (nat_lit 12)), ((nat_lit 4295041024),
  (nat_lit 12)), ((nat_lit 268509184), (nat_lit 12)), ((nat_lit 1122304), (nat_lit 12)), ((nat_lit
  4297064704), (nat_lit 12)), ((nat_lit 18874624), (nat_lit 12)), ((nat_lit 4296081664), (nat_lit
  12)), ((nat_lit 2162944), (nat_lit 12)), ((nat_lit 4295098624), (nat_lit 12)), ((nat_lit
  268566784), (nat_lit 12)), ((nat_lit 1179904), (nat_lit 12)), ((nat_lit 4296020224), (nat_lit
  12)), ((nat_lit 17830144), (nat_lit 12)), ((nat_lit 4295037184), (nat_lit 12)), ((nat_lit
  1118464), (nat_lit 12)), ((nat_lit 135424), (nat_lit 12)), ((nat_lit 4294975744), (nat_lit 12)),
  ((nat_lit 16785664), (nat_lit 12)), ((nat_lit 73984), (nat_lit 12)), ((nat_lit 4297064464),
  (nat_lit 12)), ((nat_lit 18874384), (nat_lit 12)), ((nat_lit 4296081424), (nat_lit 12)),
  ((nat_lit 2162704), (nat_lit 12)), ((nat_lit 4295098384), (nat_lit 12)), ((nat_lit 268566544),
  (nat_lit 12)), ((nat_lit 1179664), (nat_lit 12)), ((nat_lit 4296019984), (nat_lit 12)),
  ((nat_lit 2101264), (nat_lit 12)), ((nat_lit 4295036944), (nat_lit 12)), ((nat_lit 268505104),
  (nat_lit 12)), ((nat_lit 1118224), (nat_lit 12)), ((nat_lit 4294975504), (nat_lit 12)),
  ((nat_lit 268443664), (nat_lit 12)), ((nat_lit 1056784), (nat_lit 12)), ((nat_lit 2097424),
  (nat_lit 12)), ((nat_lit 1114384), (nat_lit 12)), ((nat_lit 131344), (nat_lit 12)), ((nat_lit
  1052944), (nat_lit 12)), ((nat_lit 69904), (nat_lit 12)), ((nat_lit 8464), (nat_lit 12)),
  ((nat_lit 4580179969), (nat_lit 12)), ((nat_lit 4312793089), (nat_lit 12)), ((nat_lit
  4297064449), (nat_lit 12)), ((nat_lit 18874369), (nat_lit 12)), ((nat_lit 4563468289), (nat_lit
  12)), ((nat_lit 4296081409), (nat_lit 4)), ((nat_lit 2162689), (nat_lit 12)), ((nat_lit
  4295098369), (nat_lit 12)), ((nat_lit 268566529), (nat_lit 12)), ((nat_lit 1179649), (nat_lit
  12)), ((nat_lit 4563406849), (nat_lit 12)), ((nat_lit 4311748609), (nat_lit 12)), ((nat_lit
  285216769), (nat_lit 12)), ((nat_lit 4296019969), (nat_lit 12)), ((nat_lit 17829889), (nat_lit
  12)), ((nat_lit 4295036929), (nat_lit 12)), ((nat_lit 268505089), (nat_lit 12)), ((nat_lit
  1118209), (nat_lit 12)), ((nat_lit 4563403009), (nat_lit 12)), ((nat_lit 4311744769), (nat_lit
  12)), ((nat_lit 285212929), (nat_lit 12)), ((nat_lit 4296016129), (nat_lit 12)), ((nat_lit
  17826049), (nat_lit 12)), ((nat_lit 4295033089), (nat_lit 12)), ((nat_lit 268501249), (nat_lit
  12)), ((nat_lit 1114369), (nat_lit 12)), ((nat_lit 131329), (nat_lit 12)), ((nat_lit
  4294971649), (nat_lit 12)), ((nat_lit 16781569), (nat_lit 12)), ((nat_lit 69889), (nat_lit 12)),
  ((nat_lit 4563402769), (nat_lit 12)), ((nat_lit 4311744529), (nat_lit 12)), ((nat_lit
  285212689), (nat_lit 12)), ((nat_lit 4296015889), (nat_lit 12)), ((nat_lit 17825809), (nat_lit
  12)), ((nat_lit 2097169), (nat_lit 12)), ((nat_lit 4295032849), (nat_lit 12)), ((nat_lit
  268501009), (nat_lit 12)), ((nat_lit 1114129), (nat_lit 12)), ((nat_lit 4294971409), (nat_lit
  12)), ((nat_lit 268439569), (nat_lit 12)), ((nat_lit 1052689), (nat_lit 12)), ((nat_lit
  268435729), (nat_lit 12)), ((nat_lit 16777489), (nat_lit 12)), ((nat_lit 1048849), (nat_lit
  12)), ((nat_lit 65809), (nat_lit 12)), ((nat_lit 4369), (nat_lit 12)), ((nat_lit 4563402754),
  (nat_lit 12)), ((nat_lit 4311744514), (nat_lit 12)), ((nat_lit 285212674), (nat_lit 12)),
  ((nat_lit 4296015874), (nat_lit 12)), ((nat_lit 17825794), (nat_lit 12)), ((nat_lit 4295032834),
  (nat_lit 12)), ((nat_lit 268500994), (nat_lit 12)), ((nat_lit 1114114), (nat_lit 12)), ((nat_lit
  4294967554), (nat_lit 12)), ((nat_lit 16777474), (nat_lit 12)), ((nat_lit 65794), (nat_lit 12)),
  ((nat_lit 4294967314), (nat_lit 12)), ((nat_lit 268435474), (nat_lit 12)), ((nat_lit 1048594),
  (nat_lit 12)), ((nat_lit 274), (nat_lit 12))]

theorem sec15 : tau15.sectorOk 9 Ds15 := by
  unfold GaussCert.Tab.sectorOk
  decide +kernel

theorem mem15_0 : memberK tE0 3 6 (nat_lit 4) Ds15
    [(nat_lit 0), (nat_lit 4), (nat_lit 5)] = true := by decide +kernel

/-- Labels with positive powers on the lines 0, 4, 5, and their orders. -/
def labels15_0 : List (ℕ × ℕ) := [((nat_lit 1058281055831), (nat_lit 3)), ((nat_lit
  1058281055591), (nat_lit 3)), ((nat_lit
  1058281051751), (nat_lit 3)), ((nat_lit 1058264278631), (nat_lit 3)), ((nat_lit 1058012620391),
  (nat_lit 3)), ((nat_lit 1053986088551), (nat_lit 3)), ((nat_lit 1058281055847), (nat_lit 3)),
  ((nat_lit 1058281055848), (nat_lit 3)), ((nat_lit 1058281055849), (nat_lit 2)), ((nat_lit
  1058281055850), (nat_lit 2))]

theorem lab15_0 : allK (fun u => labelK (nat_lit 3) (nat_lit 15) [(nat_lit 0), (nat_lit 4),
  (nat_lit 5)]
    [(nat_lit 1), (nat_lit 2), (nat_lit 3), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL0 u.1 u.2)
      labels15_0 = true :=
  by decide +kernel

theorem mem15_1 : memberK tE0 3 6 (nat_lit 4) Ds15
    [(nat_lit 3), (nat_lit 4), (nat_lit 5)] = true := by decide +kernel

/-- Labels with positive powers on the lines 3, 4, 5, and their orders. -/
def labels15_1 : List (ℕ × ℕ) := [((nat_lit 1058281059941), (nat_lit 3)), ((nat_lit
  1058281072229), (nat_lit 2)), ((nat_lit
  1058281059926), (nat_lit 3)), ((nat_lit 1058281059686), (nat_lit 3)), ((nat_lit 1058264282726),
  (nat_lit 3)), ((nat_lit 1058012624486), (nat_lit 3)), ((nat_lit 1053986092646), (nat_lit 3)),
  ((nat_lit 1058281059942), (nat_lit 3)), ((nat_lit 1058281125478), (nat_lit 3)), ((nat_lit
  1058281064038), (nat_lit 3)), ((nat_lit 1058281129574), (nat_lit 3)), ((nat_lit 1058282178150),
  (nat_lit 3)), ((nat_lit 1058281068134), (nat_lit 2)), ((nat_lit 1058013681254), (nat_lit 3)),
  ((nat_lit 1058282116710), (nat_lit 2)), ((nat_lit 1058264356454), (nat_lit 3)), ((nat_lit
  1058281133670), (nat_lit 2)), ((nat_lit 1058281072230), (nat_lit 2))]

theorem lab15_1 : allK (fun u => labelK (nat_lit 3) (nat_lit 15) [(nat_lit 3), (nat_lit 4),
  (nat_lit 5)]
    [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL0 u.1 u.2)
      labels15_1 = true :=
  by decide +kernel

theorem mem15_2 : memberK tE2 4 6 (nat_lit 11) Ds15
    [(nat_lit 1), (nat_lit 0), (nat_lit 4), (nat_lit 5)] = true := by decide +kernel

/-- Labels with positive powers on the lines 0, 1, 4, 5, and their orders. -/
def labels15_2 : List (ℕ × ℕ) := [((nat_lit 1058281055607), (nat_lit 3)), ((nat_lit
  1058281051767), (nat_lit 3)), ((nat_lit
  1058264278647), (nat_lit 3)), ((nat_lit 1058012620407), (nat_lit 3)), ((nat_lit 1053986088567),
  (nat_lit 3)), ((nat_lit 1058281055863), (nat_lit 3)), ((nat_lit 1058282104439), (nat_lit 3)),
  ((nat_lit 1058281121399), (nat_lit 3)), ((nat_lit 1058281055623), (nat_lit 3)), ((nat_lit
  1058281051783), (nat_lit 3)), ((nat_lit 1058264278663), (nat_lit 3)), ((nat_lit 1058012620423),
  (nat_lit 3)), ((nat_lit 1053986088583), (nat_lit 3)), ((nat_lit 1058281055879), (nat_lit 3)),
  ((nat_lit 1058282104455), (nat_lit 3)), ((nat_lit 1058281121415), (nat_lit 2)), ((nat_lit
  1058281055639), (nat_lit 3)), ((nat_lit 1058281051799), (nat_lit 3)), ((nat_lit 1058264278679),
  (nat_lit 3)), ((nat_lit 1058012620439), (nat_lit 3)), ((nat_lit 1053986088599), (nat_lit 3)),
  ((nat_lit 1058281055895), (nat_lit 2)), ((nat_lit 1058281121431), (nat_lit 2)), ((nat_lit
  1058281055911), (nat_lit 2)), ((nat_lit 1058281055608), (nat_lit 3)), ((nat_lit 1058281051768),
  (nat_lit 3)), ((nat_lit 1058264278648), (nat_lit 3)), ((nat_lit 1058012620408), (nat_lit 3)),
  ((nat_lit 1053986088568), (nat_lit 3)), ((nat_lit 1058281055864), (nat_lit 3)), ((nat_lit
  1058282104440), (nat_lit 3)), ((nat_lit 1058281121400), (nat_lit 1)), ((nat_lit 1058281055624),
  (nat_lit 3)), ((nat_lit 1058281051784), (nat_lit 3)), ((nat_lit 1058264278664), (nat_lit 3)),
  ((nat_lit 1058012620424), (nat_lit 3)), ((nat_lit 1053986088584), (nat_lit 3)), ((nat_lit
  1058281055880), (nat_lit 2)), ((nat_lit 1058281121416), (nat_lit 2)), ((nat_lit 1058281055896),
  (nat_lit 2)), ((nat_lit 1058281055609), (nat_lit 3)), ((nat_lit 1058281051769), (nat_lit 3)),
  ((nat_lit 1058264278649), (nat_lit 3)), ((nat_lit 1058012620409), (nat_lit 3)), ((nat_lit
  1053986088569), (nat_lit 3)), ((nat_lit 1058281055865), (nat_lit 2)), ((nat_lit 1058281121401),
  (nat_lit 1)), ((nat_lit 1058281055881), (nat_lit 2)), ((nat_lit 1058281055866), (nat_lit 2))]

theorem lab15_2 : allK (fun u => labelK (nat_lit 4) (nat_lit 15) [(nat_lit 1), (nat_lit 0),
  (nat_lit 4), (nat_lit 5)]
    [(nat_lit 2), (nat_lit 3), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL2 u.1 u.2) labels15_2 =
      true :=
  by decide +kernel

theorem mem15_3 : memberK tE2 4 6 (nat_lit 11) Ds15
    [(nat_lit 2), (nat_lit 0), (nat_lit 5), (nat_lit 4)] = true := by decide +kernel

/-- Labels with positive powers on the lines 0, 2, 4, 5, and their orders. -/
def labels15_3 : List (ℕ × ℕ) := [((nat_lit 1058281056087), (nat_lit 3)), ((nat_lit
  1058281052007), (nat_lit 3)), ((nat_lit
  1058264278887), (nat_lit 3)), ((nat_lit 1058012620647), (nat_lit 3)), ((nat_lit 1053986088807),
  (nat_lit 3)), ((nat_lit 1058281056103), (nat_lit 3)), ((nat_lit 1058282104679), (nat_lit 3)),
  ((nat_lit 1058281121639), (nat_lit 3)), ((nat_lit 1053986089063), (nat_lit 3)), ((nat_lit
  1058281056359), (nat_lit 3)), ((nat_lit 1058281121895), (nat_lit 3)), ((nat_lit 1058281056615),
  (nat_lit 2)), ((nat_lit 1058281056088), (nat_lit 3)), ((nat_lit 1058281052008), (nat_lit 3)),
  ((nat_lit 1058264278888), (nat_lit 3)), ((nat_lit 1058012620648), (nat_lit 3)), ((nat_lit
  1053986088808), (nat_lit 3)), ((nat_lit 1058281056104), (nat_lit 3)), ((nat_lit 1058282104680),
  (nat_lit 1)), ((nat_lit 1058281121640), (nat_lit 3)), ((nat_lit 1058281056360), (nat_lit 2)),
  ((nat_lit 1058281056105), (nat_lit 2)), ((nat_lit 1058281056361), (nat_lit 2)), ((nat_lit
  1058281056106), (nat_lit 2))]

theorem lab15_3 : allK (fun u => labelK (nat_lit 4) (nat_lit 15) [(nat_lit 2), (nat_lit 0),
  (nat_lit 5), (nat_lit 4)]
    [(nat_lit 1), (nat_lit 3), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL2 u.1 u.2) labels15_3 =
      true :=
  by decide +kernel

theorem mem15_4 : memberK tE1 4 6 (nat_lit 9) Ds15
    [(nat_lit 0), (nat_lit 3), (nat_lit 4), (nat_lit 5)] = true := by decide +kernel

/-- Labels with positive powers on the lines 0, 3, 4, 5, and their orders. -/
def labels15_4 : List (ℕ × ℕ) := [((nat_lit 1058281059927), (nat_lit 3)), ((nat_lit
  1058281133655), (nat_lit 2)), ((nat_lit
  1058281059687), (nat_lit 3)), ((nat_lit 1058282116455), (nat_lit 2)), ((nat_lit 1058264282727),
  (nat_lit 3)), ((nat_lit 1058012624487), (nat_lit 3)), ((nat_lit 1053986092647), (nat_lit 3)),
  ((nat_lit 1058281059943), (nat_lit 3)), ((nat_lit 1058281125479), (nat_lit 3)), ((nat_lit
  1058282174055), (nat_lit 3)), ((nat_lit 1058281064039), (nat_lit 2)), ((nat_lit 1058013677159),
  (nat_lit 3)), ((nat_lit 1058282112615), (nat_lit 2)), ((nat_lit 1058264352359), (nat_lit 3)),
  ((nat_lit 1058281129575), (nat_lit 2)), ((nat_lit 1058265400935), (nat_lit 3)), ((nat_lit
  1058013742695), (nat_lit 3)), ((nat_lit 1058282178151), (nat_lit 2)), ((nat_lit 1058281068135),
  (nat_lit 2)), ((nat_lit 1058013681255), (nat_lit 2)), ((nat_lit 1058282116711), (nat_lit 2)),
  ((nat_lit 1058264356455), (nat_lit 2)), ((nat_lit 1058281133671), (nat_lit 2)), ((nat_lit
  1058281072231), (nat_lit 2)), ((nat_lit 1058012624488), (nat_lit 3)), ((nat_lit 1053986092648),
  (nat_lit 3)), ((nat_lit 1058281059944), (nat_lit 2)), ((nat_lit 1058281125480), (nat_lit 2)),
  ((nat_lit 1058281064040), (nat_lit 2)), ((nat_lit 1058281059945), (nat_lit 2)), ((nat_lit
  1058281059946), (nat_lit 2))]

theorem lab15_4 : allK (fun u => labelK (nat_lit 4) (nat_lit 15) [(nat_lit 0), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)]
    [(nat_lit 1), (nat_lit 2), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL1 u.1 u.2) labels15_4 =
      true :=
  by decide +kernel

theorem mem15_5 : memberK tE3 4 6 (nat_lit 11) Ds15
    [(nat_lit 1), (nat_lit 2), (nat_lit 4), (nat_lit 5)] = true := by decide +kernel

/-- Labels with positive powers on the lines 1, 2, 4, 5, and their orders. -/
def labels15_5 : List (ℕ × ℕ) := [((nat_lit 1058281056117), (nat_lit 3)), ((nat_lit
  1058281052022), (nat_lit 3)), ((nat_lit
  1058264278902), (nat_lit 3)), ((nat_lit 1058012620662), (nat_lit 3)), ((nat_lit 1053986088822),
  (nat_lit 3)), ((nat_lit 1058281056118), (nat_lit 3)), ((nat_lit 1058282104694), (nat_lit 3)),
  ((nat_lit 1058264344438), (nat_lit 3)), ((nat_lit 1058012686198), (nat_lit 3)), ((nat_lit
  1058281121654), (nat_lit 3)), ((nat_lit 1058264279158), (nat_lit 3)), ((nat_lit 1058012620918),
  (nat_lit 3)), ((nat_lit 1053986089078), (nat_lit 3)), ((nat_lit 1058281056374), (nat_lit 3)),
  ((nat_lit 1058012686454), (nat_lit 3)), ((nat_lit 1053986154614), (nat_lit 3)), ((nat_lit
  1058281121910), (nat_lit 3)), ((nat_lit 1058264279414), (nat_lit 3)), ((nat_lit 1053986089334),
  (nat_lit 3)), ((nat_lit 1058281056630), (nat_lit 2)), ((nat_lit 1058281052038), (nat_lit 3)),
  ((nat_lit 1058264278918), (nat_lit 3)), ((nat_lit 1058012620678), (nat_lit 3)), ((nat_lit
  1053986088838), (nat_lit 3)), ((nat_lit 1058281056134), (nat_lit 3)), ((nat_lit 1058282104710),
  (nat_lit 3)), ((nat_lit 1058012686214), (nat_lit 3)), ((nat_lit 1053986154374), (nat_lit 3)),
  ((nat_lit 1058281121670), (nat_lit 3)), ((nat_lit 1058264279174), (nat_lit 3)), ((nat_lit
  1058012620934), (nat_lit 3)), ((nat_lit 1053986089094), (nat_lit 3)), ((nat_lit 1058281056390),
  (nat_lit 3)), ((nat_lit 1058281052054), (nat_lit 3)), ((nat_lit 1058264278934), (nat_lit 3)),
  ((nat_lit 1058012620694), (nat_lit 3)), ((nat_lit 1053986088854), (nat_lit 3)), ((nat_lit
  1058281056150), (nat_lit 2)), ((nat_lit 1058281121686), (nat_lit 1)), ((nat_lit 1058012620950),
  (nat_lit 3)), ((nat_lit 1053986089110), (nat_lit 3)), ((nat_lit 1058281056406), (nat_lit 2)),
  ((nat_lit 1058281052070), (nat_lit 2)), ((nat_lit 1058264278950), (nat_lit 2)), ((nat_lit
  1058012620710), (nat_lit 2)), ((nat_lit 1053986088870), (nat_lit 2)), ((nat_lit 1058281056166),
  (nat_lit 1))]

theorem lab15_5 : allK (fun u => labelK (nat_lit 4) (nat_lit 15) [(nat_lit 1), (nat_lit 2),
  (nat_lit 4), (nat_lit 5)]
    [(nat_lit 0), (nat_lit 3), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL3 u.1 u.2) labels15_5 =
      true :=
  by decide +kernel

theorem mem15_6 : memberK tE2 4 6 (nat_lit 11) Ds15
    [(nat_lit 1), (nat_lit 3), (nat_lit 4), (nat_lit 5)] = true := by decide +kernel

/-- Labels with positive powers on the lines 1, 3, 4, 5, and their orders. -/
def labels15_6 : List (ℕ × ℕ) := [((nat_lit 1058281059957), (nat_lit 3)), ((nat_lit
  1058281133685), (nat_lit 2)), ((nat_lit
  1058281072245), (nat_lit 2)), ((nat_lit 1058281059702), (nat_lit 3)), ((nat_lit 1058282177910),
  (nat_lit 3)), ((nat_lit 1058264282742), (nat_lit 3)), ((nat_lit 1053986092662), (nat_lit 3)),
  ((nat_lit 1058281059958), (nat_lit 3)), ((nat_lit 1058282108534), (nat_lit 3)), ((nat_lit
  1058264348278), (nat_lit 3)), ((nat_lit 1058281125494), (nat_lit 3)), ((nat_lit 1058264286838),
  (nat_lit 3)), ((nat_lit 1058281064054), (nat_lit 3)), ((nat_lit 1058282112630), (nat_lit 3)),
  ((nat_lit 1058281129590), (nat_lit 1)), ((nat_lit 1058265400950), (nat_lit 3)), ((nat_lit
  1058013742710), (nat_lit 3)), ((nat_lit 1053987210870), (nat_lit 3)), ((nat_lit 1058282178166),
  (nat_lit 1)), ((nat_lit 1058264290934), (nat_lit 3)), ((nat_lit 1058281068150), (nat_lit 2)),
  ((nat_lit 1058013681270), (nat_lit 3)), ((nat_lit 1058282116726), (nat_lit 2)), ((nat_lit
  1058264356470), (nat_lit 2)), ((nat_lit 1058281133686), (nat_lit 1)), ((nat_lit 1058281072246),
  (nat_lit 2)), ((nat_lit 1058281059718), (nat_lit 3)), ((nat_lit 1058264282758), (nat_lit 3)),
  ((nat_lit 1053986092678), (nat_lit 3)), ((nat_lit 1058281059974), (nat_lit 3)), ((nat_lit
  1058282108550), (nat_lit 3)), ((nat_lit 1058264348294), (nat_lit 3)), ((nat_lit 1058281125510),
  (nat_lit 2)), ((nat_lit 1058264286854), (nat_lit 3)), ((nat_lit 1058281064070), (nat_lit 2)),
  ((nat_lit 1058264282774), (nat_lit 3)), ((nat_lit 1053986092694), (nat_lit 3)), ((nat_lit
  1058281059990), (nat_lit 2))]

theorem lab15_6 : allK (fun u => labelK (nat_lit 4) (nat_lit 15) [(nat_lit 1), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)]
    [(nat_lit 0), (nat_lit 2), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL2 u.1 u.2) labels15_6 =
      true :=
  by decide +kernel

theorem mem15_7 : memberK tE2 4 6 (nat_lit 11) Ds15
    [(nat_lit 2), (nat_lit 3), (nat_lit 5), (nat_lit 4)] = true := by decide +kernel

/-- Labels with positive powers on the lines 2, 3, 4, 5, and their orders. -/
def labels15_7 : List (ℕ × ℕ) := [((nat_lit 1058281060197), (nat_lit 3)), ((nat_lit
  1058282116965), (nat_lit 2)), ((nat_lit
  1058281072485), (nat_lit 2)), ((nat_lit 1058282178390), (nat_lit 3)), ((nat_lit 1058012624742),
  (nat_lit 3)), ((nat_lit 1058281060198), (nat_lit 3)), ((nat_lit 1058282108774), (nat_lit 3)),
  ((nat_lit 1058012690278), (nat_lit 3)), ((nat_lit 1058281125734), (nat_lit 3)), ((nat_lit
  1058012628838), (nat_lit 3)), ((nat_lit 1058281064294), (nat_lit 3)), ((nat_lit 1058282112870),
  (nat_lit 1)), ((nat_lit 1058281129830), (nat_lit 3)), ((nat_lit 1058265401190), (nat_lit 3)),
  ((nat_lit 1058013742950), (nat_lit 3)), ((nat_lit 1053987211110), (nat_lit 3)), ((nat_lit
  1058282178406), (nat_lit 1)), ((nat_lit 1058012632934), (nat_lit 3)), ((nat_lit 1058281068390),
  (nat_lit 2)), ((nat_lit 1058013681510), (nat_lit 2)), ((nat_lit 1058282116966), (nat_lit 1)),
  ((nat_lit 1058264356710), (nat_lit 3)), ((nat_lit 1058281133926), (nat_lit 2)), ((nat_lit
  1058281072486), (nat_lit 2)), ((nat_lit 1058012624998), (nat_lit 3)), ((nat_lit 1058281060454),
  (nat_lit 3)), ((nat_lit 1058013673574), (nat_lit 3)), ((nat_lit 1058282109030), (nat_lit 2)),
  ((nat_lit 1058012690534), (nat_lit 3)), ((nat_lit 1058281125990), (nat_lit 3)), ((nat_lit
  1058012629094), (nat_lit 3)), ((nat_lit 1058281064550), (nat_lit 2))]

theorem lab15_7 : allK (fun u => labelK (nat_lit 4) (nat_lit 15) [(nat_lit 2), (nat_lit 3),
  (nat_lit 5), (nat_lit 4)]
    [(nat_lit 0), (nat_lit 1), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL2 u.1 u.2) labels15_7 =
      true :=
  by decide +kernel

theorem mem15_8 : memberK tE5 5 6 (nat_lit 27) Ds15
    [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 5), (nat_lit 4)] = true := by decide +kernel

/-- Labels with positive powers on the lines 0, 1, 2, 4, 5, and their orders. -/
def labels15_8 : List (ℕ × ℕ) := [((nat_lit 1058012616567), (nat_lit 3)), ((nat_lit
  1053986084727), (nat_lit 3)), ((nat_lit
  1058281052023), (nat_lit 3)), ((nat_lit 1057995843447), (nat_lit 3)), ((nat_lit 1053969311607),
  (nat_lit 3)), ((nat_lit 1058264278903), (nat_lit 3)), ((nat_lit 1053717653367), (nat_lit 3)),
  ((nat_lit 1058012620663), (nat_lit 3)), ((nat_lit 1049691121527), (nat_lit 3)), ((nat_lit
  1053986088823), (nat_lit 3)), ((nat_lit 1058281056119), (nat_lit 3)), ((nat_lit 1058265327479),
  (nat_lit 3)), ((nat_lit 1058013669239), (nat_lit 3)), ((nat_lit 1058282104695), (nat_lit 3)),
  ((nat_lit 1058264344439), (nat_lit 3)), ((nat_lit 1058012686199), (nat_lit 3)), ((nat_lit
  1053986154359), (nat_lit 3)), ((nat_lit 1058281121655), (nat_lit 3)), ((nat_lit 1058282170231),
  (nat_lit 0)), ((nat_lit 1058264279159), (nat_lit 3)), ((nat_lit 1053986089079), (nat_lit 3)),
  ((nat_lit 1058281056375), (nat_lit 3)), ((nat_lit 1058265327735), (nat_lit 3)), ((nat_lit
  1058282104951), (nat_lit 2)), ((nat_lit 1058281121911), (nat_lit 1)), ((nat_lit 1058264279415),
  (nat_lit 3)), ((nat_lit 1053986089335), (nat_lit 3)), ((nat_lit 1058281056631), (nat_lit 2)),
  ((nat_lit 1058012616583), (nat_lit 3)), ((nat_lit 1058281052039), (nat_lit 3)), ((nat_lit
  1058247501703), (nat_lit 3)), ((nat_lit 1057995843463), (nat_lit 3)), ((nat_lit 1053969311623),
  (nat_lit 3)), ((nat_lit 1058264278919), (nat_lit 3)), ((nat_lit 1053717653383), (nat_lit 3)),
  ((nat_lit 1058012620679), (nat_lit 3)), ((nat_lit 1053986088839), (nat_lit 3)), ((nat_lit
  1058281056135), (nat_lit 3)), ((nat_lit 1058265327495), (nat_lit 3)), ((nat_lit 1058282104711),
  (nat_lit 1)), ((nat_lit 1058012686215), (nat_lit 3)), ((nat_lit 1053986154375), (nat_lit 3)),
  ((nat_lit 1058281121671), (nat_lit 2)), ((nat_lit 1058247501959), (nat_lit 3)), ((nat_lit
  1058264279175), (nat_lit 3)), ((nat_lit 1053986089095), (nat_lit 3)), ((nat_lit 1058281056391),
  (nat_lit 2)), ((nat_lit 1058281121927), (nat_lit 2)), ((nat_lit 1058281052055), (nat_lit 3)),
  ((nat_lit 1058247501719), (nat_lit 3)), ((nat_lit 1057995843479), (nat_lit 3)), ((nat_lit
  1053969311639), (nat_lit 3)), ((nat_lit 1058264278935), (nat_lit 3)), ((nat_lit 1053717653399),
  (nat_lit 3)), ((nat_lit 1058012620695), (nat_lit 3)), ((nat_lit 1053986088855), (nat_lit 3)),
  ((nat_lit 1058281056151), (nat_lit 2)), ((nat_lit 1058282104727), (nat_lit 1)), ((nat_lit
  1058281121687), (nat_lit 2)), ((nat_lit 1058281056407), (nat_lit 2)), ((nat_lit 1058281056167),
  (nat_lit 2)), ((nat_lit 1058012616568), (nat_lit 3)), ((nat_lit 1058281052024), (nat_lit 3)),
  ((nat_lit 1058247501688), (nat_lit 3)), ((nat_lit 1057995843448), (nat_lit 3)), ((nat_lit
  1053969311608), (nat_lit 3)), ((nat_lit 1058264278904), (nat_lit 3)), ((nat_lit 1057744185208),
  (nat_lit 3)), ((nat_lit 1053717653368), (nat_lit 3)), ((nat_lit 1058012620664), (nat_lit 3)),
  ((nat_lit 1053986088824), (nat_lit 3)), ((nat_lit 1058281056120), (nat_lit 3)), ((nat_lit
  1058282104696), (nat_lit 1)), ((nat_lit 1058012686200), (nat_lit 3)), ((nat_lit 1053986154360),
  (nat_lit 3)), ((nat_lit 1058281121656), (nat_lit 1)), ((nat_lit 1058282170232), (nat_lit 0)),
  ((nat_lit 1058264279160), (nat_lit 3)), ((nat_lit 1053986089080), (nat_lit 3)), ((nat_lit
  1058281056376), (nat_lit 2)), ((nat_lit 1058281121912), (nat_lit 1)), ((nat_lit 1058247501704),
  (nat_lit 3)), ((nat_lit 1057995843464), (nat_lit 3)), ((nat_lit 1058264278920), (nat_lit 3)),
  ((nat_lit 1057744185224), (nat_lit 3)), ((nat_lit 1053717653384), (nat_lit 3)), ((nat_lit
  1058012620680), (nat_lit 3)), ((nat_lit 1049691121544), (nat_lit 3)), ((nat_lit 1053986088840),
  (nat_lit 3)), ((nat_lit 1058281056136), (nat_lit 2)), ((nat_lit 1058282104712), (nat_lit 1)),
  ((nat_lit 1058281121672), (nat_lit 2)), ((nat_lit 1058281056392), (nat_lit 2)), ((nat_lit
  1058281056152), (nat_lit 2)), ((nat_lit 1058012616569), (nat_lit 3)), ((nat_lit 1058281052025),
  (nat_lit 3)), ((nat_lit 1058247501689), (nat_lit 3)), ((nat_lit 1057995843449), (nat_lit 3)),
  ((nat_lit 1058264278905), (nat_lit 3)), ((nat_lit 1057744185209), (nat_lit 3)), ((nat_lit
  1053717653369), (nat_lit 3)), ((nat_lit 1058012620665), (nat_lit 3)), ((nat_lit 1053986088825),
  (nat_lit 3)), ((nat_lit 1058281056121), (nat_lit 2)), ((nat_lit 1058281121657), (nat_lit 1)),
  ((nat_lit 1058281056377), (nat_lit 2)), ((nat_lit 1058281056137), (nat_lit 2)), ((nat_lit
  1058264278906), (nat_lit 2)), ((nat_lit 1053986088826), (nat_lit 2)), ((nat_lit 1058281056122),
  (nat_lit 2))]

theorem lab15_8 : allK (fun u => labelK (nat_lit 5) (nat_lit 15) [(nat_lit 0), (nat_lit 1),
  (nat_lit 2), (nat_lit 5), (nat_lit 4)]
    [(nat_lit 3), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL5 u.1 u.2) labels15_8 = true :=
  by decide +kernel

theorem mem15_9 : memberK tE4 5 6 (nat_lit 21) Ds15
    [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 4), (nat_lit 5)] = true := by decide +kernel

/-- Labels with positive powers on the lines 0, 1, 3, 4, 5, and their orders. -/
def labels15_9 : List (ℕ × ℕ) := [((nat_lit 1058281059703), (nat_lit 3)), ((nat_lit
  1058282173815), (nat_lit 3)), ((nat_lit
  1058282112375), (nat_lit 3)), ((nat_lit 1058265400695), (nat_lit 3)), ((nat_lit 1058282177911),
  (nat_lit 2)), ((nat_lit 1058282116471), (nat_lit 2)), ((nat_lit 1058264282743), (nat_lit 3)),
  ((nat_lit 1058012624503), (nat_lit 3)), ((nat_lit 1053986092663), (nat_lit 3)), ((nat_lit
  1058281059959), (nat_lit 3)), ((nat_lit 1058265331319), (nat_lit 3)), ((nat_lit 1058282108535),
  (nat_lit 3)), ((nat_lit 1058281125495), (nat_lit 1)), ((nat_lit 1058265396855), (nat_lit 3)),
  ((nat_lit 1058013738615), (nat_lit 3)), ((nat_lit 1053987206775), (nat_lit 3)), ((nat_lit
  1058264286839), (nat_lit 3)), ((nat_lit 1058281064055), (nat_lit 2)), ((nat_lit 1057996899959),
  (nat_lit 3)), ((nat_lit 1058265335415), (nat_lit 3)), ((nat_lit 1058013677175), (nat_lit 3)),
  ((nat_lit 1053987145335), (nat_lit 3)), ((nat_lit 1058282112631), (nat_lit 2)), ((nat_lit
  1058247575159), (nat_lit 3)), ((nat_lit 1058264352375), (nat_lit 2)), ((nat_lit 1058281129591),
  (nat_lit 1)), ((nat_lit 1058248623735), (nat_lit 3)), ((nat_lit 1057996965495), (nat_lit 3)),
  ((nat_lit 1053970433655), (nat_lit 3)), ((nat_lit 1058265400951), (nat_lit 2)), ((nat_lit
  1058013742711), (nat_lit 2)), ((nat_lit 1053987210871), (nat_lit 2)), ((nat_lit 1058282178167),
  (nat_lit 1)), ((nat_lit 1058264290935), (nat_lit 2)), ((nat_lit 1058281068151), (nat_lit 2)),
  ((nat_lit 1058013681271), (nat_lit 2)), ((nat_lit 1058282116727), (nat_lit 2)), ((nat_lit
  1058247579255), (nat_lit 2)), ((nat_lit 1058264356471), (nat_lit 2)), ((nat_lit 1058281133687),
  (nat_lit 1)), ((nat_lit 1058281072247), (nat_lit 2)), ((nat_lit 1058281059719), (nat_lit 3)),
  ((nat_lit 1058264282759), (nat_lit 3)), ((nat_lit 1058012624519), (nat_lit 3)), ((nat_lit
  1053986092679), (nat_lit 3)), ((nat_lit 1058281059975), (nat_lit 2)), ((nat_lit 1058265331335),
  (nat_lit 3)), ((nat_lit 1058282108551), (nat_lit 2)), ((nat_lit 1058281125511), (nat_lit 2)),
  ((nat_lit 1058264286855), (nat_lit 2)), ((nat_lit 1058281064071), (nat_lit 2)), ((nat_lit
  1058264282775), (nat_lit 2)), ((nat_lit 1053986092695), (nat_lit 2)), ((nat_lit 1058281059991),
  (nat_lit 2)), ((nat_lit 1058281059704), (nat_lit 3)), ((nat_lit 1058012624504), (nat_lit 3)),
  ((nat_lit 1053986092664), (nat_lit 3)), ((nat_lit 1058281059960), (nat_lit 2)), ((nat_lit
  1058282108536), (nat_lit 2)), ((nat_lit 1058281125496), (nat_lit 1)), ((nat_lit 1058264286840),
  (nat_lit 2)), ((nat_lit 1058281064056), (nat_lit 2)), ((nat_lit 1058281059720), (nat_lit 2)),
  ((nat_lit 1058012624520), (nat_lit 2)), ((nat_lit 1053986092680), (nat_lit 2)), ((nat_lit
  1058281059976), (nat_lit 2)), ((nat_lit 1058281059705), (nat_lit 2)), ((nat_lit 1058012624505),
  (nat_lit 2)), ((nat_lit 1053986092665), (nat_lit 2)), ((nat_lit 1058281059961), (nat_lit 2))]

theorem lab15_9 : allK (fun u => labelK (nat_lit 5) (nat_lit 15) [(nat_lit 0), (nat_lit 3),
  (nat_lit 1), (nat_lit 4), (nat_lit 5)]
    [(nat_lit 2), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL4 u.1 u.2) labels15_9 = true :=
  by decide +kernel

theorem mem15_10 : memberK tE4 5 6 (nat_lit 21) Ds15
    [(nat_lit 0), (nat_lit 3), (nat_lit 2), (nat_lit 5), (nat_lit 4)] = true := by decide +kernel

/-- Labels with positive powers on the lines 0, 2, 3, 4, 5, and their orders. -/
def labels15_10 : List (ℕ × ℕ) := [((nat_lit 1058282174295), (nat_lit 3)), ((nat_lit
  1058281129815), (nat_lit 3)), ((nat_lit
  1058013742935), (nat_lit 3)), ((nat_lit 1058282178391), (nat_lit 2)), ((nat_lit 1058281133911),
  (nat_lit 2)), ((nat_lit 1058012624743), (nat_lit 3)), ((nat_lit 1058281060199), (nat_lit 3)),
  ((nat_lit 1058282108775), (nat_lit 1)), ((nat_lit 1058281125735), (nat_lit 3)), ((nat_lit
  1058265397095), (nat_lit 3)), ((nat_lit 1058013738855), (nat_lit 3)), ((nat_lit 1053987207015),
  (nat_lit 3)), ((nat_lit 1058012628839), (nat_lit 3)), ((nat_lit 1058281064295), (nat_lit 2)),
  ((nat_lit 1057745241959), (nat_lit 3)), ((nat_lit 1058013677415), (nat_lit 2)), ((nat_lit
  1058282112871), (nat_lit 1)), ((nat_lit 1057995917159), (nat_lit 3)), ((nat_lit 1058264352615),
  (nat_lit 3)), ((nat_lit 1058012694375), (nat_lit 3)), ((nat_lit 1053986162535), (nat_lit 3)),
  ((nat_lit 1058281129831), (nat_lit 2)), ((nat_lit 1057996965735), (nat_lit 3)), ((nat_lit
  1058265401191), (nat_lit 2)), ((nat_lit 1057745307495), (nat_lit 3)), ((nat_lit 1053718775655),
  (nat_lit 3)), ((nat_lit 1058013742951), (nat_lit 2)), ((nat_lit 1053987211111), (nat_lit 2)),
  ((nat_lit 1058282178407), (nat_lit 1)), ((nat_lit 1058012632935), (nat_lit 2)), ((nat_lit
  1058281068391), (nat_lit 2)), ((nat_lit 1057745246055), (nat_lit 2)), ((nat_lit 1058013681511),
  (nat_lit 2)), ((nat_lit 1058282116967), (nat_lit 1)), ((nat_lit 1058264356711), (nat_lit 2)),
  ((nat_lit 1058281133927), (nat_lit 2)), ((nat_lit 1058281072487), (nat_lit 2)), ((nat_lit
  1058281060455), (nat_lit 2)), ((nat_lit 1058281064551), (nat_lit 2)), ((nat_lit 1058281060200),
  (nat_lit 2)), ((nat_lit 1058282108776), (nat_lit 1)), ((nat_lit 1058281125736), (nat_lit 2)),
  ((nat_lit 1058281064296), (nat_lit 2)), ((nat_lit 1058281060456), (nat_lit 2)), ((nat_lit
  1058281060201), (nat_lit 2)), ((nat_lit 1058281060202), (nat_lit 2))]

theorem lab15_10 : allK (fun u => labelK (nat_lit 5) (nat_lit 15) [(nat_lit 0), (nat_lit 3),
  (nat_lit 2), (nat_lit 5), (nat_lit 4)]
    [(nat_lit 1), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL4 u.1 u.2) labels15_10 = true :=
  by decide +kernel

theorem mem15_11 : memberK tE5 5 6 (nat_lit 27) Ds15
    [(nat_lit 3), (nat_lit 1), (nat_lit 2), (nat_lit 5), (nat_lit 4)] = true := by decide +kernel

/-- Labels with positive powers on the lines 1, 2, 3, 4, 5, and their orders. -/
def labels15_11 : List (ℕ × ℕ) := [((nat_lit 1058281060213), (nat_lit 3)), ((nat_lit
  1058281064309), (nat_lit 3)), ((nat_lit
  1058282112885), (nat_lit 3)), ((nat_lit 1058281129845), (nat_lit 3)), ((nat_lit 1053986101109),
  (nat_lit 3)), ((nat_lit 1058281068405), (nat_lit 3)), ((nat_lit 1058282116981), (nat_lit 2)),
  ((nat_lit 1058281133941), (nat_lit 2)), ((nat_lit 1058281072501), (nat_lit 2)), ((nat_lit
  1058264282998), (nat_lit 3)), ((nat_lit 1058012624758), (nat_lit 3)), ((nat_lit 1053986092918),
  (nat_lit 3)), ((nat_lit 1058281060214), (nat_lit 3)), ((nat_lit 1058013673334), (nat_lit 3)),
  ((nat_lit 1058282108790), (nat_lit 3)), ((nat_lit 1058264348534), (nat_lit 3)), ((nat_lit
  1058012690294), (nat_lit 3)), ((nat_lit 1058281125750), (nat_lit 3)), ((nat_lit 1058264287094),
  (nat_lit 3)), ((nat_lit 1058012628854), (nat_lit 3)), ((nat_lit 1053986097014), (nat_lit 3)),
  ((nat_lit 1058281064310), (nat_lit 3)), ((nat_lit 1058265335670), (nat_lit 3)), ((nat_lit
  1053718710134), (nat_lit 3)), ((nat_lit 1058013677430), (nat_lit 3)), ((nat_lit 1053987145590),
  (nat_lit 3)), ((nat_lit 1058282112886), (nat_lit 1)), ((nat_lit 1053969385334), (nat_lit 3)),
  ((nat_lit 1058264352630), (nat_lit 3)), ((nat_lit 1058012694390), (nat_lit 3)), ((nat_lit
  1053986162550), (nat_lit 3)), ((nat_lit 1058281129846), (nat_lit 1)), ((nat_lit 1053970433910),
  (nat_lit 3)), ((nat_lit 1053718775670), (nat_lit 3)), ((nat_lit 1049692243830), (nat_lit 3)),
  ((nat_lit 1053987211126), (nat_lit 1)), ((nat_lit 1058264291190), (nat_lit 3)), ((nat_lit
  1058012632950), (nat_lit 3)), ((nat_lit 1053986101110), (nat_lit 3)), ((nat_lit 1058281068406),
  (nat_lit 2)), ((nat_lit 1058013681526), (nat_lit 2)), ((nat_lit 1058282116982), (nat_lit 1)),
  ((nat_lit 1058264356726), (nat_lit 2)), ((nat_lit 1058281133942), (nat_lit 1)), ((nat_lit
  1058281072502), (nat_lit 2)), ((nat_lit 1058264283254), (nat_lit 3)), ((nat_lit 1058012625014),
  (nat_lit 3)), ((nat_lit 1058281060470), (nat_lit 3)), ((nat_lit 1058013673590), (nat_lit 3)),
  ((nat_lit 1058282109046), (nat_lit 2)), ((nat_lit 1053986158710), (nat_lit 3)), ((nat_lit
  1058281126006), (nat_lit 1)), ((nat_lit 1058264287350), (nat_lit 3)), ((nat_lit 1058012629110),
  (nat_lit 3)), ((nat_lit 1058281064566), (nat_lit 2)), ((nat_lit 1058264283014), (nat_lit 3)),
  ((nat_lit 1058012624774), (nat_lit 3)), ((nat_lit 1058281060230), (nat_lit 3)), ((nat_lit
  1058013673350), (nat_lit 3)), ((nat_lit 1058282108806), (nat_lit 1)), ((nat_lit 1058264348550),
  (nat_lit 3)), ((nat_lit 1058281125766), (nat_lit 2)), ((nat_lit 1058264287110), (nat_lit 3)),
  ((nat_lit 1058012628870), (nat_lit 3)), ((nat_lit 1053986097030), (nat_lit 3)), ((nat_lit
  1058281064326), (nat_lit 2)), ((nat_lit 1058264283270), (nat_lit 3)), ((nat_lit 1058012625030),
  (nat_lit 3)), ((nat_lit 1058281060486), (nat_lit 2)), ((nat_lit 1058264283030), (nat_lit 3)),
  ((nat_lit 1058012624790), (nat_lit 3)), ((nat_lit 1058281060246), (nat_lit 2))]

theorem lab15_11 : allK (fun u => labelK (nat_lit 5) (nat_lit 15) [(nat_lit 3), (nat_lit 1),
  (nat_lit 2), (nat_lit 5), (nat_lit 4)]
    [(nat_lit 0), (nat_lit 6), (nat_lit 7), (nat_lit 8)] tL5 u.1 u.2) labels15_11 = true :=
  by decide +kernel

theorem mem15_12 : memberK tE6 6 6 (nat_lit 47) Ds15
    [(nat_lit 0), (nat_lit 3), (nat_lit 1), (nat_lit 2), (nat_lit 5), (nat_lit 4)] = true :=
  by decide +kernel

/-- Labels with positive powers on the lines 0, 1, 2, 3, 4, 5, and their orders. -/
def labels15_12 : List (ℕ × ℕ) := [((nat_lit 1057995847543), (nat_lit 3)), ((nat_lit
  1058264282999), (nat_lit 3)), ((nat_lit
  1058012624759), (nat_lit 3)), ((nat_lit 1053986092919), (nat_lit 3)), ((nat_lit 1058281060215),
  (nat_lit 3)), ((nat_lit 1057996896119), (nat_lit 3)), ((nat_lit 1058265331575), (nat_lit 3)),
  ((nat_lit 1057745237879), (nat_lit 3)), ((nat_lit 1053718706039), (nat_lit 3)), ((nat_lit
  1058013673335), (nat_lit 3)), ((nat_lit 1053987141495), (nat_lit 3)), ((nat_lit 1058282108791),
  (nat_lit 1)), ((nat_lit 1058247571319), (nat_lit 3)), ((nat_lit 1057995913079), (nat_lit 3)),
  ((nat_lit 1053969381239), (nat_lit 3)), ((nat_lit 1058264348535), (nat_lit 3)), ((nat_lit
  1058012690295), (nat_lit 3)), ((nat_lit 1053986158455), (nat_lit 3)), ((nat_lit 1058281125751),
  (nat_lit 1)), ((nat_lit 1058248619895), (nat_lit 3)), ((nat_lit 1057996961655), (nat_lit 3)),
  ((nat_lit 1053970429815), (nat_lit 3)), ((nat_lit 1057745303415), (nat_lit 3)), ((nat_lit
  1053718771575), (nat_lit 3)), ((nat_lit 1049692239735), (nat_lit 3)), ((nat_lit 1058282174327),
  (nat_lit 0)), ((nat_lit 1057995851639), (nat_lit 3)), ((nat_lit 1058264287095), (nat_lit 3)),
  ((nat_lit 1058012628855), (nat_lit 3)), ((nat_lit 1053986097015), (nat_lit 3)), ((nat_lit
  1058281064311), (nat_lit 2)), ((nat_lit 1057996900215), (nat_lit 3)), ((nat_lit 1058265335671),
  (nat_lit 2)), ((nat_lit 1057745241975), (nat_lit 3)), ((nat_lit 1053718710135), (nat_lit 3)),
  ((nat_lit 1058013677431), (nat_lit 2)), ((nat_lit 1053987145591), (nat_lit 2)), ((nat_lit
  1058282112887), (nat_lit 1)), ((nat_lit 1058247575415), (nat_lit 3)), ((nat_lit 1057995917175),
  (nat_lit 3)), ((nat_lit 1053969385335), (nat_lit 3)), ((nat_lit 1058264352631), (nat_lit 2)),
  ((nat_lit 1058012694391), (nat_lit 2)), ((nat_lit 1053986162551), (nat_lit 2)), ((nat_lit
  1058281129847), (nat_lit 1)), ((nat_lit 1058248623991), (nat_lit 2)), ((nat_lit 1053701998455),
  (nat_lit 3)), ((nat_lit 1057996965751), (nat_lit 2)), ((nat_lit 1053970433911), (nat_lit 2)),
  ((nat_lit 1057745307511), (nat_lit 2)), ((nat_lit 1053718775671), (nat_lit 2)), ((nat_lit
  1049692243831), (nat_lit 2)), ((nat_lit 1053987211127), (nat_lit 1)), ((nat_lit 1058264291191),
  (nat_lit 2)), ((nat_lit 1058012632951), (nat_lit 2)), ((nat_lit 1053986101111), (nat_lit 2)),
  ((nat_lit 1058281068407), (nat_lit 2)), ((nat_lit 1057745246071), (nat_lit 2)), ((nat_lit
  1058013681527), (nat_lit 2)), ((nat_lit 1058282116983), (nat_lit 1)), ((nat_lit 1058247579511),
  (nat_lit 2)), ((nat_lit 1058264356727), (nat_lit 2)), ((nat_lit 1058281133943), (nat_lit 1)),
  ((nat_lit 1058281072503), (nat_lit 2)), ((nat_lit 1058264283255), (nat_lit 3)), ((nat_lit
  1058281060471), (nat_lit 2)), ((nat_lit 1058281126007), (nat_lit 1)), ((nat_lit 1058264287351),
  (nat_lit 2)), ((nat_lit 1058281064567), (nat_lit 2)), ((nat_lit 1058247505799), (nat_lit 3)),
  ((nat_lit 1057995847559), (nat_lit 3)), ((nat_lit 1058264283015), (nat_lit 3)), ((nat_lit
  1058012624775), (nat_lit 3)), ((nat_lit 1053986092935), (nat_lit 3)), ((nat_lit 1058281060231),
  (nat_lit 2)), ((nat_lit 1058265331591), (nat_lit 2)), ((nat_lit 1058282108807), (nat_lit 1)),
  ((nat_lit 1058281125767), (nat_lit 2)), ((nat_lit 1058247509895), (nat_lit 3)), ((nat_lit
  1057995851655), (nat_lit 3)), ((nat_lit 1053969319815), (nat_lit 3)), ((nat_lit 1058264287111),
  (nat_lit 2)), ((nat_lit 1058012628871), (nat_lit 2)), ((nat_lit 1053986097031), (nat_lit 2)),
  ((nat_lit 1058281064327), (nat_lit 2)), ((nat_lit 1058247506055), (nat_lit 3)), ((nat_lit
  1058264283271), (nat_lit 2)), ((nat_lit 1058281060487), (nat_lit 2)), ((nat_lit 1058247505815),
  (nat_lit 3)), ((nat_lit 1057995847575), (nat_lit 3)), ((nat_lit 1058264283031), (nat_lit 2)),
  ((nat_lit 1058012624791), (nat_lit 2)), ((nat_lit 1053986092951), (nat_lit 2)), ((nat_lit
  1058281060247), (nat_lit 2)), ((nat_lit 1058264283000), (nat_lit 3)), ((nat_lit 1058012624760),
  (nat_lit 3)), ((nat_lit 1053986092920), (nat_lit 3)), ((nat_lit 1058281060216), (nat_lit 2)),
  ((nat_lit 1058282108792), (nat_lit 1)), ((nat_lit 1058281125752), (nat_lit 1)), ((nat_lit
  1058264287096), (nat_lit 2)), ((nat_lit 1058012628856), (nat_lit 2)), ((nat_lit 1053986097016),
  (nat_lit 2)), ((nat_lit 1058281064312), (nat_lit 2)), ((nat_lit 1058264283256), (nat_lit 2)),
  ((nat_lit 1058281060472), (nat_lit 2)), ((nat_lit 1058264283016), (nat_lit 2)), ((nat_lit
  1058012624776), (nat_lit 2)), ((nat_lit 1058281060232), (nat_lit 2)), ((nat_lit 1058281060248),
  (nat_lit 2)), ((nat_lit 1058264283001), (nat_lit 2)), ((nat_lit 1058012624761), (nat_lit 2)),
  ((nat_lit 1053986092921), (nat_lit 2)), ((nat_lit 1058281060217), (nat_lit 2)), ((nat_lit
  1053986092922), (nat_lit 2)), ((nat_lit 1058281060218), (nat_lit 2))]

theorem lab15_12 : allK (fun u => labelK (nat_lit 6) (nat_lit 15) [(nat_lit 0), (nat_lit 3),
  (nat_lit 1), (nat_lit 2), (nat_lit 5), (nat_lit 4)]
    [(nat_lit 6), (nat_lit 7), (nat_lit 8)] tL6 u.1 u.2) labels15_12 = true := by decide +kernel

variable {l : Filter ℝ} {t₀ : ℝ}

theorem isBigO15_0 (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < t₀) :
    ∀ u ∈ labels15_0, (fun x : ℝ × ℝ => prob.value x.1 x.2 u.1) =O[l ×ˢ 𝓝 t₀]
      fun x => (((x.1 : ℂ) - 4)⁻¹) ^ u.2 :=
  fun u hu => Prob.isBigO_value_of_codes class0 labs0 (fun _ _ hd ht => fine15 hd ht) full15
    (Tab.member_of_codes full15 codes0 sec15 mem15_0) (by decide +kernel)
    (List.all_eq_true.1 ((allK_eq _ _).symm.trans lab15_0) u hu) hl hi ht₀

theorem isBigO15_1 (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < t₀) :
    ∀ u ∈ labels15_1, (fun x : ℝ × ℝ => prob.value x.1 x.2 u.1) =O[l ×ˢ 𝓝 t₀]
      fun x => (((x.1 : ℂ) - 4)⁻¹) ^ u.2 :=
  fun u hu => Prob.isBigO_value_of_codes class0 labs0 (fun _ _ hd ht => fine15 hd ht) full15
    (Tab.member_of_codes full15 codes0 sec15 mem15_1) (by decide +kernel)
    (List.all_eq_true.1 ((allK_eq _ _).symm.trans lab15_1) u hu) hl hi ht₀

theorem isBigO15_2 (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < t₀) :
    ∀ u ∈ labels15_2, (fun x : ℝ × ℝ => prob.value x.1 x.2 u.1) =O[l ×ˢ 𝓝 t₀]
      fun x => (((x.1 : ℂ) - 4)⁻¹) ^ u.2 :=
  fun u hu => Prob.isBigO_value_of_codes class2 labs2 (fun _ _ hd ht => fine15 hd ht) full15
    (Tab.member_of_codes full15 codes2 sec15 mem15_2) (by decide +kernel)
    (List.all_eq_true.1 ((allK_eq _ _).symm.trans lab15_2) u hu) hl hi ht₀

theorem isBigO15_3 (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < t₀) :
    ∀ u ∈ labels15_3, (fun x : ℝ × ℝ => prob.value x.1 x.2 u.1) =O[l ×ˢ 𝓝 t₀]
      fun x => (((x.1 : ℂ) - 4)⁻¹) ^ u.2 :=
  fun u hu => Prob.isBigO_value_of_codes class2 labs2 (fun _ _ hd ht => fine15 hd ht) full15
    (Tab.member_of_codes full15 codes2 sec15 mem15_3) (by decide +kernel)
    (List.all_eq_true.1 ((allK_eq _ _).symm.trans lab15_3) u hu) hl hi ht₀

theorem isBigO15_4 (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < t₀) :
    ∀ u ∈ labels15_4, (fun x : ℝ × ℝ => prob.value x.1 x.2 u.1) =O[l ×ˢ 𝓝 t₀]
      fun x => (((x.1 : ℂ) - 4)⁻¹) ^ u.2 :=
  fun u hu => Prob.isBigO_value_of_codes class1 labs1 (fun _ _ hd ht => fine15 hd ht) full15
    (Tab.member_of_codes full15 codes1 sec15 mem15_4) (by decide +kernel)
    (List.all_eq_true.1 ((allK_eq _ _).symm.trans lab15_4) u hu) hl hi ht₀

theorem isBigO15_5 (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < t₀) :
    ∀ u ∈ labels15_5, (fun x : ℝ × ℝ => prob.value x.1 x.2 u.1) =O[l ×ˢ 𝓝 t₀]
      fun x => (((x.1 : ℂ) - 4)⁻¹) ^ u.2 :=
  fun u hu => Prob.isBigO_value_of_codes class3 labs3 (fun _ _ hd ht => fine15 hd ht) full15
    (Tab.member_of_codes full15 codes3 sec15 mem15_5) (by decide +kernel)
    (List.all_eq_true.1 ((allK_eq _ _).symm.trans lab15_5) u hu) hl hi ht₀

theorem isBigO15_6 (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < t₀) :
    ∀ u ∈ labels15_6, (fun x : ℝ × ℝ => prob.value x.1 x.2 u.1) =O[l ×ˢ 𝓝 t₀]
      fun x => (((x.1 : ℂ) - 4)⁻¹) ^ u.2 :=
  fun u hu => Prob.isBigO_value_of_codes class2 labs2 (fun _ _ hd ht => fine15 hd ht) full15
    (Tab.member_of_codes full15 codes2 sec15 mem15_6) (by decide +kernel)
    (List.all_eq_true.1 ((allK_eq _ _).symm.trans lab15_6) u hu) hl hi ht₀

theorem isBigO15_7 (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < t₀) :
    ∀ u ∈ labels15_7, (fun x : ℝ × ℝ => prob.value x.1 x.2 u.1) =O[l ×ˢ 𝓝 t₀]
      fun x => (((x.1 : ℂ) - 4)⁻¹) ^ u.2 :=
  fun u hu => Prob.isBigO_value_of_codes class2 labs2 (fun _ _ hd ht => fine15 hd ht) full15
    (Tab.member_of_codes full15 codes2 sec15 mem15_7) (by decide +kernel)
    (List.all_eq_true.1 ((allK_eq _ _).symm.trans lab15_7) u hu) hl hi ht₀

theorem isBigO15_8 (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < t₀) :
    ∀ u ∈ labels15_8, (fun x : ℝ × ℝ => prob.value x.1 x.2 u.1) =O[l ×ˢ 𝓝 t₀]
      fun x => (((x.1 : ℂ) - 4)⁻¹) ^ u.2 :=
  fun u hu => Prob.isBigO_value_of_codes class5 labs5 (fun _ _ hd ht => fine15 hd ht) full15
    (Tab.member_of_codes full15 codes5 sec15 mem15_8) (by decide +kernel)
    (List.all_eq_true.1 ((allK_eq _ _).symm.trans lab15_8) u hu) hl hi ht₀

theorem isBigO15_9 (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < t₀) :
    ∀ u ∈ labels15_9, (fun x : ℝ × ℝ => prob.value x.1 x.2 u.1) =O[l ×ˢ 𝓝 t₀]
      fun x => (((x.1 : ℂ) - 4)⁻¹) ^ u.2 :=
  fun u hu => Prob.isBigO_value_of_codes class4 labs4 (fun _ _ hd ht => fine15 hd ht) full15
    (Tab.member_of_codes full15 codes4 sec15 mem15_9) (by decide +kernel)
    (List.all_eq_true.1 ((allK_eq _ _).symm.trans lab15_9) u hu) hl hi ht₀

theorem isBigO15_10 (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < t₀) :
    ∀ u ∈ labels15_10, (fun x : ℝ × ℝ => prob.value x.1 x.2 u.1) =O[l ×ˢ 𝓝 t₀]
      fun x => (((x.1 : ℂ) - 4)⁻¹) ^ u.2 :=
  fun u hu => Prob.isBigO_value_of_codes class4 labs4 (fun _ _ hd ht => fine15 hd ht) full15
    (Tab.member_of_codes full15 codes4 sec15 mem15_10) (by decide +kernel)
    (List.all_eq_true.1 ((allK_eq _ _).symm.trans lab15_10) u hu) hl hi ht₀

theorem isBigO15_11 (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < t₀) :
    ∀ u ∈ labels15_11, (fun x : ℝ × ℝ => prob.value x.1 x.2 u.1) =O[l ×ˢ 𝓝 t₀]
      fun x => (((x.1 : ℂ) - 4)⁻¹) ^ u.2 :=
  fun u hu => Prob.isBigO_value_of_codes class5 labs5 (fun _ _ hd ht => fine15 hd ht) full15
    (Tab.member_of_codes full15 codes5 sec15 mem15_11) (by decide +kernel)
    (List.all_eq_true.1 ((allK_eq _ _).symm.trans lab15_11) u hu) hl hi ht₀

theorem isBigO15_12 (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < t₀) :
    ∀ u ∈ labels15_12, (fun x : ℝ × ℝ => prob.value x.1 x.2 u.1) =O[l ×ˢ 𝓝 t₀]
      fun x => (((x.1 : ℂ) - 4)⁻¹) ^ u.2 :=
  fun u hu => Prob.isBigO_value_of_codes class6 labs6 (fun _ _ hd ht => fine15 hd ht) full15
    (Tab.member_of_codes full15 codes6 sec15 mem15_12) (by decide +kernel)
    (List.all_eq_true.1 ((allK_eq _ _).symm.trans lab15_12) u hu) hl hi ht₀

/-- Labels of the sector 15 and their orders. -/
def labels15 : List (ℕ × ℕ) := labels15_0 ++ (labels15_1 ++ (labels15_2 ++ (labels15_3 ++
  (labels15_4 ++ (labels15_5 ++
  (labels15_6 ++ (labels15_7 ++ (labels15_8 ++ (labels15_9 ++ (labels15_10 ++ (labels15_11 ++
  (labels15_12))))))))))))

/-- **The pole orders of the labels of the sector 15**, for `d → 4` and locally uniformly in `t >
  0`. -/
theorem isBigO15 (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) (ht₀ : 0 < t₀) :
    ∀ u ∈ labels15, (fun x : ℝ × ℝ => prob.value x.1 x.2 u.1) =O[l ×ˢ 𝓝 t₀]
      fun x => (((x.1 : ℂ) - 4)⁻¹) ^ u.2 :=
  List.forall_mem_append.2 ⟨isBigO15_0 hl hi ht₀,
  List.forall_mem_append.2 ⟨isBigO15_1 hl hi ht₀,
  List.forall_mem_append.2 ⟨isBigO15_2 hl hi ht₀,
  List.forall_mem_append.2 ⟨isBigO15_3 hl hi ht₀,
  List.forall_mem_append.2 ⟨isBigO15_4 hl hi ht₀,
  List.forall_mem_append.2 ⟨isBigO15_5 hl hi ht₀,
  List.forall_mem_append.2 ⟨isBigO15_6 hl hi ht₀,
  List.forall_mem_append.2 ⟨isBigO15_7 hl hi ht₀,
  List.forall_mem_append.2 ⟨isBigO15_8 hl hi ht₀,
  List.forall_mem_append.2 ⟨isBigO15_9 hl hi ht₀,
  List.forall_mem_append.2 ⟨isBigO15_10 hl hi ht₀,
  List.forall_mem_append.2 ⟨isBigO15_11 hl hi ht₀,
isBigO15_12 hl hi ht₀⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end QED.FourLoop.SetThree.Num.PoleH0
