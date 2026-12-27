/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 8, part 35

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound738 : RowSum cellPiece8 2160 2200 0x27fffffffffffffffffffff9dffba
    0x28000000000000000000000620059 :=
  rowCheck_sound constants144_valid (E := rowFormat 176 394 640 30)
    (hints := (join 320
        [0x1b00c140001c00c140001c00c140001c00c140001d00c140001d010140001d010140001d01814,
        0x18004150001900415000190041500019004150001a004150001a008140001b008140001b00814,
        0x1700017000170001600018000160001800016])) (by decide +kernel)

theorem rowBound739 : RowSum cellPiece8 2200 2240 0x27fffffffffffffffffffff9dffb8
    0x28000000000000000000000620057 :=
  rowCheck_sound constants144_valid (E := rowFormat 176 394 640 30)
    (hints := (join 320
        [0x1b00c140001c00c140001c00c140001c00c140001d00c140001d010140001d010140001d01814,
        0x18000160001900415000190041500019004150001a004150001a004150001b008140001b00814,
        0x1700017000170001600018000160001800016])) (by decide +kernel)

theorem rowBound740 : RowSum cellPiece8 2240 2280 0x27fffffffffffffffffffff9dffb9
    0x28000000000000000000000620058 :=
  rowCheck_sound constants144_valid (E := rowFormat 176 394 640 30)
    (hints := (join 320
        [0x1b00c140001c00c140001c00c140001c00c140001d00c140001d010140001d010140001d01814,
        0x18000160001900415000190041500019004150001a004150001a008140001b008140001b00814,
        0x1700017000170001600018000160001800016])) (by decide +kernel)

theorem fileBound35 : RowSum cellPiece8 2160 2280 0x77ffffffffffffffffffffed9ff2b
    0x78000000000000000000001260108 :=
  (rowBound738.join (rowBound739.join rowBound740)).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
