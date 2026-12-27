/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 63, part 250

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound5576 : RowSum cellPiece63 1088 1122 0x21fffffffffffffffffffffadaae0
    0x22000000000000000000000544501 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1411 65)
    (hints := (join 320
        [0x90000900009000090000900009000090000900009000090000900009000090000900009000090,
        0x94000930009200091000910009100090000900009000090000900009000090000900009000090,
        0x9b00096])) (by decide +kernel)

theorem rowBound5577 : RowSum cellPiece63 1122 1156 0x21fffffffffffffffffffffacf193
    0x22000000000000000000000538bb4 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1439 65)
    (hints := (join 320
        [0x93000930009300093000930009300093000930009300093000930009300093000930009300093,
        0x97000960009500094000940009400093000930009300093000930009300093000930009300093,
        0x9e00099])) (by decide +kernel)

theorem rowBound5578 : RowSum cellPiece63 1156 1190 0x21fffffffffffffffffffffad9a55
    0x22000000000000000000000543476 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1411 65)
    (hints := (join 320
        [0x90000900009000090000900009000090000900009000090000900009000090000900009000090,
        0x94000930009200091000910009100091000900009000090000900009000090000900009000090,
        0x9b00097])) (by decide +kernel)

theorem rowBound5579 : RowSum cellPiece63 1190 1224 0x21fffffffffffffffffffffad00b5
    0x22000000000000000000000539ad6 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1438 65)
    (hints := (join 320
        [0x93000930009300093000930009200092000920009200092000920009200092000920009200092,
        0x97000950009400094000940009300093000930009300093000930009300093000930009300093,
        0x9e00099])) (by decide +kernel)

theorem rowBound5580 : RowSum cellPiece63 1224 1258 0x21fffffffffffffffffffffad87f5
    0x22000000000000000000000542216 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1411 65)
    (hints := (join 320
        [0x90000900009000090000900009000090000900009000090000900009000090000900009000090,
        0x95000930009200092000910009100091000910009100091000910009100091000910009100090,
        0x9c00097])) (by decide +kernel)

theorem rowBound5581 : RowSum cellPiece63 1258 1292 0x21fffffffffffffffffffffad1185
    0x2200000000000000000000053aba6 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1438 65)
    (hints := (join 320
        [0x92000920009200092000920009200092000920009200092000920009200092000920009200092,
        0x96000950009400094000930009300093000930009300093000930009300093000920009200092,
        0x9d00099])) (by decide +kernel)

theorem rowBound5582 : RowSum cellPiece63 1292 1326 0x21fffffffffffffffffffffad744f
    0x22000000000000000000000540e70 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1412 65)
    (hints := (join 320
        [0x91000910009100091000900009000090000900009000090000900009000090000900009000090,
        0x95000930009200092000920009100091000910009100091000910009100091000910009100091,
        0x9c00097])) (by decide +kernel)

theorem rowBound5583 : RowSum cellPiece63 1326 1360 0x21fffffffffffffffffffffad23cb
    0x2200000000000000000000053bdec :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1437 65)
    (hints := (join 320
        [0x92000920009200092000920009200092000920009200092000920009200092000920009200092,
        0x96000950009300093000930009300092000920009200092000920009200092000920009200092,
        0x9d00098])) (by decide +kernel)

theorem rowBound5584 : RowSum cellPiece63 1360 1394 0x21fffffffffffffffffffffad5ff4
    0x2200000000000000000000053fa15 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1436 65)
    (hints := (join 320
        [0x91000910009100091000910009100091000910009100091000910009100091000910009100091,
        0x95000940009300092000920009200091000910009100091000910009100091000910009100091,
        0x9c00097])) (by decide +kernel)

theorem rowBound5585 : RowSum cellPiece63 1394 1428 0x21fffffffffffffffffffffad3739
    0x2200000000000000000000053d15a :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1437 65)
    (hints := (join 320
        [0x92000920009100091000910009100091000910009100091000910009100091000910009100091,
        0x96000940009300093000920009200092000920009200092000920009200092000920009200092,
        0x9d00098])) (by decide +kernel)

theorem rowBound5586 : RowSum cellPiece63 1428 1462 0x21fffffffffffffffffffffad4b6c
    0x2200000000000000000000053e58d :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1436 65)
    (hints := (join 320
        [0x91000910009100091000910009100091000910009100091000910009100091000910009100091,
        0x95000940009300092000920009200092000920009200092000920009200091000910009100091,
        0x9c00098])) (by decide +kernel)

theorem fileBound250 : RowSum cellPiece63 1088 1462 0x175ffffffffffffffffffffc724baa
    0x1760000000000000000000039aeb15 :=
  (((rowBound5576.join rowBound5577).join (rowBound5578.join (rowBound5579.join rowBound5580))).join
      ((rowBound5581.join (rowBound5582.join rowBound5583)).join (rowBound5584.join
      (rowBound5585.join rowBound5586)))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
