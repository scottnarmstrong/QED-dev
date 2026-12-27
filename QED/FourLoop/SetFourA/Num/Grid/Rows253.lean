/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 64, part 253

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound5625 : RowSum cellPiece64 1292 1326 0x21fffffffffffffffffffffae8fa3
    0x220000000000000000000005529c4 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1407 65)
    (hints := (join 320
        [0x8d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x92000900008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008d,
        0x9900094])) (by decide +kernel)

theorem rowBound5626 : RowSum cellPiece64 1326 1360 0x220000000000000000000094b2406
    0x22000000000000000000009f1be27 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x810008100081000c0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x17000150001300412008110081100c1000c100081000810008100081000810008100081000810,
        0x200001a])) (by decide +kernel)

theorem rowBound5627 : RowSum cellPiece64 1360 1394 0x21fffffffffffffffffffffaec279
    0x22000000000000000000000555c9a :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1407 65)
    (hints := (join 320
        [0x8d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x91000900008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008d0008d,
        0x9800094])) (by decide +kernel)

theorem rowBound5628 : RowSum cellPiece64 1394 1428 0x22000000000000000000009c1c7e0
    0x2200000000000000000000a686201 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x81000810008100081000c0f00c0f00c0f0100f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x17000150001300412008110081100c10008100081000810008100081000810008100081000810,
        0x200001a])) (by decide +kernel)

theorem rowBound5629 : RowSum cellPiece64 1428 1462 0x21fffffffffffffffffffffaefabe
    0x220000000000000000000005594df :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1407 65)
    (hints := (join 320
        [0x8d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x91000900008f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008d0008d0008d0008d,
        0x9800094])) (by decide +kernel)

theorem rowBound5630 : RowSum cellPiece64 1462 1496 0x2200000000000000000000a37faab
    0x2200000000000000000000ade94cc :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x8100081000810008100081000c0f00c0f0100f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x17000150001300412004120081100811008100081000810008100081000810008100081000810,
        0x200001a])) (by decide +kernel)

theorem rowBound5631 : RowSum cellPiece64 1496 1530 0x21fffffffffffffffffffffaf3926
    0x2200000000000000000000055d347 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1407 65)
    (hints := (join 320
        [0x8d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x91000900008f0008e0008e0008e0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x9800093])) (by decide +kernel)

theorem rowBound5632 : RowSum cellPiece64 1530 1564 0x2200000000000000000000aadd538
    0x2200000000000000000000b546f59 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x8100081000810008100081000c0f00c0f00c0f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x17000150001300412004120081100811008100081000810008100081000810008100081000810,
        0x200001a])) (by decide +kernel)

theorem rowBound5633 : RowSum cellPiece64 1564 1598 0x21fffffffffffffffffffffaf7e79
    0x2200000000000000000000056189a :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1407 65)
    (hints := (join 320
        [0x8d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x91000900008f0008e0008e0008e0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x9800093])) (by decide +kernel)

theorem rowBound5634 : RowSum cellPiece64 1598 1632 0x2200000000000000000000b237412
    0x2200000000000000000000bca0e33 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x810008100081000810008100081000c0f00c0f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x17000150001300412004120081100811008100081000810008100081000810008100081000810,
        0x200001a])) (by decide +kernel)

theorem rowBound5635 : RowSum cellPiece64 1632 1666 0x21fffffffffffffffffffffafcb9d
    0x220000000000000000000005665be :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1407 65)
    (hints := (join 320
        [0x8d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x91000900008e0008e0008e0008e0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x9800093])) (by decide +kernel)

theorem rowBound5636 : RowSum cellPiece64 1666 1700 0x2200000000000000000000b98f730
    0x2200000000000000000000c3f9151 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x810008100081000810008100081000810008100100f0100f0100f0100f0140f0140f0180f01c0f,
        0x17000150001300412004120081100411008100081000810008100081000810008100081000810,
        0x200001a])) (by decide +kernel)

theorem rowBound5637 : RowSum cellPiece64 1700 1734 0x21fffffffffffffffffffffb02193
    0x2200000000000000000000056bbb4 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1407 65)
    (hints := (join 320
        [0x8d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x910008f0008e0008e0008e0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x9800093])) (by decide +kernel)

theorem rowBound5638 : RowSum cellPiece64 1734 1768 0x2200000000000000000000c0e818e
    0x2200000000000000000000cb51baf :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x8100081000810008100081000810008100081000c100100f0100f0100f0140f0140f0180f01c0f,
        0x17000150001300412004120081100411008100081000810008100081000810008100081000810,
        0x200001a])) (by decide +kernel)

theorem rowBound5639 : RowSum cellPiece64 1768 1802 0x21fffffffffffffffffffffb0817f
    0x22000000000000000000000571ba0 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1406 65)
    (hints := (join 320
        [0x8d0008d0008d0008d0008d0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c,
        0x910008f0008e0008e0008e0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x9800093])) (by decide +kernel)

theorem rowBound5640 : RowSum cellPiece64 1802 1836 0x2200000000000000000000c8438ac
    0x2200000000000000000000d2ad2cd :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x8100081000810008100081000810008100081000c1000c100100f0100f0100f0140f0180f01c0f,
        0x17000150001300412004120081100411008100081000810008100081000810008100081000810,
        0x200001a])) (by decide +kernel)

theorem rowBound5641 : RowSum cellPiece64 1836 1870 0x21fffffffffffffffffffffb0ecad
    0x220000000000000000000005786ce :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1406 65)
    (hints := (join 320
        [0x8d0008d0008d0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c,
        0x910008f0008e0008e0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x9800093])) (by decide +kernel)

theorem rowBound5642 : RowSum cellPiece64 1870 1904 0x2200000000000000000000cfa43f7
    0x2200000000000000000000da0de18 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x8100081000810008100081000810008100081000c1000c1000c1000c100100f0140f0180f01c0f,
        0x17000150001300412004120081100411004110081000810008100081000810008100081000810,
        0x200001a])) (by decide +kernel)

theorem rowBound5643 : RowSum cellPiece64 1904 1938 0x21fffffffffffffffffffffb16495
    0x2200000000000000000000057feb6 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1406 65)
    (hints := (join 320
        [0x8c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c,
        0x910008f0008e0008e0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x9800093])) (by decide +kernel)

theorem fileBound253 : RowSum cellPiece64 1292 1938 0x28600000000000000000006119e9a6
    0x28600000000000000000006d775a19 :=
  ((((rowBound5625.join rowBound5626).join (rowBound5627.join rowBound5628)).join
      ((rowBound5629.join rowBound5630).join (rowBound5631.join (rowBound5632.join
      rowBound5633)))).join (((rowBound5634.join rowBound5635).join (rowBound5636.join
      (rowBound5637.join rowBound5638))).join ((rowBound5639.join rowBound5640).join
      (rowBound5641.join (rowBound5642.join rowBound5643))))).round (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
