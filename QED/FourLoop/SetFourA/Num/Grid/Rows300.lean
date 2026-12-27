/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 68, part 300

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6500 : RowSum cellPiece68 1280 1312 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1562 72)
    (hints := (join 320
        [0xa7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7,
        0xb2000ad000ab000aa000a9000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a7]))
        (by decide +kernel)

theorem rowBound6501 : RowSum cellPiece68 1312 1344 0x1ffffffffffffffffffffffb4851d
    0x200000000000000000000004b83b8 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x81000810008100081000c0f00c0f00c0f00c0f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x200001a0001700015000130041200811008110081000810008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6502 : RowSum cellPiece68 1344 1376 0x1ffffffffffffffffffffffb480b4
    0x200000000000000000000004b7f4f :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1562 72)
    (hints := (join 320
        [0xa7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7,
        0xb2000ad000ab000aa000a9000a8000a8000a8000a8000a8000a8000a8000a8000a7000a7000a7]))
        (by decide +kernel)

theorem rowBound6503 : RowSum cellPiece68 1376 1408 0x1ffffffffffffffffffffffb48551
    0x200000000000000000000004b83ec :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x8100081000810008100081000c0f00c0f00c0f0100f0100f0100f0100f0100f0140f0180f01c0f,
        0x200001a0001700015000130041200811008110081000810008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6504 : RowSum cellPiece68 1408 1440 0x1ffffffffffffffffffffffb480b4
    0x200000000000000000000004b7f4f :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1562 72)
    (hints := (join 320
        [0xa7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7,
        0xb2000ad000ab000a9000a9000a8000a8000a8000a7000a7000a7000a7000a7000a7000a7000a7]))
        (by decide +kernel)

theorem rowBound6505 : RowSum cellPiece68 1440 1472 0x1ffffffffffffffffffffffb48585
    0x200000000000000000000004b8420 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x810008100081000810008100081000c0f00c0f0100f0100f0100f0100f0100f0140f0180f01c0f,
        0x200001a0001700015000130041200811008110081000810008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6506 : RowSum cellPiece68 1472 1504 0x1ffffffffffffffffffffffb480b4
    0x200000000000000000000004b7f4f :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1562 72)
    (hints := (join 320
        [0xa7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7,
        0xb2000ad000ab000a9000a9000a8000a8000a8000a7000a7000a7000a7000a7000a7000a7000a7]))
        (by decide +kernel)

theorem rowBound6507 : RowSum cellPiece68 1504 1536 0x1ffffffffffffffffffffffb485b9
    0x200000000000000000000004b8454 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x81000810008100081000810008100081000c0f00c0f0100f0100f0100f0100f0140f0140f01c0f,
        0x200001a0001700015000130041200811008110081000810008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6508 : RowSum cellPiece68 1536 1568 0x1ffffffffffffffffffffffb480b4
    0x200000000000000000000004b7f4f :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1561 72)
    (hints := (join 320
        [0xa7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7,
        0xb2000ad000ab000a9000a8000a8000a8000a7000a7000a7000a7000a7000a7000a7000a7000a7]))
        (by decide +kernel)

theorem rowBound6509 : RowSum cellPiece68 1568 1600 0x1ffffffffffffffffffffffb485ec
    0x200000000000000000000004b8487 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x8100081000810008100081000810008100081000c0f0100f0100f0100f0100f0140f0140f01c0f,
        0x200001a0001700015000130041200811004110081000810008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6510 : RowSum cellPiece68 1600 1632 0x1ffffffffffffffffffffffb480b4
    0x200000000000000000000004b7f4f :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1561 72)
    (hints := (join 320
        [0xa7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7,
        0xb2000ad000ab000a9000a8000a8000a8000a7000a7000a7000a7000a7000a7000a7000a7000a7]))
        (by decide +kernel)

theorem rowBound6511 : RowSum cellPiece68 1632 1664 0x1ffffffffffffffffffffffb48620
    0x200000000000000000000004b84bb :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x81000810008100081000810008100081000810008100100f0100f0100f0100f0140f0140f01c0f,
        0x200001a0001700015000130041200811004110041100810008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6512 : RowSum cellPiece68 1664 1696 0x1ffffffffffffffffffffffb480b4
    0x200000000000000000000004b7f4f :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1561 72)
    (hints := (join 320
        [0xa7000a7000a7000a7000a7000a7000a7000a6000a6000a6000a6000a6000a6000a6000a6000a6,
        0xb2000ad000ab000a9000a8000a8000a8000a7000a7000a7000a7000a7000a7000a7000a7000a7]))
        (by decide +kernel)

theorem rowBound6513 : RowSum cellPiece68 1696 1728 0x1ffffffffffffffffffffffb48654
    0x200000000000000000000004b84ef :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x810008100081000810008100081000810008100081000c100100f0100f0100f0140f0140f01c0f,
        0x200001a0001700015000130041200811004110041100810008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6514 : RowSum cellPiece68 1728 1760 0x1ffffffffffffffffffffffb480b4
    0x200000000000000000000004b7f4f :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1561 72)
    (hints := (join 320
        [0xa7000a7000a7000a7000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6,
        0xb1000ad000aa000a9000a8000a8000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7]))
        (by decide +kernel)

theorem rowBound6515 : RowSum cellPiece68 1760 1792 0x1ffffffffffffffffffffffb48688
    0x200000000000000000000004b8523 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x810008100081000810008100081000810008100081000c1000c1000c100100f0140f0140f01c0f,
        0x200001a0001700015000130041200811004110041100810008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6516 : RowSum cellPiece68 1792 1824 0x1ffffffffffffffffffffffb480b5
    0x200000000000000000000004b7f50 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1561 72)
    (hints := (join 320
        [0xa7000a7000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6,
        0xb1000ad000aa000a9000a8000a8000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7]))
        (by decide +kernel)

theorem rowBound6517 : RowSum cellPiece68 1824 1856 0x1ffffffffffffffffffffffb486bc
    0x200000000000000000000004b8557 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x810008100081000810008100081000810008100081000c1000c1000c1000c10010100140f01c0f,
        0x200001a0001700015000130041200811004110041100810008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6518 : RowSum cellPiece68 1856 1888 0x1ffffffffffffffffffffffb480b5
    0x200000000000000000000004b7f50 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1561 72)
    (hints := (join 320
        [0xa6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6,
        0xb1000ac000aa000a9000a8000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7]))
        (by decide +kernel)

theorem rowBound6519 : RowSum cellPiece68 1888 1920 0x1ffffffffffffffffffffffb486f0
    0x200000000000000000000004b858b :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x810008100081000810008100081000810008100081000c1000c1000c1000c10010100101001810,
        0x200001a0001700015000130041200811004110041100810008100081000810008100081000810]))
        (by decide +kernel)

theorem fileBound300 : RowSum cellPiece68 1280 1920 0x27fffffffffffffffffffffa1a4349
    0x280000000000000000000005e62765 :=
  ((((rowBound6500.join rowBound6501).join (rowBound6502.join (rowBound6503.join
      rowBound6504))).join ((rowBound6505.join rowBound6506).join (rowBound6507.join
      (rowBound6508.join rowBound6509)))).join (((rowBound6510.join rowBound6511).join
      (rowBound6512.join (rowBound6513.join rowBound6514))).join ((rowBound6515.join
      rowBound6516).join (rowBound6517.join (rowBound6518.join rowBound6519))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
