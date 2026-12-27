/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 63, part 248

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound5544 : RowSum cellPiece63 0 34 0x21fffffffffffffffffffffaccf45
    0x22000000000000000000000536966 :=
  rowCheck_sound constants224_valid (E := rowFormat 392 826 1384 64)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9200091000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008e0008e0008e0008e,
        0x9900095])) (by decide +kernel)

theorem rowBound5545 : RowSum cellPiece63 34 68 0x21fffffffffffffffffffffacb2f0
    0x22000000000000000000000534d11 :=
  rowCheck_sound constants240_valid (E := rowFormat 432 906 1546 68)
    (hints := (join 320
        [0xad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad,
        0xb1000b0000af000af000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ad000ad,
        0xb8000b4])) (by decide +kernel)

theorem rowBound5546 : RowSum cellPiece63 68 102 0x21fffffffffffffffffffffacf463
    0x22000000000000000000000538e84 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1432 65)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9200091000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008e0008e0008e,
        0x9900095])) (by decide +kernel)

theorem rowBound5547 : RowSum cellPiece63 102 136 0x21fffffffffffffffffffffacb2f0
    0x22000000000000000000000534d11 :=
  rowCheck_sound constants240_valid (E := rowFormat 424 890 1512 67)
    (hints := (join 320
        [0xa6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6,
        0xaa000a9000a8000a7000a7000a7000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6,
        0xb1000ac])) (by decide +kernel)

theorem rowBound5548 : RowSum cellPiece63 136 170 0x21fffffffffffffffffffffad185e
    0x2200000000000000000000053b27f :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1432 65)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x920009100090000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008e0008e0008e,
        0x9900095])) (by decide +kernel)

theorem rowBound5549 : RowSum cellPiece63 170 204 0x21fffffffffffffffffffffacb2f3
    0x22000000000000000000000534d14 :=
  rowCheck_sound constants240_valid (E := rowFormat 424 890 1507 67)
    (hints := (join 320
        [0xa2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2,
        0xa6000a5000a4000a3000a3000a3000a3000a3000a3000a3000a3000a3000a2000a2000a2000a2,
        0xad000a9])) (by decide +kernel)

theorem rowBound5550 : RowSum cellPiece63 204 238 0x21fffffffffffffffffffffad3a83
    0x2200000000000000000000053d4a4 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1409 65)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x920009100090000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008e0008e,
        0x9900095])) (by decide +kernel)

theorem rowBound5551 : RowSum cellPiece63 238 272 0x21fffffffffffffffffffffacb2ff
    0x22000000000000000000000534d20 :=
  rowCheck_sound constants240_valid (E := rowFormat 424 890 1503 67)
    (hints := (join 320
        [0xa0000a00009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f,
        0xa4000a2000a1000a1000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0,
        0xab000a6])) (by decide +kernel)

theorem rowBound5552 : RowSum cellPiece63 272 306 0x21fffffffffffffffffffffad5a37
    0x2200000000000000000000053f458 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1409 65)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x920009100090000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008e,
        0x9900095])) (by decide +kernel)

theorem rowBound5553 : RowSum cellPiece63 306 340 0x21fffffffffffffffffffffacb322
    0x22000000000000000000000534d43 :=
  rowCheck_sound constants240_valid (E := rowFormat 424 890 1501 67)
    (hints := (join 320
        [0x9e0009e0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d,
        0xa2000a00009f0009f0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e,
        0xa9000a4])) (by decide +kernel)

theorem rowBound5554 : RowSum cellPiece63 340 374 0x21fffffffffffffffffffffad76ef
    0x22000000000000000000000541110 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1408 65)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x930009100090000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f,
        0x9a00095])) (by decide +kernel)

theorem rowBound5555 : RowSum cellPiece63 374 408 0x21fffffffffffffffffffffacb36f
    0x22000000000000000000000534d90 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1475 66)
    (hints := (join 320
        [0x9c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c,
        0xa00009f0009d0009d0009d0009d0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c,
        0xa7000a2])) (by decide +kernel)

theorem rowBound5556 : RowSum cellPiece63 408 442 0x21fffffffffffffffffffffad9032
    0x22000000000000000000000542a53 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1409 65)
    (hints := (join 320
        [0x8f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x930009100090000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f,
        0x9a00095])) (by decide +kernel)

theorem rowBound5557 : RowSum cellPiece63 442 476 0x21fffffffffffffffffffffacb406
    0x22000000000000000000000534e27 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1473 66)
    (hints := (join 320
        [0x9b0009b0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a,
        0x9f0009d0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa6000a1])) (by decide +kernel)

theorem rowBound5558 : RowSum cellPiece63 476 510 0x21fffffffffffffffffffffada59d
    0x22000000000000000000000543fbe :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1409 65)
    (hints := (join 320
        [0x8f0008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x93000910009000090000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f,
        0x9a00095])) (by decide +kernel)

theorem rowBound5559 : RowSum cellPiece63 510 544 0x21fffffffffffffffffffffacb50a
    0x22000000000000000000000534f2b :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1471 66)
    (hints := (join 320
        [0x99000990009900099000990009900099000990009900099000990009900099000990009900099,
        0x9d0009c0009b0009b0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a00099,
        0xa4000a0])) (by decide +kernel)

theorem fileBound248 : RowSum cellPiece63 0 544 0x21fffffffffffffffffffffacfb8f1
    0x220000000000000000000005395b01 :=
  ((((rowBound5544.join rowBound5545).join (rowBound5546.join rowBound5547)).join
      ((rowBound5548.join rowBound5549).join (rowBound5550.join rowBound5551))).join
      (((rowBound5552.join rowBound5553).join (rowBound5554.join rowBound5555)).join
      ((rowBound5556.join rowBound5557).join (rowBound5558.join rowBound5559)))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
