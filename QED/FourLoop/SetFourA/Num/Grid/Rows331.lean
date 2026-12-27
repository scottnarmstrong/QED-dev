/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 331

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound7078 : RowSum cellPiece70 4712 4743 0x1efffffffffffffffffffffb40c90
    0x1f0000000000000000000004bf373 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1660 77)
    (hints := (join 320
        [0xa9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9,
        0xb4000af000ad000ab000ab000aa000aa000aa000a9000aa000aa000a9000a9000a9000a9]))
        (by decide +kernel)

theorem rowBound7079 : RowSum cellPiece70 4743 4774 0x1efffffffffffffffffffffb40c9c
    0x1f0000000000000000000004bf37f :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x19000190001800018000180001800018000180001800018000180001800018000180001800018,
        0x240001f0001d0001b0001a0001a000190001900019000190001900019000190001900019]))
        (by decide +kernel)

theorem rowBound7080 : RowSum cellPiece70 4774 4805 0x1efffffffffffffffffffffb40c90
    0x1f0000000000000000000004bf373 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1660 77)
    (hints := (join 320
        [0xa9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9,
        0xb4000af000ad000ab000aa000aa000aa000a9000a9000a9000a9000a9000a9000a9000a9]))
        (by decide +kernel)

theorem rowBound7081 : RowSum cellPiece70 4805 4836 0x1efffffffffffffffffffffb40c9c
    0x1f0000000000000000000004bf37f :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x19000190001900019000190001900019000180001800018000180001800018000180001800018,
        0x240001f0001d0001b0001a0001a0001a0001900019000190001900019000190001900019]))
        (by decide +kernel)

theorem rowBound7082 : RowSum cellPiece70 4836 4867 0x1efffffffffffffffffffffb40c91
    0x1f0000000000000000000004bf374 :=
  rowCheck_sound constants272_valid (E := rowFormat 464 970 1635 76)
    (hints := (join 320
        [0xa9000a9000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000af000ac000ab000aa000aa000a9000a9000a9000a9000a9000a9000a9000a9000a9]))
        (by decide +kernel)

theorem rowBound7083 : RowSum cellPiece70 4867 4898 0x1efffffffffffffffffffffb40c9c
    0x1f0000000000000000000004bf37f :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x19000190001900019000190001900019000190001900019000190001900019000190001900019,
        0x240001f0001d0001c0001b0001a0001a0001a0001a0001a0001900019000190001900019]))
        (by decide +kernel)

theorem rowBound7084 : RowSum cellPiece70 4898 4929 0x1efffffffffffffffffffffb40c91
    0x1f0000000000000000000004bf374 :=
  rowCheck_sound constants272_valid (E := rowFormat 464 970 1635 76)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000ae000ac000aa000aa000a9000a9000a9000a9000a9000a9000a9000a9000a8000a8]))
        (by decide +kernel)

theorem rowBound7085 : RowSum cellPiece70 4929 4960 0x1efffffffffffffffffffffb40c9c
    0x1f0000000000000000000004bf37f :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x1a000190001900019000190001900019000190001900019000190001900019000190001900019,
        0x24000200001d0001c0001b0001b0001a0001a0001a0001a0001a0001a0001a0001a0001a]))
        (by decide +kernel)

theorem rowBound7086 : RowSum cellPiece70 4960 4991 0x1efffffffffffffffffffffb40c91
    0x1f0000000000000000000004bf374 :=
  rowCheck_sound constants272_valid (E := rowFormat 464 970 1634 76)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000ae000ac000aa000a9000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound7087 : RowSum cellPiece70 4991 5022 0x1efffffffffffffffffffffb40c9d
    0x1f0000000000000000000004bf380 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x1a0001a0001a0001a0001a0001a00019000190001900019000190001900019000190001900019,
        0x25000200001e0001c0001b0001b0001b0001a0001a0001a0001a0001a0001a0001a0001a]))
        (by decide +kernel)

theorem rowBound7088 : RowSum cellPiece70 5022 5053 0x1efffffffffffffffffffffb40c91
    0x1f0000000000000000000004bf374 :=
  rowCheck_sound constants272_valid (E := rowFormat 464 970 1634 76)
    (hints := (join 320
        [0xa8000a8000a8000a8000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7,
        0xb2000ae000ab000aa000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound7089 : RowSum cellPiece70 5053 5084 0x1efffffffffffffffffffffb40c9d
    0x1f0000000000000000000004bf380 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x1a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a,
        0x25000200001e0001c0001c0001b0001b0001b0001a0001a0001a0001a0001a0001a0001a]))
        (by decide +kernel)

theorem rowBound7090 : RowSum cellPiece70 5084 5115 0x1efffffffffffffffffffffb40c92
    0x1f0000000000000000000004bf375 :=
  rowCheck_sound constants272_valid (E := rowFormat 464 970 1634 76)
    (hints := (join 320
        [0xa7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7,
        0xb2000ad000ab000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8000a8000a7]))
        (by decide +kernel)

theorem rowBound7091 : RowSum cellPiece70 5115 5146 0x1efffffffffffffffffffffb40c9d
    0x1f0000000000000000000004bf380 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 581 37)
    (hints := (join 320
        [0x1a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a,
        0x25000210001e0001d0001c0001c0001b0001b0001b0001b0001b0001b0001b0001b0001b]))
        (by decide +kernel)

theorem rowBound7092 : RowSum cellPiece70 5146 5177 0x1efffffffffffffffffffffb40c92
    0x1f0000000000000000000004bf375 :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1585 74)
    (hints := (join 320
        [0xa7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7,
        0xb2000ad000ab000a9000a8000a8000a8000a7000a7000a7000a7000a7000a7000a7000a7]))
        (by decide +kernel)

theorem rowBound7093 : RowSum cellPiece70 5177 5208 0x1efffffffffffffffffffffb40c9d
    0x1f0000000000000000000004bf380 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 582 37)
    (hints := (join 320
        [0x1b0001b0001b0001b0001b0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a,
        0x26000210001f0001d0001c0001c0001c0001b0001b0001b0001b0001b0001b0001b0001b]))
        (by decide +kernel)

theorem rowBound7094 : RowSum cellPiece70 5208 5239 0x1efffffffffffffffffffffb40c92
    0x1f0000000000000000000004bf375 :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1585 74)
    (hints := (join 320
        [0xa7000a7000a7000a7000a7000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6,
        0xb1000ad000aa000a9000a8000a8000a7000a7000a7000a7000a7000a7000a7000a7000a7]))
        (by decide +kernel)

theorem rowBound7095 : RowSum cellPiece70 5239 5270 0x1efffffffffffffffffffffb40c9d
    0x1f0000000000000000000004bf380 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 582 37)
    (hints := (join 320
        [0x1b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b,
        0x26000210001f0001d0001d0001c0001c0001c0001b0001b0001b0001b0001b0001b0001b]))
        (by decide +kernel)

theorem rowBound7096 : RowSum cellPiece70 5270 5301 0x1efffffffffffffffffffffb40c93
    0x1f0000000000000000000004bf376 :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1585 74)
    (hints := (join 320
        [0xa6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6,
        0xb1000ac000aa000a8000a8000a7000a7000a7000a7000a7000a7000a7000a7000a7000a6]))
        (by decide +kernel)

theorem rowBound7097 : RowSum cellPiece70 5301 5332 0x1efffffffffffffffffffffb40c9d
    0x1f0000000000000000000004bf380 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 583 37)
    (hints := (join 320
        [0x1b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b,
        0x26000210001f0001e0001d0001d0001c0001c0001c0001c0001c0001c0001c0001c0001c]))
        (by decide +kernel)

theorem fileBound331 : RowSum cellPiece70 4712 5332 0x26bffffffffffffffffffffa10fbcb
    0x26c000000000000000000005ef0587 :=
  ((((rowBound7078.join rowBound7079).join (rowBound7080.join (rowBound7081.join
      rowBound7082))).join ((rowBound7083.join rowBound7084).join (rowBound7085.join
      (rowBound7086.join rowBound7087)))).join (((rowBound7088.join rowBound7089).join
      (rowBound7090.join (rowBound7091.join rowBound7092))).join ((rowBound7093.join
      rowBound7094).join (rowBound7095.join (rowBound7096.join rowBound7097))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
