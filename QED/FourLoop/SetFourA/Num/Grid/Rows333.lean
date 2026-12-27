/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 333

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound7118 : RowSum cellPiece70 5952 5983 0x1efffffffffffffffffffffb40c97
    0x1f0000000000000000000004bf37a :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1555 73)
    (hints := (join 320
        [0xa3000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2,
        0xad000a8000a6000a5000a4000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3]))
        (by decide +kernel)

theorem rowBound7119 : RowSum cellPiece70 5983 6014 0x1efffffffffffffffffffffb40c9f
    0x1f0000000000000000000004bf382 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 612 39)
    (hints := (join 320
        [0x1f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f,
        0x2a0002500023000210002100020000200002000020000200002000020000200001f0001f]))
        (by decide +kernel)

theorem rowBound7120 : RowSum cellPiece70 6014 6045 0x1efffffffffffffffffffffb40c98
    0x1f0000000000000000000004bf37b :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1555 73)
    (hints := (join 320
        [0xa2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2,
        0xad000a8000a6000a4000a3000a3000a3000a2000a2000a2000a2000a2000a2000a2000a2]))
        (by decide +kernel)

theorem rowBound7121 : RowSum cellPiece70 6045 6076 0x1efffffffffffffffffffffb40c9f
    0x1f0000000000000000000004bf382 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 613 39)
    (hints := (join 320
        [0x200002000020000200001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f,
        0x2a0002600023000220002100021000200002000020000200002000020000200002000020]))
        (by decide +kernel)

theorem rowBound7122 : RowSum cellPiece70 6076 6107 0x1efffffffffffffffffffffb40c98
    0x1f0000000000000000000004bf37b :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1554 73)
    (hints := (join 320
        [0xa2000a2000a2000a2000a2000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1,
        0xac000a8000a5000a4000a3000a3000a2000a2000a2000a2000a2000a2000a2000a2000a2]))
        (by decide +kernel)

theorem rowBound7123 : RowSum cellPiece70 6107 6138 0x1efffffffffffffffffffffb40c9f
    0x1f0000000000000000000004bf382 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 613 39)
    (hints := (join 320
        [0x20000200002000020000200002000020000200002000020000200002000020000200002000020,
        0x2b0002600024000220002100021000210002000020000200002000020000200002000020]))
        (by decide +kernel)

theorem rowBound7124 : RowSum cellPiece70 6138 6169 0x1efffffffffffffffffffffb40c99
    0x1f0000000000000000000004bf37c :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1554 73)
    (hints := (join 320
        [0xa1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1,
        0xac000a7000a5000a3000a3000a2000a2000a2000a2000a2000a2000a2000a2000a1000a1]))
        (by decide +kernel)

theorem rowBound7125 : RowSum cellPiece70 6169 6200 0x1efffffffffffffffffffffb40c9f
    0x1f0000000000000000000004bf382 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 614 39)
    (hints := (join 320
        [0x20000200002000020000200002000020000200002000020000200002000020000200002000020,
        0x2b0002600024000230002200021000210002100021000210002100021000210002100021]))
        (by decide +kernel)

theorem rowBound7126 : RowSum cellPiece70 6200 6231 0x1efffffffffffffffffffffb40c99
    0x1f0000000000000000000004bf37c :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1577 74)
    (hints := (join 320
        [0xa1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1,
        0xac000a7000a5000a3000a2000a2000a2000a1000a1000a1000a1000a1000a1000a1000a1]))
        (by decide +kernel)

theorem rowBound7127 : RowSum cellPiece70 6231 6262 0x1efffffffffffffffffffffb40ca0
    0x1f0000000000000000000004bf383 :=
  rowCheck_sound constants144_valid (E := rowFormat 192 426 640 40)
    (hints := (join 320
        [0x21000210002100021000210002100021000200002000020000200002000020000200002000020,
        0x2c0002700024000230002200022000220002100021000210002100021000210002100021]))
        (by decide +kernel)

theorem rowBound7128 : RowSum cellPiece70 6262 6293 0x1efffffffffffffffffffffb40c99
    0x1f0000000000000000000004bf37c :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1577 74)
    (hints := (join 320
        [0xa1000a1000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0,
        0xab000a6000a4000a3000a2000a2000a1000a1000a1000a1000a1000a1000a1000a1000a1]))
        (by decide +kernel)

theorem rowBound7129 : RowSum cellPiece70 6293 6324 0x1efffffffffffffffffffffb40ca0
    0x1f0000000000000000000004bf383 :=
  rowCheck_sound constants144_valid (E := rowFormat 192 426 640 40)
    (hints := (join 320
        [0x21000210002100021000210002100021000210002100021000210002100021000210002100021,
        0x2c0002700025000230002300022000220002200021000210002100021000210002100021]))
        (by decide +kernel)

theorem rowBound7130 : RowSum cellPiece70 6324 6355 0x1efffffffffffffffffffffb40c9a
    0x1f0000000000000000000004bf37d :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1552 73)
    (hints := (join 320
        [0xa0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0,
        0xab000a6000a4000a2000a1000a1000a1000a1000a0000a0000a0000a0000a0000a0000a0]))
        (by decide +kernel)

theorem rowBound7131 : RowSum cellPiece70 6355 6386 0x1efffffffffffffffffffffb40ca0
    0x1f0000000000000000000004bf383 :=
  rowCheck_sound constants144_valid (E := rowFormat 192 426 640 40)
    (hints := (join 320
        [0x22000220002200021000210002100021000210002100021000210002100021000210002100021,
        0x2c0002800025000240002300023000220002200022000220002200022000220002200022]))
        (by decide +kernel)

theorem rowBound7132 : RowSum cellPiece70 6386 6417 0x1efffffffffffffffffffffb40c9a
    0x1f0000000000000000000004bf37d :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1552 73)
    (hints := (join 320
        [0xa0000a0000a0000a0000a0000a00009f0009f0009f0009f0009f0009f0009f0009f0009f0009f,
        0xaa000a6000a3000a2000a1000a1000a0000a0000a0000a0000a0000a0000a0000a0000a0]))
        (by decide +kernel)

theorem rowBound7133 : RowSum cellPiece70 6417 6448 0x1efffffffffffffffffffffb40ca0
    0x1f0000000000000000000004bf383 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 616 39)
    (hints := (join 320
        [0x22000220002200022000220002200022000220002200022000220002200022000220002200022,
        0x2d0002800026000240002300023000230002200022000220002200022000220002200022]))
        (by decide +kernel)

theorem rowBound7134 : RowSum cellPiece70 6448 6479 0x1efffffffffffffffffffffb40c9a
    0x1f0000000000000000000004bf37d :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1551 73)
    (hints := (join 320
        [0x9f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f,
        0xaa000a5000a3000a1000a1000a0000a0000a0000a0000a0000a0000a0000a0000a00009f]))
        (by decide +kernel)

theorem rowBound7135 : RowSum cellPiece70 6479 6510 0x1efffffffffffffffffffffb40ca0
    0x1f0000000000000000000004bf383 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 616 39)
    (hints := (join 320
        [0x22000220002200022000220002200022000220002200022000220002200022000220002200022,
        0x2d0002800026000250002400023000230002300023000230002300023000230002300022]))
        (by decide +kernel)

theorem rowBound7136 : RowSum cellPiece70 6510 6541 0x1efffffffffffffffffffffb40c9a
    0x1f0000000000000000000004bf37d :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1550 73)
    (hints := (join 320
        [0x9f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f,
        0xaa000a5000a3000a1000a0000a0000a00009f0009f0009f0009f0009f0009f0009f0009f]))
        (by decide +kernel)

theorem rowBound7137 : RowSum cellPiece70 6541 6572 0x1efffffffffffffffffffffb40ca0
    0x1f0000000000000000000004bf383 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 617 39)
    (hints := (join 320
        [0x23000230002300023000230002300023000220002200022000220002200022000220002200022,
        0x2d0002900026000250002400024000230002300023000230002300023000230002300023]))
        (by decide +kernel)

theorem fileBound333 : RowSum cellPiece70 5952 6572 0x26bffffffffffffffffffffa10fc36
    0x26c000000000000000000005ef05f2 :=
  ((((rowBound7118.join rowBound7119).join (rowBound7120.join (rowBound7121.join
      rowBound7122))).join ((rowBound7123.join rowBound7124).join (rowBound7125.join
      (rowBound7126.join rowBound7127)))).join (((rowBound7128.join rowBound7129).join
      (rowBound7130.join (rowBound7131.join rowBound7132))).join ((rowBound7133.join
      rowBound7134).join (rowBound7135.join (rowBound7136.join rowBound7137))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
