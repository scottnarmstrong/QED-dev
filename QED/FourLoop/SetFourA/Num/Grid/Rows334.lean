/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 334

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound7138 : RowSum cellPiece70 6572 6603 0x1efffffffffffffffffffffb40c9b
    0x1f0000000000000000000004bf37e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1550 73)
    (hints := (join 320
        [0x9f0009f0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e,
        0xa9000a4000a2000a1000a0000a00009f0009f0009f0009f0009f0009f0009f0009f0009f]))
        (by decide +kernel)

theorem rowBound7139 : RowSum cellPiece70 6603 6634 0x1efffffffffffffffffffffb40ca0
    0x1f0000000000000000000004bf383 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 618 39)
    (hints := (join 320
        [0x23000230002300023000230002300023000230002300023000230002300023000230002300023,
        0x2e0002900027000250002500024000240002400023000230002300023000230002300023]))
        (by decide +kernel)

theorem rowBound7140 : RowSum cellPiece70 6634 6665 0x1efffffffffffffffffffffb40c9b
    0x1f0000000000000000000004bf37e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1549 73)
    (hints := (join 320
        [0x9e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e,
        0xa9000a4000a2000a00009f0009f0009f0009f0009e0009e0009e0009e0009e0009e0009e]))
        (by decide +kernel)

theorem rowBound7141 : RowSum cellPiece70 6665 6696 0x1efffffffffffffffffffffb40ca0
    0x1f0000000000000000000004bf383 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 618 39)
    (hints := (join 320
        [0x24000240002400023000230002300023000230002300023000230002300023000230002300023,
        0x2e0002900027000260002500025000240002400024000240002400024000240002400024]))
        (by decide +kernel)

theorem rowBound7142 : RowSum cellPiece70 6696 6727 0x1efffffffffffffffffffffb40c9b
    0x1f0000000000000000000004bf37e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1549 73)
    (hints := (join 320
        [0x9e0009e0009e0009e0009e0009e0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d,
        0xa8000a4000a1000a00009f0009f0009e0009e0009e0009e0009e0009e0009e0009e0009e]))
        (by decide +kernel)

theorem rowBound7143 : RowSum cellPiece70 6727 6758 0x1efffffffffffffffffffffb40ca1
    0x1f0000000000000000000004bf384 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 618 39)
    (hints := (join 320
        [0x24000240002400024000240002400024000240002400024000240002400024000240002400024,
        0x2f0002a00028000260002500025000250002400024000240002400024000240002400024]))
        (by decide +kernel)

theorem rowBound7144 : RowSum cellPiece70 6758 6789 0x1efffffffffffffffffffffb40c9b
    0x1f0000000000000000000004bf37e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1549 73)
    (hints := (join 320
        [0x9d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d,
        0xa8000a3000a10009f0009f0009e0009e0009e0009e0009e0009e0009e0009e0009d0009d]))
        (by decide +kernel)

theorem rowBound7145 : RowSum cellPiece70 6789 6820 0x1efffffffffffffffffffffb40ca1
    0x1f0000000000000000000004bf384 :=
  rowCheck_sound constants144_valid (E := rowFormat 200 442 667 41)
    (hints := (join 320
        [0x24000240002400024000240002400024000240002400024000240002400024000240002400024,
        0x2f0002a00028000270002600025000250002500025000250002500025000250002500025]))
        (by decide +kernel)

theorem rowBound7146 : RowSum cellPiece70 6820 6851 0x1efffffffffffffffffffffb40c9b
    0x1f0000000000000000000004bf37e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1548 73)
    (hints := (join 320
        [0x9d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d,
        0xa8000a3000a10009f0009e0009e0009e0009d0009d0009d0009d0009d0009d0009d0009d]))
        (by decide +kernel)

theorem rowBound7147 : RowSum cellPiece70 6851 6882 0x1efffffffffffffffffffffb40ca1
    0x1f0000000000000000000004bf384 :=
  rowCheck_sound constants144_valid (E := rowFormat 200 442 668 41)
    (hints := (join 320
        [0x25000250002500025000250002500025000250002400024000240002400024000240002400024,
        0x2f0002b00028000270002600026000260002500025000250002500025000250002500025]))
        (by decide +kernel)

theorem rowBound7148 : RowSum cellPiece70 6882 6913 0x1efffffffffffffffffffffb40c9c
    0x1f0000000000000000000004bf37f :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1547 73)
    (hints := (join 320
        [0x9d0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c,
        0xa7000a2000a00009f0009e0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d]))
        (by decide +kernel)

theorem rowBound7149 : RowSum cellPiece70 6913 6944 0x1efffffffffffffffffffffb40ca1
    0x1f0000000000000000000004bf384 :=
  rowCheck_sound constants144_valid (E := rowFormat 200 442 668 41)
    (hints := (join 320
        [0x25000250002500025000250002500025000250002500025000250002500025000250002500025,
        0x300002b00029000270002700026000260002600025000250002500025000250002500025]))
        (by decide +kernel)

theorem rowBound7150 : RowSum cellPiece70 6944 6975 0x1efffffffffffffffffffffb40c9c
    0x1f0000000000000000000004bf37f :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1523 72)
    (hints := (join 320
        [0x9c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c,
        0xa7000a2000a00009e0009d0009d0009d0009c0009c0009c0009c0009c0009c0009c0009c]))
        (by decide +kernel)

theorem rowBound7151 : RowSum cellPiece70 6975 7006 0x1efffffffffffffffffffffb40ca1
    0x1f0000000000000000000004bf384 :=
  rowCheck_sound constants144_valid (E := rowFormat 200 442 669 41)
    (hints := (join 320
        [0x26000260002600026000250002500025000250002500025000250002500025000250002500025,
        0x300002c00029000280002700027000260002600026000260002600026000260002600026]))
        (by decide +kernel)

theorem rowBound7152 : RowSum cellPiece70 7006 7037 0x1efffffffffffffffffffffb40c9c
    0x1f0000000000000000000004bf37f :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1522 72)
    (hints := (join 320
        [0x9c0009c0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa6000a20009f0009e0009d0009d0009c0009c0009c0009c0009c0009c0009c0009c0009c]))
        (by decide +kernel)

theorem rowBound7153 : RowSum cellPiece70 7037 7068 0x1efffffffffffffffffffffb40ca1
    0x1f0000000000000000000004bf384 :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 645 40)
    (hints := (join 320
        [0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x310002c0002a000280002700027000270002600026000260002600026000260002600026]))
        (by decide +kernel)

theorem rowBound7154 : RowSum cellPiece70 7068 7099 0x1efffffffffffffffffffffb40c9c
    0x1f0000000000000000000004bf37f :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1522 72)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa6000a10009f0009d0009d0009c0009c0009c0009b0009b0009b0009b0009b0009b0009b]))
        (by decide +kernel)

theorem rowBound7155 : RowSum cellPiece70 7099 7130 0x1efffffffffffffffffffffb40ca1
    0x1f0000000000000000000004bf384 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 694 42)
    (hints := (join 320
        [0x27000270002600026000260002600026000260002600026000260002600026000260002600026,
        0x310002c0002a000290002800028000270002700027000270002700027000270002700027]))
        (by decide +kernel)

theorem rowBound7156 : RowSum cellPiece70 7130 7161 0x1efffffffffffffffffffffb40c9c
    0x1f0000000000000000000004bf37f :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1521 72)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009a0009a0009a0009a0009a0009a0009a0009a0009a,
        0xa5000a10009e0009d0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b]))
        (by decide +kernel)

theorem rowBound7157 : RowSum cellPiece70 7161 7192 0x1efffffffffffffffffffffb40ca1
    0x1f0000000000000000000004bf384 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 694 42)
    (hints := (join 320
        [0x27000270002700027000270002700027000270002700027000270002700027000270002700027,
        0x320002d0002b000290002800028000280002700027000270002700027000270002700027]))
        (by decide +kernel)

theorem fileBound334 : RowSum cellPiece70 6572 7192 0x26bffffffffffffffffffffa10fc5b
    0x26c000000000000000000005ef0617 :=
  ((((rowBound7138.join rowBound7139).join (rowBound7140.join (rowBound7141.join
      rowBound7142))).join ((rowBound7143.join rowBound7144).join (rowBound7145.join
      (rowBound7146.join rowBound7147)))).join (((rowBound7148.join rowBound7149).join
      (rowBound7150.join (rowBound7151.join rowBound7152))).join ((rowBound7153.join
      rowBound7154).join (rowBound7155.join (rowBound7156.join rowBound7157))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
