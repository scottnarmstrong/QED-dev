/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 68, part 309

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6680 : RowSum cellPiece68 7040 7072 0x1ffffffffffffffffffffffb491f3
    0x200000000000000000000004b908e :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1435 68)
    (hints := (join 320
        [0x90000900009000090000900009000090000900009000090000900009000090000900009000090,
        0x9b000960009400092000910009100091000900009000090000900009000090000900009000090]))
        (by decide +kernel)

theorem rowBound6681 : RowSum cellPiece68 7072 7104 0x1ffffffffffffffffffffffb49900
    0x200000000000000000000004b979b :=
  rowCheck_sound constants144_valid (E := rowFormat 200 442 667 40)
    (hints := (join 320
        [0x25000250002500025000250002500024000240002400024000240002400024000240002400024,
        0x300002b0002900027000260002600026000250002500025000250002500025000250002500025]))
        (by decide +kernel)

theorem rowBound6682 : RowSum cellPiece68 7104 7136 0x1ffffffffffffffffffffffb4922e
    0x200000000000000000000004b90c9 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1434 68)
    (hints := (join 320
        [0x90000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f,
        0x9a000960009300092000910009100090000900009000090000900009000090000900009000090]))
        (by decide +kernel)

theorem rowBound6683 : RowSum cellPiece68 7136 7168 0x1ffffffffffffffffffffffb49926
    0x200000000000000000000004b97c1 :=
  rowCheck_sound constants144_valid (E := rowFormat 200 442 668 40)
    (hints := (join 320
        [0x25000250002500025000250002500025000250002500025000250002500025000250002500025,
        0x300002b0002900027000270002600026000260002500025000250002500025000250002500025]))
        (by decide +kernel)

theorem rowBound6684 : RowSum cellPiece68 7168 7200 0x1ffffffffffffffffffffffb49266
    0x200000000000000000000004b9101 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1434 68)
    (hints := (join 320
        [0x8f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f,
        0x9a000950009300091000910009000090000900008f0008f0008f0008f0008f0008f0008f0008f]))
        (by decide +kernel)

theorem rowBound6685 : RowSum cellPiece68 7200 7232 0x1ffffffffffffffffffffffb4994b
    0x200000000000000000000004b97e6 :=
  rowCheck_sound constants144_valid (E := rowFormat 200 442 669 40)
    (hints := (join 320
        [0x26000260002600025000250002500025000250002500025000250002500025000250002500025,
        0x300002c0002900028000270002700026000260002600026000260002600026000260002600026]))
        (by decide +kernel)

theorem rowBound6686 : RowSum cellPiece68 7232 7264 0x1ffffffffffffffffffffffb4929b
    0x200000000000000000000004b9136 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1433 68)
    (hints := (join 320
        [0x8f0008f0008f0008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9a00095000920009100090000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008f]))
        (by decide +kernel)

theorem rowBound6687 : RowSum cellPiece68 7264 7296 0x1ffffffffffffffffffffffb49970
    0x200000000000000000000004b980b :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 645 39)
    (hints := (join 320
        [0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x310002c0002a00028000270002700027000260002600026000260002600026000260002600026]))
        (by decide +kernel)

theorem rowBound6688 : RowSum cellPiece68 7296 7328 0x1ffffffffffffffffffffffb492cf
    0x200000000000000000000004b916a :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1432 68)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x99000940009200091000900008f0008f0008f0008f0008f0008f0008f0008f0008e0008e0008e]))
        (by decide +kernel)

theorem rowBound6689 : RowSum cellPiece68 7328 7360 0x1ffffffffffffffffffffffb49994
    0x200000000000000000000004b982f :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 646 39)
    (hints := (join 320
        [0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x310002c0002a00029000280002800027000270002700027000270002700027000270002700027]))
        (by decide +kernel)

theorem rowBound6690 : RowSum cellPiece68 7360 7392 0x1ffffffffffffffffffffffb49300
    0x200000000000000000000004b919b :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1432 68)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008d0008d0008d0008d,
        0x990009400092000900008f0008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e]))
        (by decide +kernel)

theorem rowBound6691 : RowSum cellPiece68 7392 7424 0x1ffffffffffffffffffffffb499b7
    0x200000000000000000000004b9852 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 694 41)
    (hints := (join 320
        [0x27000270002700027000270002700027000270002700027000270002700027000270002700027,
        0x320002d0002b00029000280002800028000270002700027000270002700027000270002700027]))
        (by decide +kernel)

theorem rowBound6692 : RowSum cellPiece68 7424 7456 0x1ffffffffffffffffffffffb49330
    0x200000000000000000000004b91cb :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1431 68)
    (hints := (join 320
        [0x8d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x980009300091000900008f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e]))
        (by decide +kernel)

theorem rowBound6693 : RowSum cellPiece68 7456 7488 0x1ffffffffffffffffffffffb499da
    0x200000000000000000000004b9875 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 695 41)
    (hints := (join 320
        [0x27000270002700027000270002700027000270002700027000270002700027000270002700027,
        0x320002d0002b0002a000290002800028000280002800028000280002800028000270002700027]))
        (by decide +kernel)

theorem rowBound6694 : RowSum cellPiece68 7488 7520 0x1ffffffffffffffffffffffb4935e
    0x200000000000000000000004b91f9 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1431 68)
    (hints := (join 320
        [0x8d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x9800093000910008f0008e0008e0008e0008d0008d0008d0008d0008d0008d0008d0008d0008d]))
        (by decide +kernel)

theorem rowBound6695 : RowSum cellPiece68 7520 7552 0x1ffffffffffffffffffffffb499fd
    0x200000000000000000000004b9898 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 695 41)
    (hints := (join 320
        [0x28000280002800028000280002700027000270002700027000270002700027000270002700027,
        0x330002e0002c0002a000290002900028000280002800028000280002800028000280002800028]))
        (by decide +kernel)

theorem rowBound6696 : RowSum cellPiece68 7552 7584 0x1ffffffffffffffffffffffb4938b
    0x200000000000000000000004b9226 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1430 68)
    (hints := (join 320
        [0x8d0008d0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c,
        0x9700093000900008f0008e0008e0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d]))
        (by decide +kernel)

theorem rowBound6697 : RowSum cellPiece68 7584 7616 0x1ffffffffffffffffffffffb49a1f
    0x200000000000000000000004b98ba :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 696 41)
    (hints := (join 320
        [0x28000280002800028000280002800028000280002800028000280002800028000280002800028,
        0x330002e0002c0002a0002a0002900029000290002800028000280002800028000280002800028]))
        (by decide +kernel)

theorem rowBound6698 : RowSum cellPiece68 7616 7648 0x1ffffffffffffffffffffffb493b6
    0x200000000000000000000004b9251 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1406 67)
    (hints := (join 320
        [0x8c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c,
        0x9700092000900008e0008e0008d0008d0008d0008c0008c0008c0008c0008c0008c0008c0008c]))
        (by decide +kernel)

theorem rowBound6699 : RowSum cellPiece68 7648 7680 0x1ffffffffffffffffffffffb49a40
    0x200000000000000000000004b98db :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 697 41)
    (hints := (join 320
        [0x29000290002900028000280002800028000280002800028000280002800028000280002800028,
        0x330002f0002c0002b0002a0002a00029000290002900029000290002900029000290002900029]))
        (by decide +kernel)

theorem fileBound309 : RowSum cellPiece68 7040 7680 0x27fffffffffffffffffffffa1bbd22
    0x280000000000000000000005e7a13e :=
  ((((rowBound6680.join rowBound6681).join (rowBound6682.join (rowBound6683.join
      rowBound6684))).join ((rowBound6685.join rowBound6686).join (rowBound6687.join
      (rowBound6688.join rowBound6689)))).join (((rowBound6690.join rowBound6691).join
      (rowBound6692.join (rowBound6693.join rowBound6694))).join ((rowBound6695.join
      rowBound6696).join (rowBound6697.join (rowBound6698.join rowBound6699))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
