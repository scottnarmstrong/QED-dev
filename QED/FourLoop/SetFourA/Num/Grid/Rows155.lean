/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 52, part 155

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound3828 : RowSum cellPiece52 7380 7421 0x290000000e53f92760331e3ac1cfc
    0x290000000e53f92760331e4750405 :=
  rowCheck_sound constants144_valid (E := rowFormat 200 442 671 33)
    (hints := (join 320
        [0x27000270002700027000270002700027000270002700027000270002700027000270002700027,
        0x28000280002800028000280002800028000280002700027000270002700027000270002700027,
        0x330002e0002c0002b0002a00029000290002800028])) (by decide +kernel)

theorem rowBound3829 : RowSum cellPiece52 7421 7462 0x290000000ece745a99ad178750625
    0x290000000ece745a99ad1793ded2e :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 621 31)
    (hints := (join 320
        [0x25000250002500025000250002500025000250002500025000250002500025000250002500025,
        0x26000260002600026000260002600026000260002600026000260002600026000260002500025,
        0x310002d0002a000290002800027000270002700026])) (by decide +kernel)

theorem rowBound3830 : RowSum cellPiece52 7462 7503 0x290000000e773625d1a5c6a8d3731
    0x290000000e773625d1a5c6b561e3a :=
  rowCheck_sound constants144_valid (E := rowFormat 200 442 670 33)
    (hints := (join 320
        [0x27000270002700027000270002700027000270002700027000270002700027000270002700027,
        0x27000270002700027000270002700027000270002700027000270002700027000270002700027,
        0x330002e0002c0002a0002900028000280002800028])) (by decide +kernel)

theorem rowBound3831 : RowSum cellPiece52 7503 7544 0x290000000eb43649703dafbb6b757
    0x290000000eb43649703dafc7f9e60 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 621 31)
    (hints := (join 320
        [0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x320002d0002b000290002800027000270002700027])) (by decide +kernel)

theorem rowBound3832 : RowSum cellPiece52 7544 7585 0x290000000e9734a9197b5a846d6fe
    0x290000000e9734a9197b5a90fbe07 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 622 31)
    (hints := (join 320
        [0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x27000270002700027000270002700027000270002700027000270002600026000260002600026,
        0x320002e0002b0002a0002900028000280002700027])) (by decide +kernel)

theorem fileBound155 : RowSum cellPiece52 7380 7585 0xcd00000048e50e9a553f06aabe8a7
    0xcd00000048e50e9a553f06e986bd4 :=
  ((rowBound3828.join rowBound3829).join (rowBound3830.join (rowBound3831.join rowBound3832))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
