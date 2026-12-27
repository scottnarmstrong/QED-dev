/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 65, part 273

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6004 : RowSum cellPiece65 1089 1122 0x20fffffffffffffffffffffb224e8
    0x210000000000000000000004ddb77 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1528 70)
    (hints := (join 320
        [0xa0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0,
        0xa6000a4000a2000a1000a1000a1000a1000a0000a0000a0000a0000a0000a0000a0000a0000a0, 0xab]))
        (by decide +kernel)

theorem rowBound6005 : RowSum cellPiece65 1122 1155 0x20fffffffffffffffffffffb22554
    0x210000000000000000000004ddbe3 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1548 71)
    (hints := (join 320
        [0x9d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d,
        0xa3000a1000a00009f0009e0009e0009e0009e0009e0009e0009e0009e0009e0009d0009d0009d, 0xa8]))
        (by decide +kernel)

theorem rowBound6006 : RowSum cellPiece65 1155 1188 0x20fffffffffffffffffffffb224f3
    0x210000000000000000000004ddb82 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1528 70)
    (hints := (join 320
        [0xa0000a00009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f,
        0xa6000a3000a2000a1000a1000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0, 0xaa]))
        (by decide +kernel)

theorem rowBound6007 : RowSum cellPiece65 1188 1221 0x20fffffffffffffffffffffb22546
    0x210000000000000000000004ddbd5 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1525 70)
    (hints := (join 320
        [0x9e0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d,
        0xa4000a1000a00009f0009f0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e, 0xa8]))
        (by decide +kernel)

theorem rowBound6008 : RowSum cellPiece65 1221 1254 0x20fffffffffffffffffffffb224ff
    0x210000000000000000000004ddb8e :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1527 70)
    (hints := (join 320
        [0x9f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f,
        0xa5000a3000a2000a1000a0000a0000a00009f0009f0009f0009f0009f0009f0009f0009f0009f, 0xaa]))
        (by decide +kernel)

theorem rowBound6009 : RowSum cellPiece65 1254 1287 0x20fffffffffffffffffffffb22538
    0x210000000000000000000004ddbc7 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1525 70)
    (hints := (join 320
        [0x9e0009e0009e0009e0009e0009e0009e0009e0009e0009d0009d0009d0009d0009d0009d0009d,
        0xa4000a2000a00009f0009f0009f0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e, 0xa9]))
        (by decide +kernel)

theorem rowBound6010 : RowSum cellPiece65 1287 1320 0x20fffffffffffffffffffffb2250d
    0x210000000000000000000004ddb9c :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1550 71)
    (hints := (join 320
        [0x9f0009f0009f0009f0009f0009f0009f0009e0009e0009e0009e0009e0009e0009e0009e0009e,
        0xa5000a3000a1000a0000a0000a00009f0009f0009f0009f0009f0009f0009f0009f0009f0009f, 0xaa]))
        (by decide +kernel)

theorem rowBound6011 : RowSum cellPiece65 1320 1353 0x20fffffffffffffffffffffb22529
    0x210000000000000000000004ddbb8 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1525 70)
    (hints := (join 320
        [0x9e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e,
        0xa4000a2000a1000a00009f0009f0009f0009e0009e0009e0009e0009e0009e0009e0009e0009e, 0xa9]))
        (by decide +kernel)

theorem rowBound6012 : RowSum cellPiece65 1353 1386 0x20fffffffffffffffffffffb2251b
    0x210000000000000000000004ddbaa :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1526 70)
    (hints := (join 320
        [0x9e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e,
        0xa5000a2000a1000a0000a00009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f, 0xa9]))
        (by decide +kernel)

theorem fileBound273 : RowSum cellPiece65 1089 1386 0x128ffffffffffffffffffffd434dfd
    0x129000000000000000000002bcb904 :=
  (((rowBound6004.join rowBound6005).join (rowBound6006.join rowBound6007)).join ((rowBound6008.join
      rowBound6009).join (rowBound6010.join (rowBound6011.join rowBound6012)))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
