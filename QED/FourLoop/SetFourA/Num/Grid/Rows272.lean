/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 65, part 272

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound5988 : RowSum cellPiece65 561 594 0x20fffffffffffffffffffffb224bb
    0x210000000000000000000004ddb4a :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1559 71)
    (hints := (join 320
        [0xa5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5,
        0xab000a9000a8000a7000a6000a6000a6000a5000a5000a5000a5000a5000a5000a5000a5000a5, 0xb0]))
        (by decide +kernel)

theorem rowBound5989 : RowSum cellPiece65 594 627 0x20fffffffffffffffffffffb22578
    0x210000000000000000000004ddc07 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1522 70)
    (hints := (join 320
        [0x9c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009b0009b0009b0009b,
        0xa2000a00009e0009d0009d0009d0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c, 0xa7]))
        (by decide +kernel)

theorem rowBound5990 : RowSum cellPiece65 627 660 0x20fffffffffffffffffffffb224bd
    0x210000000000000000000004ddb4c :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1558 71)
    (hints := (join 320
        [0xa4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4,
        0xaa000a8000a7000a6000a5000a5000a5000a5000a5000a5000a5000a5000a5000a4000a4000a4, 0xaf]))
        (by decide +kernel)

theorem rowBound5991 : RowSum cellPiece65 660 693 0x20fffffffffffffffffffffb2257d
    0x210000000000000000000004ddc0c :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1547 71)
    (hints := (join 320
        [0x9c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c,
        0xa2000a00009e0009d0009d0009d0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c, 0xa7]))
        (by decide +kernel)

theorem rowBound5992 : RowSum cellPiece65 693 726 0x20fffffffffffffffffffffb224c0
    0x210000000000000000000004ddb4f :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1557 71)
    (hints := (join 320
        [0xa4000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3,
        0xaa000a7000a6000a5000a5000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4, 0xae]))
        (by decide +kernel)

theorem rowBound5993 : RowSum cellPiece65 726 759 0x20fffffffffffffffffffffb2257f
    0x210000000000000000000004ddc0e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1547 71)
    (hints := (join 320
        [0x9c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c,
        0xa2000a00009f0009e0009d0009d0009d0009c0009c0009c0009c0009c0009c0009c0009c0009c, 0xa7]))
        (by decide +kernel)

theorem rowBound5994 : RowSum cellPiece65 759 792 0x20fffffffffffffffffffffb224c3
    0x210000000000000000000004ddb52 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1556 71)
    (hints := (join 320
        [0xa3000a3000a3000a3000a3000a3000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2,
        0xa9000a7000a5000a4000a4000a4000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3, 0xae]))
        (by decide +kernel)

theorem rowBound5995 : RowSum cellPiece65 792 825 0x20fffffffffffffffffffffb2257e
    0x210000000000000000000004ddc0d :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1523 70)
    (hints := (join 320
        [0x9c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c,
        0xa2000a00009f0009e0009d0009d0009d0009d0009d0009d0009d0009d0009c0009c0009c0009c, 0xa7]))
        (by decide +kernel)

theorem rowBound5996 : RowSum cellPiece65 825 858 0x20fffffffffffffffffffffb224c8
    0x210000000000000000000004ddb57 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1531 70)
    (hints := (join 320
        [0xa2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2,
        0xa8000a6000a5000a4000a3000a3000a3000a2000a2000a2000a2000a2000a2000a2000a2000a2, 0xad]))
        (by decide +kernel)

theorem rowBound5997 : RowSum cellPiece65 858 891 0x20fffffffffffffffffffffb2257a
    0x210000000000000000000004ddc09 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1523 70)
    (hints := (join 320
        [0x9c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c,
        0xa3000a00009f0009e0009e0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d, 0xa7]))
        (by decide +kernel)

theorem rowBound5998 : RowSum cellPiece65 891 924 0x20fffffffffffffffffffffb224ce
    0x210000000000000000000004ddb5d :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1530 70)
    (hints := (join 320
        [0xa2000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1,
        0xa8000a5000a4000a3000a3000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2, 0xac]))
        (by decide +kernel)

theorem rowBound5999 : RowSum cellPiece65 924 957 0x20fffffffffffffffffffffb22574
    0x210000000000000000000004ddc03 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1547 71)
    (hints := (join 320
        [0x9d0009d0009d0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c,
        0xa3000a10009f0009e0009e0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d, 0xa8]))
        (by decide +kernel)

theorem rowBound6000 : RowSum cellPiece65 957 990 0x20fffffffffffffffffffffb224d5
    0x210000000000000000000004ddb64 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1529 70)
    (hints := (join 320
        [0xa1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1,
        0xa7000a5000a3000a2000a2000a2000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1, 0xac]))
        (by decide +kernel)

theorem rowBound6001 : RowSum cellPiece65 990 1023 0x20fffffffffffffffffffffb2256b
    0x210000000000000000000004ddbfa :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1548 71)
    (hints := (join 320
        [0x9d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009c0009c0009c0009c0009c0009c,
        0xa3000a10009f0009e0009e0009e0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d, 0xa8]))
        (by decide +kernel)

theorem rowBound6002 : RowSum cellPiece65 1023 1056 0x20fffffffffffffffffffffb224de
    0x210000000000000000000004ddb6d :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1529 70)
    (hints := (join 320
        [0xa0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0,
        0xa7000a4000a3000a2000a2000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1, 0xab]))
        (by decide +kernel)

theorem rowBound6003 : RowSum cellPiece65 1056 1089 0x20fffffffffffffffffffffb22560
    0x210000000000000000000004ddbef :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1548 71)
    (hints := (join 320
        [0x9d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d,
        0xa3000a10009f0009f0009e0009e0009e0009d0009d0009d0009d0009d0009d0009d0009d0009d, 0xa8]))
        (by decide +kernel)

theorem fileBound272 : RowSum cellPiece65 561 1089 0x20fffffffffffffffffffffb2251ef
    0x210000000000000000000004ddbadf :=
  ((((rowBound5988.join rowBound5989).join (rowBound5990.join rowBound5991)).join
      ((rowBound5992.join rowBound5993).join (rowBound5994.join rowBound5995))).join
      (((rowBound5996.join rowBound5997).join (rowBound5998.join rowBound5999)).join
      ((rowBound6000.join rowBound6001).join (rowBound6002.join rowBound6003)))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
