/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 66, part 275

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6033 : RowSum cellPiece66 660 693 0x20fffffffffffffffffffffb22531
    0x210000000000000000000004ddbc0 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1474 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa10009f0009d0009d0009c0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound6034 : RowSum cellPiece66 693 726 0x20fffffffffffffffffffffb54d88
    0x21000000000000000000000510417 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0100f0100f0140f0180e0180e0180e01c0e01c0e0240e,
        0x1a0001700015004130081200c110081100c1000c1000c1000c100100f0100f0100f0100f0100f, 0x20]))
        (by decide +kernel)

theorem rowBound6035 : RowSum cellPiece66 726 759 0x20fffffffffffffffffffffb22540
    0x210000000000000000000004ddbcf :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1473 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa10009f0009d0009c0009c0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound6036 : RowSum cellPiece66 759 792 0x20fffffffffffffffffffffb59748
    0x21000000000000000000000514dd7 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0100f0100f0100f0140f0180e0180e01c0e01c0e0200e,
        0x1a00017000150041300812008110081100c1000c1000c1000c100100f0100f0100f0100f0100f, 0x20]))
        (by decide +kernel)

theorem rowBound6037 : RowSum cellPiece66 792 825 0x20fffffffffffffffffffffb22550
    0x210000000000000000000004ddbdf :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1473 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa10009f0009d0009c0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound6038 : RowSum cellPiece66 825 858 0x20fffffffffffffffffffffb5e0a9
    0x21000000000000000000000519738 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0100f0100f0100f0140f0180e0180e01c0e01c0e0200e,
        0x1a00017000150041300812008110081100c1000c1000c1000c1000c100100f0100f0100f0100f, 0x20]))
        (by decide +kernel)

theorem rowBound6039 : RowSum cellPiece66 858 891 0x20fffffffffffffffffffffb22562
    0x210000000000000000000004ddbf1 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1473 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa10009f0009d0009c0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound6040 : RowSum cellPiece66 891 924 0x20fffffffffffffffffffffb629a8
    0x2100000000000000000000051e037 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0xc0f0100f0100f0100f0100f0100f0100f0100f0100f0100f0100f0140f0180e0180e01c0e0200e,
        0x1a00017000150041300412008110081100c1000c1000c1000c1000c100100f0100f00c0f00c0f, 0x20]))
        (by decide +kernel)

theorem rowBound6041 : RowSum cellPiece66 924 957 0x20fffffffffffffffffffffb22575
    0x210000000000000000000004ddc04 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1473 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009a0009a0009a0009a0009a0009a0009a0009a,
        0xa10009f0009d0009c0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound6042 : RowSum cellPiece66 957 990 0x20fffffffffffffffffffffb67241
    0x210000000000000000000005228d0 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0xc0f00c0f00c0f0100f0100f0100f0100f0100f0100f0100f0100f0140f0140f0180e01c0e0200e,
        0x1a00017000150041300412008110081100c1000c1000c1000c1000c1000c0f00c0f00c0f00c0f, 0x20]))
        (by decide +kernel)

theorem rowBound6043 : RowSum cellPiece66 990 1023 0x20fffffffffffffffffffffb2258a
    0x210000000000000000000004ddc19 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1473 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a,
        0xa10009f0009d0009c0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound6044 : RowSum cellPiece66 1023 1056 0x20fffffffffffffffffffffb6ba75
    0x21000000000000000000000527104 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0xc0f00c0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0100f0140f0140f0140f01c0e0200e,
        0x1a00017000150041300412008110081100c1000c1000c1000c100081000c0f008100081000c0f, 0x20]))
        (by decide +kernel)

theorem rowBound6045 : RowSum cellPiece66 1056 1089 0x20fffffffffffffffffffffb225a1
    0x210000000000000000000004ddc30 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1473 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a,
        0xa10009f0009d0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound6046 : RowSum cellPiece66 1089 1122 0x20fffffffffffffffffffffb70243
    0x2100000000000000000000052b8d2 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0xc0f00c0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x1a00017000150041300412008110081100c1000c1000c10008100081000810008100081000810, 0x20]))
        (by decide +kernel)

theorem rowBound6047 : RowSum cellPiece66 1122 1155 0x20fffffffffffffffffffffb225ba
    0x210000000000000000000004ddc49 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1473 68)
    (hints := (join 320
        [0x9b0009b0009b0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a,
        0xa10009f0009d0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound6048 : RowSum cellPiece66 1155 1188 0x20fffffffffffffffffffffb749ae
    0x2100000000000000000000053003d :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x81000c0f00c0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x1a00017000150001300412008110081100c1000c1000810008100081000810008100081000810, 0x20]))
        (by decide +kernel)

theorem rowBound6049 : RowSum cellPiece66 1188 1221 0x20fffffffffffffffffffffb225d5
    0x210000000000000000000004ddc64 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1473 68)
    (hints := (join 320
        [0x9b0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a,
        0xa10009e0009d0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b, 0xa5]))
        (by decide +kernel)

theorem rowBound6050 : RowSum cellPiece66 1221 1254 0x20fffffffffffffffffffffb790bc
    0x2100000000000000000000053474b :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x8100081000c0f00c0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x1a00017000150001300412008110081100c1000c1000810008100081000810008100081000810, 0x20]))
        (by decide +kernel)

theorem rowBound6051 : RowSum cellPiece66 1254 1287 0x20fffffffffffffffffffffb225f3
    0x210000000000000000000004ddc82 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1473 68)
    (hints := (join 320
        [0x9a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a,
        0xa10009e0009d0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b, 0xa5]))
        (by decide +kernel)

theorem rowBound6052 : RowSum cellPiece66 1287 1320 0x20fffffffffffffffffffffb7d774
    0x21000000000000000000000538e03 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x810008100081000c0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x1a00017000150001300412008110081100c100081000810008100081000810008100081000810, 0x20]))
        (by decide +kernel)

theorem fileBound275 : RowSum cellPiece66 660 1320 0x293ffffffffffffffffffffa17473d
    0x294000000000000000000006418a69 :=
  ((((rowBound6033.join rowBound6034).join (rowBound6035.join (rowBound6036.join
      rowBound6037))).join ((rowBound6038.join rowBound6039).join (rowBound6040.join
      (rowBound6041.join rowBound6042)))).join (((rowBound6043.join rowBound6044).join
      (rowBound6045.join (rowBound6046.join rowBound6047))).join ((rowBound6048.join
      rowBound6049).join (rowBound6050.join (rowBound6051.join rowBound6052))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
