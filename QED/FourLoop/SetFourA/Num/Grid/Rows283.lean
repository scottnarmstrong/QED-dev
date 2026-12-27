/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 66, part 283

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6193 : RowSum cellPiece66 5940 5973 0x20fffffffffffffffffffffbe833d
    0x210000000000000000000005a39cc :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1403 66)
    (hints := (join 320
        [0x8b0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a,
        0x910008e0008d0008c0008c0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b, 0x95]))
        (by decide +kernel)

theorem rowBound6194 : RowSum cellPiece66 5973 6006 0x20fffffffffffffffffffffce0ad5
    0x2100000000000000000000069c164 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 585 36)
    (hints := (join 320
        [0x1d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d,
        0x2400021000200001f0001e0001e0001e0001e0001e0001e0001e0001e0001d0001d0001d0001d, 0x28]))
        (by decide +kernel)

theorem rowBound6195 : RowSum cellPiece66 6006 6039 0x20fffffffffffffffffffffbf4b34
    0x210000000000000000000005b01c3 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1403 66)
    (hints := (join 320
        [0x8a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a,
        0x900008e0008d0008c0008b0008b0008b0008a0008a0008a0008a0008a0008a0008a0008a0008a, 0x95]))
        (by decide +kernel)

theorem rowBound6196 : RowSum cellPiece66 6039 6072 0x20fffffffffffffffffffffce4b9a
    0x210000000000000000000006a0229 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 586 36)
    (hints := (join 320
        [0x1e0001e0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d,
        0x2400022000200001f0001f0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e, 0x29]))
        (by decide +kernel)

theorem rowBound6197 : RowSum cellPiece66 6072 6105 0x20fffffffffffffffffffffc0108f
    0x210000000000000000000005bc71e :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1426 67)
    (hints := (join 320
        [0x8a0008a0008a0008a0008a0008a0008a000890008900089000890008900089000890008900089,
        0x900008e0008c0008b0008b0008b0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a, 0x95]))
        (by decide +kernel)

theorem rowBound6198 : RowSum cellPiece66 6105 6138 0x20fffffffffffffffffffffce8b68
    0x210000000000000000000006a41f7 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 587 36)
    (hints := (join 320
        [0x1e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e,
        0x240002200020000200001f0001f0001f0001e0001e0001e0001e0001e0001e0001e0001e0001e, 0x29]))
        (by decide +kernel)

theorem rowBound6199 : RowSum cellPiece66 6138 6171 0x20fffffffffffffffffffffc0d1e0
    0x210000000000000000000005c886f :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1426 67)
    (hints := (join 320
        [0x89000890008900089000890008900089000890008900089000890008900089000890008900089,
        0x900008d0008c0008b0008b0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a00089, 0x94]))
        (by decide +kernel)

theorem rowBound6200 : RowSum cellPiece66 6171 6204 0x20fffffffffffffffffffffceca41
    0x210000000000000000000006a80d0 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 611 37)
    (hints := (join 320
        [0x1e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e,
        0x25000220002100020000200001f0001f0001f0001f0001f0001f0001f0001f0001f0001e0001e, 0x29]))
        (by decide +kernel)

theorem rowBound6201 : RowSum cellPiece66 6204 6237 0x20fffffffffffffffffffffc18de5
    0x210000000000000000000005d4474 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1426 67)
    (hints := (join 320
        [0x89000890008900089000890008900089000890008900089000890008900089000890008900089,
        0x8f0008d0008b0008b0008a0008a0008a000890008900089000890008900089000890008900089, 0x94]))
        (by decide +kernel)

theorem rowBound6202 : RowSum cellPiece66 6237 6270 0x20fffffffffffffffffffffcf0827
    0x210000000000000000000006abeb6 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 611 37)
    (hints := (join 320
        [0x1f0001f0001f0001f0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e,
        0x2500023000210002000020000200001f0001f0001f0001f0001f0001f0001f0001f0001f0001f, 0x2a]))
        (by decide +kernel)

theorem rowBound6203 : RowSum cellPiece66 6270 6303 0x20fffffffffffffffffffffc24392
    0x210000000000000000000005dfa21 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1425 67)
    (hints := (join 320
        [0x89000890008900089000880008800088000880008800088000880008800088000880008800088,
        0x8f0008d0008b0008a0008a0008900089000890008900089000890008900089000890008900089, 0x94]))
        (by decide +kernel)

theorem rowBound6204 : RowSum cellPiece66 6303 6336 0x20fffffffffffffffffffffcf451e
    0x210000000000000000000006afbad :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 612 37)
    (hints := (join 320
        [0x1f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f,
        0x250002300022000210002000020000200001f0001f0001f0001f0001f0001f0001f0001f0001f, 0x2a]))
        (by decide +kernel)

theorem rowBound6205 : RowSum cellPiece66 6336 6369 0x20fffffffffffffffffffffc2f217
    0x210000000000000000000005ea8a6 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1400 66)
    (hints := (join 320
        [0x88000880008800088000880008800088000880008800088000880008800088000880008800088,
        0x8e0008c0008b0008a000890008900089000890008900089000890008900089000880008800088, 0x93]))
        (by decide +kernel)

theorem rowBound6206 : RowSum cellPiece66 6369 6402 0x20fffffffffffffffffffffcf8127
    0x210000000000000000000006b37b6 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 612 37)
    (hints := (join 320
        [0x1f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f,
        0x2600023000220002100021000200002000020000200002000020000200002000020000200001f, 0x2a]))
        (by decide +kernel)

theorem rowBound6207 : RowSum cellPiece66 6402 6435 0x20fffffffffffffffffffffc398dd
    0x210000000000000000000005f4f6c :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1400 66)
    (hints := (join 320
        [0x88000880008800088000880008800088000880008800088000880008800088000880008800088,
        0x8e0008c0008a00089000890008900088000880008800088000880008800088000880008800088, 0x93]))
        (by decide +kernel)

theorem rowBound6208 : RowSum cellPiece66 6435 6468 0x20fffffffffffffffffffffcfbc45
    0x210000000000000000000006b72d4 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 613 37)
    (hints := (join 320
        [0x200002000020000200002000020000200001f0001f0001f0001f0001f0001f0001f0001f0001f,
        0x26000240002200021000210002100020000200002000020000200002000020000200002000020, 0x2b]))
        (by decide +kernel)

theorem rowBound6209 : RowSum cellPiece66 6468 6501 0x20fffffffffffffffffffffc43784
    0x210000000000000000000005fee13 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1400 66)
    (hints := (join 320
        [0x88000880008700087000870008700087000870008700087000870008700087000870008700087,
        0x8e0008b0008a00089000890008800088000880008800088000880008800088000880008800088, 0x93]))
        (by decide +kernel)

theorem rowBound6210 : RowSum cellPiece66 6501 6534 0x20fffffffffffffffffffffcff67a
    0x210000000000000000000006bad09 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 613 37)
    (hints := (join 320
        [0x20000200002000020000200002000020000200002000020000200002000020000200002000020,
        0x26000240002300022000210002100021000200002000020000200002000020000200002000020, 0x2b]))
        (by decide +kernel)

theorem rowBound6211 : RowSum cellPiece66 6534 6567 0x20fffffffffffffffffffffc4cde2
    0x21000000000000000000000608471 :=
  rowCheck_sound constants224_valid (E := rowFormat 384 810 1351 64)
    (hints := (join 320
        [0x87000870008700087000870008700087000870008700087000870008700087000870008700087,
        0x8d0008b0008a00089000880008800088000870008700087000870008700087000870008700087, 0x92]))
        (by decide +kernel)

theorem rowBound6212 : RowSum cellPiece66 6567 6600 0x20fffffffffffffffffffffd02fca
    0x210000000000000000000006be659 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 614 37)
    (hints := (join 320
        [0x21000210002000020000200002000020000200002000020000200002000020000200002000020,
        0x27000250002300022000220002100021000210002100021000210002100021000210002100021, 0x2c]))
        (by decide +kernel)

theorem fileBound283 : RowSum cellPiece66 5940 6600 0x293ffffffffffffffffffffba96fbe
    0x294000000000000000000007d3b2ea :=
  ((((rowBound6193.join rowBound6194).join (rowBound6195.join (rowBound6196.join
      rowBound6197))).join ((rowBound6198.join rowBound6199).join (rowBound6200.join
      (rowBound6201.join rowBound6202)))).join (((rowBound6203.join rowBound6204).join
      (rowBound6205.join (rowBound6206.join rowBound6207))).join ((rowBound6208.join
      rowBound6209).join (rowBound6210.join (rowBound6211.join rowBound6212))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
