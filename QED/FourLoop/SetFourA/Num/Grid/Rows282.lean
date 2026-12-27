/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 66, part 282

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6173 : RowSum cellPiece66 5280 5313 0x20fffffffffffffffffffffb777cd
    0x21000000000000000000000532e5c :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1432 67)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9400092000900008f0008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e, 0x99]))
        (by decide +kernel)

theorem rowBound6174 : RowSum cellPiece66 5313 5346 0x20fffffffffffffffffffffcb4c56
    0x210000000000000000000006702e5 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 35)
    (hints := (join 320
        [0x1a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001900019000190001900019,
        0x200001e0001d0001c0001b0001b0001b0001a0001a0001a0001a0001a0001a0001a0001a0001a, 0x25]))
        (by decide +kernel)

theorem rowBound6175 : RowSum cellPiece66 5346 5379 0x20fffffffffffffffffffffb80905
    0x2100000000000000000000053bf94 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1432 67)
    (hints := (join 320
        [0x8e0008e0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x9400091000900008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e, 0x98]))
        (by decide +kernel)

theorem rowBound6176 : RowSum cellPiece66 5379 5412 0x20fffffffffffffffffffffcb9725
    0x21000000000000000000000674db4 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 35)
    (hints := (join 320
        [0x1a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a,
        0x210001e0001d0001c0001b0001b0001b0001b0001b0001b0001b0001a0001a0001a0001a0001a, 0x25]))
        (by decide +kernel)

theorem rowBound6177 : RowSum cellPiece66 5412 5445 0x20fffffffffffffffffffffb8a452
    0x21000000000000000000000545ae1 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1431 67)
    (hints := (join 320
        [0x8d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x9300091000900008f0008e0008e0008e0008d0008d0008e0008e0008d0008d0008d0008d0008d, 0x98]))
        (by decide +kernel)

theorem rowBound6178 : RowSum cellPiece66 5445 5478 0x20fffffffffffffffffffffcbe0ef
    0x2100000000000000000000067977e :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 581 36)
    (hints := (join 320
        [0x1b0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a,
        0x210001f0001d0001c0001c0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b, 0x26]))
        (by decide +kernel)

theorem rowBound6179 : RowSum cellPiece66 5478 5511 0x20fffffffffffffffffffffb94940
    0x2100000000000000000000054ffcf :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1407 66)
    (hints := (join 320
        [0x8d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x93000910008f0008e0008e0008e0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d, 0x98]))
        (by decide +kernel)

theorem rowBound6180 : RowSum cellPiece66 5511 5544 0x20fffffffffffffffffffffcc29b4
    0x2100000000000000000000067e043 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 582 36)
    (hints := (join 320
        [0x1b0001b0001b0001b0001b0001b0001b0001b0001b0001a0001a0001a0001a0001a0001a0001a,
        0x210001f0001d0001c0001c0001c0001c0001b0001b0001b0001b0001b0001b0001b0001b0001b, 0x26]))
        (by decide +kernel)

theorem rowBound6181 : RowSum cellPiece66 5544 5577 0x20fffffffffffffffffffffb9f71c
    0x2100000000000000000000055adab :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1406 66)
    (hints := (join 320
        [0x8d0008d0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c,
        0x93000900008f0008e0008e0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d, 0x98]))
        (by decide +kernel)

theorem rowBound6182 : RowSum cellPiece66 5577 5610 0x20fffffffffffffffffffffcc7175
    0x21000000000000000000000682804 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 582 36)
    (hints := (join 320
        [0x1b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b,
        0x220001f0001e0001d0001c0001c0001c0001c0001c0001c0001c0001b0001b0001b0001b0001b, 0x26]))
        (by decide +kernel)

theorem rowBound6183 : RowSum cellPiece66 5610 5643 0x20fffffffffffffffffffffbaacf7
    0x21000000000000000000000566386 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1406 66)
    (hints := (join 320
        [0x8c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c,
        0x92000900008f0008e0008d0008d0008d0008c0008c0008d0008d0008c0008c0008c0008c0008c, 0x97]))
        (by decide +kernel)

theorem rowBound6184 : RowSum cellPiece66 5643 5676 0x20fffffffffffffffffffffccb831
    0x21000000000000000000000686ec0 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 583 36)
    (hints := (join 320
        [0x1c0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b,
        0x22000200001e0001d0001d0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c, 0x27]))
        (by decide +kernel)

theorem rowBound6185 : RowSum cellPiece66 5676 5709 0x20fffffffffffffffffffffbb69a6
    0x21000000000000000000000572035 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1405 66)
    (hints := (join 320
        [0x8c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c,
        0x92000900008e0008d0008d0008d0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c, 0x97]))
        (by decide +kernel)

theorem rowBound6186 : RowSum cellPiece66 5709 5742 0x20fffffffffffffffffffffccfdeb
    0x2100000000000000000000068b47a :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 584 36)
    (hints := (join 320
        [0x1c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001b0001b0001b0001b0001b0001b,
        0x22000200001e0001d0001d0001d0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c, 0x27]))
        (by decide +kernel)

theorem rowBound6187 : RowSum cellPiece66 5742 5775 0x20fffffffffffffffffffffbc2bca
    0x2100000000000000000000057e259 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1405 66)
    (hints := (join 320
        [0x8c0008c0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b,
        0x920008f0008e0008d0008d0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c, 0x96]))
        (by decide +kernel)

theorem rowBound6188 : RowSum cellPiece66 5775 5808 0x20fffffffffffffffffffffcd42a3
    0x2100000000000000000000068f932 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 584 36)
    (hints := (join 320
        [0x1c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c,
        0x23000200001f0001e0001d0001d0001d0001d0001d0001d0001c0001c0001c0001c0001c0001c, 0x27]))
        (by decide +kernel)

theorem rowBound6189 : RowSum cellPiece66 5808 5841 0x20fffffffffffffffffffffbcf1de
    0x2100000000000000000000058a86d :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1404 66)
    (hints := (join 320
        [0x8b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b,
        0x910008f0008e0008d0008c0008c0008c0008b0008b0008b0008b0008b0008b0008b0008b0008b, 0x96]))
        (by decide +kernel)

theorem rowBound6190 : RowSum cellPiece66 5841 5874 0x20fffffffffffffffffffffcd865c
    0x21000000000000000000000693ceb :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 584 36)
    (hints := (join 320
        [0x1d0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c,
        0x23000210001f0001e0001e0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d, 0x28]))
        (by decide +kernel)

theorem rowBound6191 : RowSum cellPiece66 5874 5907 0x20fffffffffffffffffffffbdba3e
    0x210000000000000000000005970cd :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1404 66)
    (hints := (join 320
        [0x8b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008a0008a0008a,
        0x910008f0008d0008c0008c0008c0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b, 0x96]))
        (by decide +kernel)

theorem rowBound6192 : RowSum cellPiece66 5907 5940 0x20fffffffffffffffffffffcdc916
    0x21000000000000000000000697fa5 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 585 36)
    (hints := (join 320
        [0x1d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d,
        0x23000210001f0001e0001e0001e0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d, 0x28]))
        (by decide +kernel)

theorem fileBound282 : RowSum cellPiece66 5280 5940 0x293ffffffffffffffffffffb45fbc7
    0x294000000000000000000007703ef3 :=
  ((((rowBound6173.join rowBound6174).join (rowBound6175.join (rowBound6176.join
      rowBound6177))).join ((rowBound6178.join rowBound6179).join (rowBound6180.join
      (rowBound6181.join rowBound6182)))).join (((rowBound6183.join rowBound6184).join
      (rowBound6185.join (rowBound6186.join rowBound6187))).join ((rowBound6188.join
      rowBound6189).join (rowBound6190.join (rowBound6191.join rowBound6192))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
