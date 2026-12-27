/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 68, part 306

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6620 : RowSum cellPiece68 5120 5152 0x1ffffffffffffffffffffffb48454
    0x200000000000000000000004b82ef :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1521 71)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa6000a10009f0009d0009c0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b]))
        (by decide +kernel)

theorem rowBound6621 : RowSum cellPiece68 5152 5184 0x1ffffffffffffffffffffffb49374
    0x200000000000000000000004b920f :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x1a0001a0001a0001a0001a0001a00019000190001900019000190001900019000190001900019,
        0x25000200001e0001c0001b0001b0001b0001a0001a0001a0001a0001a0001a0001a0001a0001a]))
        (by decide +kernel)

theorem rowBound6622 : RowSum cellPiece68 5184 5216 0x1ffffffffffffffffffffffb484ba
    0x200000000000000000000004b8355 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1521 71)
    (hints := (join 320
        [0x9b0009b0009b0009b0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a,
        0xa5000a10009e0009d0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b]))
        (by decide +kernel)

theorem rowBound6623 : RowSum cellPiece68 5216 5248 0x1ffffffffffffffffffffffb493ad
    0x200000000000000000000004b9248 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x1a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a,
        0x25000200001e0001d0001c0001b0001b0001b0001a0001a0001a0001a0001a0001a0001a0001a]))
        (by decide +kernel)

theorem rowBound6624 : RowSum cellPiece68 5248 5280 0x1ffffffffffffffffffffffb48528
    0x200000000000000000000004b83c3 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1520 71)
    (hints := (join 320
        [0x9a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a,
        0xa5000a00009e0009d0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009a]))
        (by decide +kernel)

theorem rowBound6625 : RowSum cellPiece68 5280 5312 0x1ffffffffffffffffffffffb493e6
    0x200000000000000000000004b9281 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 581 37)
    (hints := (join 320
        [0x1a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a,
        0x25000210001e0001d0001c0001c0001b0001b0001b0001b0001b0001b0001b0001b0001b0001a]))
        (by decide +kernel)

theorem rowBound6626 : RowSum cellPiece68 5312 5344 0x1ffffffffffffffffffffffb4859d
    0x200000000000000000000004b8438 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1520 71)
    (hints := (join 320
        [0x9a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a,
        0xa5000a00009e0009c0009b0009b0009b0009a0009a0009a0009a0009a0009a0009a0009a0009a]))
        (by decide +kernel)

theorem rowBound6627 : RowSum cellPiece68 5344 5376 0x1ffffffffffffffffffffffb4941e
    0x200000000000000000000004b92b9 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 582 37)
    (hints := (join 320
        [0x1b0001b0001b0001b0001b0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a,
        0x26000210001f0001d0001c0001c0001c0001b0001b0001b0001b0001b0001b0001b0001b0001b]))
        (by decide +kernel)

theorem rowBound6628 : RowSum cellPiece68 5376 5408 0x1ffffffffffffffffffffffb4861a
    0x200000000000000000000004b84b5 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1544 72)
    (hints := (join 320
        [0x9a0009a0009a0009a0009a0009900099000990009900099000990009900099000990009900099,
        0xa5000a00009d0009c0009b0009b0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a]))
        (by decide +kernel)

theorem rowBound6629 : RowSum cellPiece68 5408 5440 0x1ffffffffffffffffffffffb49455
    0x200000000000000000000004b92f0 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 582 37)
    (hints := (join 320
        [0x1b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b,
        0x26000210001f0001e0001d0001c0001c0001c0001b0001b0001b0001b0001b0001b0001b0001b]))
        (by decide +kernel)

theorem rowBound6630 : RowSum cellPiece68 5440 5472 0x1ffffffffffffffffffffffb4869d
    0x200000000000000000000004b8538 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1543 72)
    (hints := (join 320
        [0x99000990009900099000990009900099000990009900099000990009900099000990009900099,
        0xa40009f0009d0009c0009b0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a00099]))
        (by decide +kernel)

theorem rowBound6631 : RowSum cellPiece68 5472 5504 0x1ffffffffffffffffffffffb4948b
    0x200000000000000000000004b9326 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 583 37)
    (hints := (join 320
        [0x1b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b,
        0x26000220001f0001e0001d0001d0001c0001c0001c0001c0001c0001c0001c0001c0001c0001b]))
        (by decide +kernel)

theorem rowBound6632 : RowSum cellPiece68 5504 5536 0x1ffffffffffffffffffffffb48727
    0x200000000000000000000004b85c2 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1543 72)
    (hints := (join 320
        [0x99000990009900099000990009900099000990009900099000990009900099000990009900099,
        0xa40009f0009d0009b0009a0009a0009a000990009900099000990009900099000990009900099]))
        (by decide +kernel)

theorem rowBound6633 : RowSum cellPiece68 5536 5568 0x1ffffffffffffffffffffffb494c1
    0x200000000000000000000004b935c :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 583 37)
    (hints := (join 320
        [0x1c0001c0001c0001c0001c0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b,
        0x2700022000200001e0001d0001d0001d0001c0001c0001c0001c0001c0001c0001c0001c0001c]))
        (by decide +kernel)

theorem rowBound6634 : RowSum cellPiece68 5568 5600 0x1ffffffffffffffffffffffb487b5
    0x200000000000000000000004b8650 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1542 72)
    (hints := (join 320
        [0x99000990009900099000990009800098000980009800098000980009800098000980009800098,
        0xa30009f0009c0009b0009a0009a00099000990009900099000990009900099000990009900099]))
        (by decide +kernel)

theorem rowBound6635 : RowSum cellPiece68 5600 5632 0x1ffffffffffffffffffffffb494f5
    0x200000000000000000000004b9390 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 584 37)
    (hints := (join 320
        [0x1c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c,
        0x2700022000200001e0001e0001d0001d0001d0001c0001c0001c0001c0001c0001c0001c0001c]))
        (by decide +kernel)

theorem rowBound6636 : RowSum cellPiece68 5632 5664 0x1ffffffffffffffffffffffb48847
    0x200000000000000000000004b86e2 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1518 71)
    (hints := (join 320
        [0x98000980009800098000980009800098000980009800098000980009800098000980009800098,
        0xa30009e0009c0009b0009a0009900099000990009900099000990009900099000990009800098]))
        (by decide +kernel)

theorem rowBound6637 : RowSum cellPiece68 5664 5696 0x1ffffffffffffffffffffffb4952a
    0x200000000000000000000004b93c5 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 584 37)
    (hints := (join 320
        [0x1c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c,
        0x2700023000200001f0001e0001e0001d0001d0001d0001d0001d0001d0001d0001d0001d0001c]))
        (by decide +kernel)

theorem rowBound6638 : RowSum cellPiece68 5696 5728 0x1ffffffffffffffffffffffb488dd
    0x200000000000000000000004b8778 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1517 71)
    (hints := (join 320
        [0x98000980009800098000980009800098000980009800098000980009800098000980009800098,
        0xa30009e0009c0009a000990009900099000980009800098000980009800098000980009800098]))
        (by decide +kernel)

theorem rowBound6639 : RowSum cellPiece68 5728 5760 0x1ffffffffffffffffffffffb4955d
    0x200000000000000000000004b93f8 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 585 37)
    (hints := (join 320
        [0x1d0001d0001d0001d0001d0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c,
        0x2800023000210001f0001e0001e0001e0001d0001d0001d0001d0001d0001d0001d0001d0001d]))
        (by decide +kernel)

theorem fileBound306 : RowSum cellPiece68 5120 5760 0x27fffffffffffffffffffffa1b0ccc
    0x280000000000000000000005e6f0e8 :=
  ((((rowBound6620.join rowBound6621).join (rowBound6622.join (rowBound6623.join
      rowBound6624))).join ((rowBound6625.join rowBound6626).join (rowBound6627.join
      (rowBound6628.join rowBound6629)))).join (((rowBound6630.join rowBound6631).join
      (rowBound6632.join (rowBound6633.join rowBound6634))).join ((rowBound6635.join
      rowBound6636).join (rowBound6637.join (rowBound6638.join rowBound6639))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
