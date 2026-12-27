/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 65, part 271

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound5971 : RowSum cellPiece65 0 33 0x20fffffffffffffffffffffb224cd
    0x210000000000000000000004ddb5c :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1474 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa10009f0009e0009d0009c0009c0009c0009c0009c0009c0009c0009c0009b0009b0009b0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound5972 : RowSum cellPiece65 33 66 0x20fffffffffffffffffffffb224b9
    0x210000000000000000000004ddb48 :=
  rowCheck_sound constants256_valid (E := rowFormat 464 970 1659 74)
    (hints := (join 320
        [0xba000ba000ba000ba000ba000ba000ba000ba000ba000ba000ba000ba000ba000ba000ba000ba,
        0xc0000be000bd000bc000bb000bb000bb000ba000ba000ba000ba000ba000ba000ba000ba000ba, 0xc5]))
        (by decide +kernel)

theorem rowBound5973 : RowSum cellPiece65 66 99 0x20fffffffffffffffffffffb224e7
    0x210000000000000000000004ddb76 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1474 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa10009f0009e0009d0009c0009c0009c0009c0009c0009c0009c0009c0009c0009b0009b0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound5974 : RowSum cellPiece65 99 132 0x20fffffffffffffffffffffb224b9
    0x210000000000000000000004ddb48 :=
  rowCheck_sound constants256_valid (E := rowFormat 456 954 1625 73)
    (hints := (join 320
        [0xb3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3,
        0xb9000b7000b5000b4000b4000b4000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3, 0xbe]))
        (by decide +kernel)

theorem rowBound5975 : RowSum cellPiece65 132 165 0x20fffffffffffffffffffffb22501
    0x210000000000000000000004ddb90 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1474 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa10009f0009e0009d0009c0009c0009c0009c0009c0009c0009c0009c0009c0009b0009b0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound5976 : RowSum cellPiece65 165 198 0x20fffffffffffffffffffffb224b9
    0x210000000000000000000004ddb48 :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1596 72)
    (hints := (join 320
        [0xaf000af000af000af000af000af000af000af000af000af000af000af000af000af000af000af,
        0xb5000b3000b1000b1000b0000b0000b0000af000af000af000af000af000af000af000af000af, 0xba]))
        (by decide +kernel)

theorem rowBound5977 : RowSum cellPiece65 198 231 0x20fffffffffffffffffffffb22519
    0x210000000000000000000004ddba8 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1474 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa20009f0009e0009d0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009b0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound5978 : RowSum cellPiece65 231 264 0x20fffffffffffffffffffffb224b9
    0x210000000000000000000004ddb48 :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1592 72)
    (hints := (join 320
        [0xac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac,
        0xb3000b0000af000ae000ae000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ac, 0xb7]))
        (by decide +kernel)

theorem rowBound5979 : RowSum cellPiece65 264 297 0x20fffffffffffffffffffffb2252f
    0x210000000000000000000004ddbbe :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1474 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa20009f0009e0009d0009d0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound5980 : RowSum cellPiece65 297 330 0x20fffffffffffffffffffffb224b9
    0x210000000000000000000004ddb48 :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1590 72)
    (hints := (join 320
        [0xaa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa,
        0xb1000ae000ad000ac000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000aa, 0xb5]))
        (by decide +kernel)

theorem rowBound5981 : RowSum cellPiece65 330 363 0x20fffffffffffffffffffffb22543
    0x210000000000000000000004ddbd2 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1474 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa20009f0009e0009d0009d0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c, 0xa6]))
        (by decide +kernel)

theorem rowBound5982 : RowSum cellPiece65 363 396 0x20fffffffffffffffffffffb224b9
    0x210000000000000000000004ddb48 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1564 71)
    (hints := (join 320
        [0xa9000a9000a9000a9000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xaf000ad000ab000aa000aa000aa000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9, 0xb4]))
        (by decide +kernel)

theorem rowBound5983 : RowSum cellPiece65 396 429 0x20fffffffffffffffffffffb22555
    0x210000000000000000000004ddbe4 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1474 68)
    (hints := (join 320
        [0x9c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa20009f0009e0009d0009d0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c, 0xa6]))
        (by decide +kernel)

theorem rowBound5984 : RowSum cellPiece65 429 462 0x20fffffffffffffffffffffb224b9
    0x210000000000000000000004ddb48 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1562 71)
    (hints := (join 320
        [0xa7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7,
        0xae000ab000aa000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a7, 0xb2]))
        (by decide +kernel)

theorem rowBound5985 : RowSum cellPiece65 462 495 0x20fffffffffffffffffffffb22564
    0x210000000000000000000004ddbf3 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1522 70)
    (hints := (join 320
        [0x9c0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa2000a00009e0009d0009d0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c, 0xa7]))
        (by decide +kernel)

theorem rowBound5986 : RowSum cellPiece65 495 528 0x20fffffffffffffffffffffb224ba
    0x210000000000000000000004ddb49 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1560 71)
    (hints := (join 320
        [0xa6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6,
        0xac000aa000a9000a8000a7000a7000a7000a6000a6000a6000a6000a6000a6000a6000a6000a6, 0xb1]))
        (by decide +kernel)

theorem rowBound5987 : RowSum cellPiece65 528 561 0x20fffffffffffffffffffffb2256f
    0x210000000000000000000004ddbfe :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1522 70)
    (hints := (join 320
        [0x9c0009c0009c0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa2000a00009e0009d0009d0009d0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c, 0xa7]))
        (by decide +kernel)

theorem fileBound271 : RowSum cellPiece65 0 561 0x230ffffffffffffffffffffad47431
    0x2310000000000000000000052b93b0 :=
  ((((rowBound5971.join rowBound5972).join (rowBound5973.join rowBound5974)).join
      ((rowBound5975.join rowBound5976).join (rowBound5977.join rowBound5978))).join
      (((rowBound5979.join rowBound5980).join (rowBound5981.join rowBound5982)).join
      ((rowBound5983.join rowBound5984).join (rowBound5985.join (rowBound5986.join
      rowBound5987))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
