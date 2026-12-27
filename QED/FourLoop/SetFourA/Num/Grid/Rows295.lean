/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 67, part 295

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6420 : RowSum cellPiece67 0 32 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1563 72)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000ae000ac000ab000aa000a9000a9000a9000a9000a9000a9000a9000a9000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound6421 : RowSum cellPiece67 32 64 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants272_valid (E := rowFormat 488 1018 1747 78)
    (hints := (join 320
        [0xc7000c7000c7000c7000c7000c6000c6000c6000c6000c6000c6000c6000c6000c6000c6000c6,
        0xd2000cd000cb000c9000c8000c8000c7000c7000c7000c7000c7000c7000c7000c7000c7000c7]))
        (by decide +kernel)

theorem rowBound6422 : RowSum cellPiece67 64 96 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1563 72)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000ae000ac000ab000aa000a9000a9000a9000a9000a9000a9000a9000a9000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound6423 : RowSum cellPiece67 96 128 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1714 77)
    (hints := (join 320
        [0xc0000bf000bf000bf000bf000bf000bf000bf000bf000bf000bf000bf000bf000bf000bf000bf,
        0xca000c6000c3000c2000c1000c1000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0]))
        (by decide +kernel)

theorem rowBound6424 : RowSum cellPiece67 128 160 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1563 72)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000ae000ac000ab000aa000a9000a9000a9000a9000a9000a9000a9000a9000a9000a8000a8]))
        (by decide +kernel)

theorem rowBound6425 : RowSum cellPiece67 160 192 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1709 77)
    (hints := (join 320
        [0xbc000bc000bc000bc000bb000bb000bb000bb000bb000bb000bb000bb000bb000bb000bb000bb,
        0xc6000c2000bf000be000bd000bd000bc000bc000bc000bc000bc000bc000bc000bc000bc000bc]))
        (by decide +kernel)

theorem rowBound6426 : RowSum cellPiece67 192 224 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1563 72)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000ae000ac000ab000aa000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a8]))
        (by decide +kernel)

theorem rowBound6427 : RowSum cellPiece67 224 256 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1681 76)
    (hints := (join 320
        [0xb9000b9000b9000b9000b9000b9000b9000b9000b9000b9000b9000b9000b9000b9000b9000b9,
        0xc4000bf000bd000bb000ba000ba000ba000b9000b9000b9000b9000b9000b9000b9000b9000b9]))
        (by decide +kernel)

theorem rowBound6428 : RowSum cellPiece67 256 288 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1563 72)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000ae000ac000ab000aa000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9]))
        (by decide +kernel)

theorem rowBound6429 : RowSum cellPiece67 288 320 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1679 76)
    (hints := (join 320
        [0xb7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7,
        0xc2000bd000bb000b9000b8000b8000b8000b7000b7000b7000b7000b7000b7000b7000b7000b7]))
        (by decide +kernel)

theorem rowBound6430 : RowSum cellPiece67 320 352 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1563 72)
    (hints := (join 320
        [0xa9000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000af000ac000ab000aa000aa000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9]))
        (by decide +kernel)

theorem rowBound6431 : RowSum cellPiece67 352 384 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1676 76)
    (hints := (join 320
        [0xb5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bb000b9000b8000b7000b6000b6000b6000b6000b6000b6000b6000b6000b6000b5000b5]))
        (by decide +kernel)

theorem rowBound6432 : RowSum cellPiece67 384 416 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1563 72)
    (hints := (join 320
        [0xa9000a9000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000af000ac000ab000aa000aa000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9]))
        (by decide +kernel)

theorem rowBound6433 : RowSum cellPiece67 416 448 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1675 76)
    (hints := (join 320
        [0xb4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4,
        0xbf000ba000b8000b6000b5000b5000b5000b4000b4000b4000b4000b4000b4000b4000b4000b4]))
        (by decide +kernel)

theorem rowBound6434 : RowSum cellPiece67 448 480 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1588 73)
    (hints := (join 320
        [0xa9000a9000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000af000ac000ab000aa000aa000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9]))
        (by decide +kernel)

theorem rowBound6435 : RowSum cellPiece67 480 512 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1697 77)
    (hints := (join 320
        [0xb3000b3000b3000b3000b3000b3000b3000b3000b2000b2000b2000b2000b2000b2000b2000b2,
        0xbe000b9000b7000b5000b4000b4000b4000b3000b3000b3000b3000b3000b3000b3000b3000b3]))
        (by decide +kernel)

theorem rowBound6436 : RowSum cellPiece67 512 544 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1587 73)
    (hints := (join 320
        [0xa9000a9000a9000a9000a9000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb4000af000ad000ab000aa000aa000aa000a9000a9000a9000a9000a9000a9000a9000a9000a9]))
        (by decide +kernel)

theorem fileBound295 : RowSum cellPiece67 0 544 0x21fffffffffffffffffffffafc8be3
    0x22000000000000000000000503742e :=
  ((((rowBound6420.join rowBound6421).join (rowBound6422.join rowBound6423)).join
      ((rowBound6424.join rowBound6425).join (rowBound6426.join rowBound6427))).join
      (((rowBound6428.join rowBound6429).join (rowBound6430.join rowBound6431)).join
      ((rowBound6432.join rowBound6433).join (rowBound6434.join (rowBound6435.join
      rowBound6436))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
