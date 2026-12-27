/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 67, part 296

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6437 : RowSum cellPiece67 544 576 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1671 76)
    (hints := (join 320
        [0xb2000b2000b2000b2000b2000b2000b2000b1000b1000b1000b1000b1000b1000b1000b1000b1,
        0xbd000b8000b6000b4000b3000b3000b3000b2000b2000b2000b2000b2000b2000b2000b2000b2]))
        (by decide +kernel)

theorem rowBound6438 : RowSum cellPiece67 576 608 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1588 73)
    (hints := (join 320
        [0xa9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9,
        0xb4000af000ad000ab000aa000aa000aa000a9000a9000a9000a9000a9000a9000a9000a9000a9]))
        (by decide +kernel)

theorem rowBound6439 : RowSum cellPiece67 608 640 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1670 76)
    (hints := (join 320
        [0xb1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1,
        0xbc000b7000b5000b3000b2000b2000b2000b1000b1000b1000b1000b1000b1000b1000b1000b1]))
        (by decide +kernel)

theorem rowBound6440 : RowSum cellPiece67 640 672 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1588 73)
    (hints := (join 320
        [0xa9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9,
        0xb4000af000ad000ab000aa000aa000aa000a9000a9000a9000a9000a9000a9000a9000a9000a9]))
        (by decide +kernel)

theorem rowBound6441 : RowSum cellPiece67 672 704 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1670 76)
    (hints := (join 320
        [0xb0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0,
        0xbb000b6000b4000b2000b2000b1000b1000b1000b0000b0000b0000b0000b0000b0000b0000b0]))
        (by decide +kernel)

theorem rowBound6442 : RowSum cellPiece67 704 736 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1588 73)
    (hints := (join 320
        [0xa9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9,
        0xb4000af000ad000ab000ab000aa000aa000aa000a9000a9000a9000a9000a9000a9000a9000a9]))
        (by decide +kernel)

theorem rowBound6443 : RowSum cellPiece67 736 768 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1668 76)
    (hints := (join 320
        [0xaf000af000af000af000af000af000af000af000af000af000af000af000af000af000af000af,
        0xba000b5000b3000b2000b1000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000af]))
        (by decide +kernel)

theorem rowBound6444 : RowSum cellPiece67 768 800 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1588 73)
    (hints := (join 320
        [0xa9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9,
        0xb4000af000ad000ac000ab000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000a9]))
        (by decide +kernel)

theorem rowBound6445 : RowSum cellPiece67 800 832 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1667 76)
    (hints := (join 320
        [0xaf000af000af000af000af000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae,
        0xba000b5000b3000b1000b0000b0000af000af000af000af000af000af000af000af000af000af]))
        (by decide +kernel)

theorem rowBound6446 : RowSum cellPiece67 832 864 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1589 73)
    (hints := (join 320
        [0xaa000aa000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9,
        0xb4000b0000ad000ac000ab000ab000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa]))
        (by decide +kernel)

theorem rowBound6447 : RowSum cellPiece67 864 896 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1667 76)
    (hints := (join 320
        [0xae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae,
        0xb9000b4000b2000b0000b0000af000af000af000ae000ae000ae000ae000ae000ae000ae000ae]))
        (by decide +kernel)

theorem rowBound6448 : RowSum cellPiece67 896 928 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1589 73)
    (hints := (join 320
        [0xaa000aa000aa000aa000aa000aa000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9,
        0xb5000b0000ae000ac000ab000ab000ab000aa000aa000aa000aa000aa000aa000aa000aa000aa]))
        (by decide +kernel)

theorem rowBound6449 : RowSum cellPiece67 928 960 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1666 76)
    (hints := (join 320
        [0xae000ae000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad,
        0xb8000b4000b1000b0000af000af000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae]))
        (by decide +kernel)

theorem rowBound6450 : RowSum cellPiece67 960 992 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1589 73)
    (hints := (join 320
        [0xaa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa,
        0xb5000b0000ae000ac000ab000ab000ab000aa000aa000aa000aa000aa000aa000aa000aa000aa]))
        (by decide +kernel)

theorem rowBound6451 : RowSum cellPiece67 992 1024 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants272_valid (E := rowFormat 464 970 1641 75)
    (hints := (join 320
        [0xad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad,
        0xb8000b3000b1000af000ae000ae000ae000ae000ad000ad000ad000ad000ad000ad000ad000ad]))
        (by decide +kernel)

theorem rowBound6452 : RowSum cellPiece67 1024 1056 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1589 73)
    (hints := (join 320
        [0xaa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa,
        0xb5000b0000ae000ad000ac000ab000ab000ab000aa000aa000ab000aa000aa000aa000aa000aa]))
        (by decide +kernel)

theorem rowBound6453 : RowSum cellPiece67 1056 1088 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1593 73)
    (hints := (join 320
        [0xad000ad000ad000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac,
        0xb7000b3000b0000af000ae000ae000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad]))
        (by decide +kernel)

theorem fileBound296 : RowSum cellPiece67 544 1088 0x21fffffffffffffffffffffafc8be3
    0x22000000000000000000000503742e :=
  ((((rowBound6437.join rowBound6438).join (rowBound6439.join rowBound6440)).join
      ((rowBound6441.join rowBound6442).join (rowBound6443.join rowBound6444))).join
      (((rowBound6445.join rowBound6446).join (rowBound6447.join rowBound6448)).join
      ((rowBound6449.join rowBound6450).join (rowBound6451.join (rowBound6452.join
      rowBound6453))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
