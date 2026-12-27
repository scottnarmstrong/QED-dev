/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 21, part 68

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound1529 : RowSum cellPiece21 1410 1440 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003a000410003a0004200039000420003900042000390004300039,
        0x3c0003c0003d0003c0003d0003b0003e0003b0003e0003b0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1530 : RowSum cellPiece21 1440 1470 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003d0003b0003e0003a0003e0003a0003f0003a])) (by decide +kernel)

theorem rowBound1531 : RowSum cellPiece21 1470 1500 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003a00041000390004200039000420003900042000390004200039,
        0x3c0003c0003d0003c0003d0003b0003e0003b0003e0003b0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1532 : RowSum cellPiece21 1500 1530 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003d0003b0003e0003a0003e0003a0003f0003a])) (by decide +kernel)

theorem rowBound1533 : RowSum cellPiece21 1530 1560 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003a00041000390004200039000420003900042000390004200039,
        0x3c0003c0003d0003c0003d0003b0003e0003b0003e0003b0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1534 : RowSum cellPiece21 1560 1590 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003d0003b0003e0003a0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1535 : RowSum cellPiece21 1590 1620 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003a00041000390004200039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003b0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1536 : RowSum cellPiece21 1620 1650 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004200039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1537 : RowSum cellPiece21 1650 1680 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004200039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003b0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1538 : RowSum cellPiece21 1680 1710 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004200039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a0003f0003a0003f0003a])) (by decide +kernel)

theorem fileBound68 : RowSum cellPiece21 1410 1710 0x12bffffffffffffffffffffeefc4c0
    0x12c000000000000000000001103b4a :=
  (((rowBound1529.join rowBound1530).join (rowBound1531.join (rowBound1532.join rowBound1533))).join
      ((rowBound1534.join rowBound1535).join (rowBound1536.join (rowBound1537.join
      rowBound1538)))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
