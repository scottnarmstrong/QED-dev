/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 22, part 71

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound1585 : RowSum cellPiece22 1196 1222 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1586 : RowSum cellPiece22 1222 1248 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a000410003a000420003a000420003900042000390004300039,
        0x3c0003c0003d0003c0003d0003b0003e0003b0003f0003b])) (by decide +kernel)

theorem rowBound1587 : RowSum cellPiece22 1248 1274 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1588 : RowSum cellPiece22 1274 1300 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a000410003a0004100039000420003900042000390004200039,
        0x3c0003c0003d0003c0003d0003b0003e0003b0003f0003a])) (by decide +kernel)

theorem rowBound1589 : RowSum cellPiece22 1300 1326 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1590 : RowSum cellPiece22 1326 1352 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a000410003a0004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1591 : RowSum cellPiece22 1352 1378 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1592 : RowSum cellPiece22 1378 1404 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1593 : RowSum cellPiece22 1404 1430 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1594 : RowSum cellPiece22 1430 1456 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1595 : RowSum cellPiece22 1456 1482 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem fileBound71 : RowSum cellPiece22 1196 1482 0x11dffffffffffffffffffffd434a93
    0x11e000000000000000000002bcb578 :=
  (((rowBound1585.join rowBound1586).join (rowBound1587.join (rowBound1588.join rowBound1589))).join
      ((rowBound1590.join (rowBound1591.join rowBound1592)).join (rowBound1593.join
      (rowBound1594.join rowBound1595)))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
