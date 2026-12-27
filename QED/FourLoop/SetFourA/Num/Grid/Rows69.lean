/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 22, part 69

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound1539 : RowSum cellPiece22 0 26 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1540 : RowSum cellPiece22 26 52 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x500004c000510004c000520004c000520004c000530004c000530004c000530004c000540004b,
        0x4e0004e0004e0004d0004f0004d0004f0004d000500004c])) (by decide +kernel)

theorem rowBound1541 : RowSum cellPiece22 52 78 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1542 : RowSum cellPiece22 78 104 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x4c000470004c000460004d000460004d000460004e000460004e000460004f000460004f00046,
        0x490004800049000480004a000480004a000470004b00047])) (by decide +kernel)

theorem rowBound1543 : RowSum cellPiece22 104 130 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1544 : RowSum cellPiece22 130 156 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x49000440004a000440004a000440004b000430004b000430004c000430004c000430004c00043,
        0x46000460004700045000470004500048000450004800044])) (by decide +kernel)

theorem rowBound1545 : RowSum cellPiece22 156 182 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1546 : RowSum cellPiece22 182 208 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x47000420004800042000490004200049000420004a000420004a000410004a000410004b00041,
        0x45000440004500044000460004300046000430004700043])) (by decide +kernel)

theorem rowBound1547 : RowSum cellPiece22 208 234 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1548 : RowSum cellPiece22 234 260 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x46000410004700041000470004100048000400004800040000490004000049000400004900040,
        0x43000430004400042000440004200045000420004500041])) (by decide +kernel)

theorem rowBound1549 : RowSum cellPiece22 260 286 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1550 : RowSum cellPiece22 286 312 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x450004000046000400004600040000470003f000470003f000480003f000480003f000480003f,
        0x42000420004300041000430004100044000410004400040])) (by decide +kernel)

theorem rowBound1551 : RowSum cellPiece22 312 338 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1552 : RowSum cellPiece22 338 364 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x440003f000450003f000450003f000460003f000460003e000470003e000470003e000470003e,
        0x4100041000420004000042000400004300040000430003f])) (by decide +kernel)

theorem rowBound1553 : RowSum cellPiece22 364 390 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1554 : RowSum cellPiece22 390 416 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x430003e000440003e000450003e000450003e000460003e000460003e000460003d000470003d,
        0x41000400004100040000420003f000420003f000430003f])) (by decide +kernel)

theorem rowBound1555 : RowSum cellPiece22 416 442 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1556 : RowSum cellPiece22 442 468 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x430003e000430003e000440003d000450003d000450003d000460003d000460003d000460003d,
        0x4000040000400003f000410003f000420003e000420003e])) (by decide +kernel)

theorem rowBound1557 : RowSum cellPiece22 468 494 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1558 : RowSum cellPiece22 494 520 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x420003d000430003d000430003d000440003d000450003d000450003c000450003c000460003c,
        0x3f0003f000400003f000410003e000410003e000420003e])) (by decide +kernel)

theorem rowBound1559 : RowSum cellPiece22 520 546 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1560 : RowSum cellPiece22 546 572 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x420003d000420003d000430003c000440003c000440003c000450003c000450003c000450003c,
        0x3f0003f000400003e000400003e000410003d000410003d])) (by decide +kernel)

theorem rowBound1561 : RowSum cellPiece22 572 598 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem fileBound69 : RowSum cellPiece22 0 598 0x255ffffffffffffffffffffa46e1bf
    0x256000000000000000000005b91e58 :=
  ((((rowBound1539.join rowBound1540).join (rowBound1541.join (rowBound1542.join
      rowBound1543))).join ((rowBound1544.join (rowBound1545.join rowBound1546)).join
      (rowBound1547.join (rowBound1548.join rowBound1549)))).join (((rowBound1550.join
      (rowBound1551.join rowBound1552)).join (rowBound1553.join (rowBound1554.join
      rowBound1555))).join ((rowBound1556.join (rowBound1557.join rowBound1558)).join
      (rowBound1559.join (rowBound1560.join rowBound1561))))).round (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
