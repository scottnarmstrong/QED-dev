/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 22, part 70

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound1562 : RowSum cellPiece22 598 624 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x410003c000420003c000430003c000430003c000440003c000440003c000450003c000450003b,
        0x3f0003e0003f0003e000400003d000400003d000410003d])) (by decide +kernel)

theorem rowBound1563 : RowSum cellPiece22 624 650 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1564 : RowSum cellPiece22 650 676 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x410003c000420003c000420003c000430003b000430003b000440003b000440003b000440003b,
        0x3e0003e0003f0003d0003f0003d000400003d000400003c])) (by decide +kernel)

theorem rowBound1565 : RowSum cellPiece22 676 702 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1566 : RowSum cellPiece22 702 728 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x410003c000410003c000420003b000430003b000430003b000440003b000440003b000440003b,
        0x3e0003e0003e0003d0003f0003d000400003c000400003c])) (by decide +kernel)

theorem rowBound1567 : RowSum cellPiece22 728 754 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1568 : RowSum cellPiece22 754 780 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x400003c000410003b000420003b000420003b000430003b000430003b000440003b000440003b,
        0x3e0003d0003e0003d0003f0003c0003f0003c000400003c])) (by decide +kernel)

theorem rowBound1569 : RowSum cellPiece22 780 806 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1570 : RowSum cellPiece22 806 832 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x400003b000410003b000410003b000420003b000430003b000430003a000430003a000440003a,
        0x3e0003d0003e0003d0003f0003c0003f0003c000400003c])) (by decide +kernel)

theorem rowBound1571 : RowSum cellPiece22 832 858 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1572 : RowSum cellPiece22 858 884 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x400003b000410003b000410003b000420003a000420003a000430003a000430003a000430003a,
        0x3d0003d0003e0003c0003e0003c0003f0003c0003f0003b])) (by decide +kernel)

theorem rowBound1573 : RowSum cellPiece22 884 910 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1574 : RowSum cellPiece22 910 936 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x400003b000400003b000410003a000420003a000420003a000430003a000430003a000430003a,
        0x3d0003d0003e0003c0003e0003c0003f0003c0003f0003b])) (by decide +kernel)

theorem rowBound1575 : RowSum cellPiece22 936 962 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1576 : RowSum cellPiece22 962 988 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x400003b000400003b000410003a000420003a000420003a000420003a000430003a000430003a,
        0x3d0003d0003d0003c0003e0003c0003f0003b0003f0003b])) (by decide +kernel)

theorem rowBound1577 : RowSum cellPiece22 988 1014 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1578 : RowSum cellPiece22 1014 1040 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x400003b000400003a000410003a000410003a000420003a000420003a000430003a000430003a,
        0x3d0003c0003d0003c0003e0003c0003e0003b0003f0003b])) (by decide +kernel)

theorem rowBound1579 : RowSum cellPiece22 1040 1066 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1580 : RowSum cellPiece22 1066 1092 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003b000400003a000410003a000410003a000420003a000420003a000430003a000430003a,
        0x3d0003c0003d0003c0003e0003b0003e0003b0003f0003b])) (by decide +kernel)

theorem rowBound1581 : RowSum cellPiece22 1092 1118 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1582 : RowSum cellPiece22 1118 1144 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000410003a000410003a000420003a000420003a00042000390004300039,
        0x3d0003c0003d0003c0003e0003b0003e0003b0003f0003b])) (by decide +kernel)

theorem rowBound1583 : RowSum cellPiece22 1144 1170 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000400003a00041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a])) (by decide +kernel)

theorem rowBound1584 : RowSum cellPiece22 1170 1196 0x19fffffffffffffffffffffc04c99
    0x1a0000000000000000000003fb368 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003a000400003a000410003a000410003a000420003a000420003900042000390004300039,
        0x3d0003c0003d0003c0003e0003b0003e0003b0003f0003b])) (by decide +kernel)

theorem fileBound70 : RowSum cellPiece22 598 1196 0x255ffffffffffffffffffffa46e1bf
    0x256000000000000000000005b91e58 :=
  ((((rowBound1562.join rowBound1563).join (rowBound1564.join (rowBound1565.join
      rowBound1566))).join ((rowBound1567.join (rowBound1568.join rowBound1569)).join
      (rowBound1570.join (rowBound1571.join rowBound1572)))).join (((rowBound1573.join
      (rowBound1574.join rowBound1575)).join (rowBound1576.join (rowBound1577.join
      rowBound1578))).join ((rowBound1579.join (rowBound1580.join rowBound1581)).join
      (rowBound1582.join (rowBound1583.join rowBound1584))))).round (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
