/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 21, part 67

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound1482 : RowSum cellPiece21 0 30 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003a00041000390004200039000420003900042000390004200039,
        0x3c0003c0003d0003c0003d0003b0003e0003b0003e0003b0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1483 : RowSum cellPiece21 30 60 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x510004c000520004c000520004c000530004c000530004c000530004c000540004c000540004b,
        0x4e0004e0004e0004d0004f0004d0004f0004d0004f0004d000500004c000500004c])) (by decide +kernel)

theorem rowBound1484 : RowSum cellPiece21 60 90 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003a00041000390004200039000420003900042000390004200039,
        0x3c0003c0003d0003c0003d0003b0003e0003b0003e0003b0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1485 : RowSum cellPiece21 90 120 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4c000460004d000460004d000460004e000460004e000460004f000460004f000460004f00046,
        0x490004800049000480004a000480004a000470004b000470004b000470004c00047])) (by decide +kernel)

theorem rowBound1486 : RowSum cellPiece21 120 150 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003a00041000390004200039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003b0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1487 : RowSum cellPiece21 150 180 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4a000440004a000440004b000440004b000430004c000430004c000430004c000430004c00043,
        0x4600046000470004500047000450004800045000480004500049000440004900044])) (by decide +kernel)

theorem rowBound1488 : RowSum cellPiece21 180 210 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003a00041000390004200039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003b0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1489 : RowSum cellPiece21 210 240 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x48000420004800042000490004200049000420004a000420004a000410004a000410004b00041,
        0x4400044000450004400045000430004600043000460004300047000430004700042])) (by decide +kernel)

theorem rowBound1490 : RowSum cellPiece21 240 270 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003a00041000390004200039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003b0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1491 : RowSum cellPiece21 270 300 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x47000410004700041000480004000048000400004900040000490004000049000400004900040,
        0x4300043000440004200044000420004500042000450004100046000410004600041])) (by decide +kernel)

theorem rowBound1492 : RowSum cellPiece21 300 330 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003a00041000390004200039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003b0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1493 : RowSum cellPiece21 330 360 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x46000400004600040000470003f000470003f000470003f000480003f000480003f000480003f,
        0x4200042000430004100043000410004300041000440004000044000400004500040])) (by decide +kernel)

theorem rowBound1494 : RowSum cellPiece21 360 390 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003a00041000390004200039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003b0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1495 : RowSum cellPiece21 390 420 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x450003f000450003f000460003f000460003e000470003e000470003e000470003e000470003e,
        0x41000410004200041000420004000043000400004300040000440003f000440003f])) (by decide +kernel)

theorem rowBound1496 : RowSum cellPiece21 420 450 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004200039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003b0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1497 : RowSum cellPiece21 450 480 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x440003e000450003e000450003e000460003e000460003e000460003e000470003d000470003d,
        0x41000400004100040000410003f000420003f000420003f000430003f000430003e])) (by decide +kernel)

theorem rowBound1498 : RowSum cellPiece21 480 510 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004200039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003b0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1499 : RowSum cellPiece21 510 540 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x430003e000440003d000440003d000450003d000450003d000460003d000460003d000460003d,
        0x4000040000400003f000410003f000410003f000420003e000420003e000430003e])) (by decide +kernel)

theorem rowBound1500 : RowSum cellPiece21 540 570 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004200039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003b0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1501 : RowSum cellPiece21 570 600 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x430003d000430003d000440003d000440003d000450003c000450003c000450003c000460003c,
        0x3f0003f000400003f000400003e000410003e000410003e000420003d000420003d])) (by decide +kernel)

theorem rowBound1502 : RowSum cellPiece21 600 630 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004200039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003b0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1503 : RowSum cellPiece21 630 660 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x420003d000430003c000430003c000440003c000440003c000450003c000450003c000450003c,
        0x3f0003f0003f0003e000400003e000400003e000410003d000410003d000420003d])) (by decide +kernel)

theorem rowBound1504 : RowSum cellPiece21 660 690 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004200039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1505 : RowSum cellPiece21 690 720 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x420003c000430003c000430003c000440003c000440003c000440003c000450003b000450003b,
        0x3f0003e0003f0003e0003f0003e000400003d000400003d000410003d000410003c])) (by decide +kernel)

theorem rowBound1506 : RowSum cellPiece21 720 750 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004200039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1507 : RowSum cellPiece21 750 780 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x420003c000420003c000430003c000430003b000440003b000440003b000440003b000440003b,
        0x3e0003e0003f0003e0003f0003d000400003d000400003d000410003c000410003c])) (by decide +kernel)

theorem rowBound1508 : RowSum cellPiece21 780 810 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004200039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1509 : RowSum cellPiece21 810 840 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x410003c000420003b000420003b000430003b000430003b000440003b000440003b000440003b,
        0x3e0003e0003e0003d0003f0003d0003f0003d000400003c000400003c000410003c])) (by decide +kernel)

theorem rowBound1510 : RowSum cellPiece21 840 870 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004200039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1511 : RowSum cellPiece21 870 900 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x410003b000420003b000420003b000430003b000430003b000430003b000440003b000440003b,
        0x3e0003d0003e0003d0003f0003d0003f0003c000400003c000400003c000410003c])) (by decide +kernel)

theorem rowBound1512 : RowSum cellPiece21 900 930 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004200039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003e0003b0003e0003a0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1513 : RowSum cellPiece21 930 960 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x410003b000410003b000420003b000420003b000430003a000430003a000430003a000440003a,
        0x3d0003d0003e0003d0003e0003c0003f0003c0003f0003c000400003c000400003b])) (by decide +kernel)

theorem rowBound1514 : RowSum cellPiece21 960 990 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003d0003b0003e0003a0003f0003a0003f0003a])) (by decide +kernel)

theorem rowBound1515 : RowSum cellPiece21 990 1020 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x410003b000410003b000420003b000420003a000430003a000430003a000430003a000430003a,
        0x3d0003d0003e0003d0003e0003c0003f0003c0003f0003c000400003b000400003b])) (by decide +kernel)

theorem rowBound1516 : RowSum cellPiece21 1020 1050 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003d0003b0003e0003a0003e0003a0003f0003a])) (by decide +kernel)

theorem rowBound1517 : RowSum cellPiece21 1050 1080 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x410003b000410003b000420003a000420003a000420003a000430003a000430003a000430003a,
        0x3d0003d0003e0003c0003e0003c0003e0003c0003f0003b0003f0003b000400003b])) (by decide +kernel)

theorem rowBound1518 : RowSum cellPiece21 1080 1110 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003d0003b0003e0003a0003e0003a0003f0003a])) (by decide +kernel)

theorem rowBound1519 : RowSum cellPiece21 1110 1140 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003b000410003a000410003a000420003a000420003a000430003a000430003a000430003a,
        0x3d0003d0003d0003c0003e0003c0003e0003c0003f0003b0003f0003b000400003b])) (by decide +kernel)

theorem rowBound1520 : RowSum cellPiece21 1140 1170 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003d0003b0003e0003a0003e0003a0003f0003a])) (by decide +kernel)

theorem rowBound1521 : RowSum cellPiece21 1170 1200 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000410003a000410003a000420003a000420003a000420003a000430003a000430003a,
        0x3d0003c0003d0003c0003e0003c0003e0003b0003f0003b0003f0003b000400003b])) (by decide +kernel)

theorem rowBound1522 : RowSum cellPiece21 1200 1230 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003d0003b0003e0003a0003e0003a0003f0003a])) (by decide +kernel)

theorem rowBound1523 : RowSum cellPiece21 1230 1260 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000410003a000410003a000420003a000420003a000420003a000430003a000430003a,
        0x3d0003c0003d0003c0003e0003c0003e0003b0003f0003b0003f0003b000400003a])) (by decide +kernel)

theorem rowBound1524 : RowSum cellPiece21 1260 1290 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003d0003b0003e0003a0003e0003a0003f0003a])) (by decide +kernel)

theorem rowBound1525 : RowSum cellPiece21 1290 1320 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000410003a000410003a000420003a000420003a000420003a00043000390004300039,
        0x3d0003c0003d0003c0003d0003b0003e0003b0003e0003b0003f0003b0003f0003a])) (by decide +kernel)

theorem rowBound1526 : RowSum cellPiece21 1320 1350 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003d0003b0003e0003a0003e0003a0003f0003a])) (by decide +kernel)

theorem rowBound1527 : RowSum cellPiece21 1350 1380 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003a000410003a000420003a000420003900042000390004300039,
        0x3c0003c0003d0003c0003d0003b0003e0003b0003e0003b0003f0003b0003f0003a])) (by decide +kernel)

theorem rowBound1528 : RowSum cellPiece21 1380 1410 0x1dfffffffffffffffffffffe4c6e0
    0x1e0000000000000000000001b3921 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 34)
    (hints := (join 320
        [0x400003a000400003a000410003900041000390004100039000420003900042000390004200039,
        0x3c0003c0003d0003b0003d0003b0003d0003b0003e0003a0003e0003a0003f0003a])) (by decide +kernel)

theorem fileBound67 : RowSum cellPiece21 0 1410 0x581ffffffffffffffffffffb008320
    0x582000000000000000000004ff7d0f :=
  (((((rowBound1482.join rowBound1483).join (rowBound1484.join (rowBound1485.join
      rowBound1486))).join ((rowBound1487.join (rowBound1488.join rowBound1489)).join
      (rowBound1490.join (rowBound1491.join rowBound1492)))).join (((rowBound1493.join
      (rowBound1494.join rowBound1495)).join (rowBound1496.join (rowBound1497.join
      rowBound1498))).join ((rowBound1499.join (rowBound1500.join rowBound1501)).join
      (rowBound1502.join (rowBound1503.join rowBound1504))))).join ((((rowBound1505.join
      (rowBound1506.join rowBound1507)).join (rowBound1508.join (rowBound1509.join
      rowBound1510))).join ((rowBound1511.join (rowBound1512.join rowBound1513)).join
      (rowBound1514.join (rowBound1515.join rowBound1516)))).join (((rowBound1517.join
      (rowBound1518.join rowBound1519)).join (rowBound1520.join (rowBound1521.join
      rowBound1522))).join ((rowBound1523.join (rowBound1524.join rowBound1525)).join
      (rowBound1526.join (rowBound1527.join rowBound1528)))))).round (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
