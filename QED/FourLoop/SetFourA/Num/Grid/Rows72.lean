/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 23, part 72

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound1596 : RowSum cellPiece23 0 18 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a000400003a000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1597 : RowSum cellPiece23 18 36 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := (join 320
        [0x4e0004d0004f0004d000500004c000510004c000520004c000530004c000530004c000540004c,
        0x4e0004d])) (by decide +kernel)

theorem rowBound1598 : RowSum cellPiece23 36 54 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a000400003a000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1599 : RowSum cellPiece23 54 72 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x4a000480004a000470004b000470004c000460004d000460004e000460004e000460004f00046,
        0x4900048])) (by decide +kernel)

theorem rowBound1600 : RowSum cellPiece23 72 90 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a000400003a000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1601 : RowSum cellPiece23 90 108 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x4700045000480004500049000440004a000440004a000440004b000430004c000430004c00043,
        0x4600046])) (by decide +kernel)

theorem rowBound1602 : RowSum cellPiece23 108 126 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a000400003a000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1603 : RowSum cellPiece23 126 144 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x450004300046000430004700042000480004200049000420004a000420004a000410004b00041,
        0x4500044])) (by decide +kernel)

theorem rowBound1604 : RowSum cellPiece23 144 162 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a000400003a000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1605 : RowSum cellPiece23 162 180 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x44000420004500042000460004100047000410004700041000480004000049000400004900040,
        0x4300043])) (by decide +kernel)

theorem rowBound1606 : RowSum cellPiece23 180 198 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a000400003a000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1607 : RowSum cellPiece23 198 216 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x4300041000440004100045000400004600040000460003f000470003f000480003f000480003f,
        0x4200042])) (by decide +kernel)

theorem rowBound1608 : RowSum cellPiece23 216 234 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a000400003a000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1609 : RowSum cellPiece23 234 252 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x42000400004300040000440003f000450003f000460003f000460003e000470003e000470003e,
        0x4100041])) (by decide +kernel)

theorem rowBound1610 : RowSum cellPiece23 252 270 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a000400003a000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1611 : RowSum cellPiece23 270 288 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x410003f000420003f000430003f000440003e000450003e000460003e000460003e000470003d,
        0x4100040])) (by decide +kernel)

theorem rowBound1612 : RowSum cellPiece23 288 306 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a000400003a000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1613 : RowSum cellPiece23 306 324 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x410003f000420003e000420003e000430003e000440003d000450003d000460003d000460003d,
        0x400003f])) (by decide +kernel)

theorem rowBound1614 : RowSum cellPiece23 324 342 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a000400003a000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1615 : RowSum cellPiece23 342 360 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x400003e000410003e000420003d000430003d000440003d000440003d000450003c000450003c,
        0x400003f])) (by decide +kernel)

theorem rowBound1616 : RowSum cellPiece23 360 378 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a000400003a000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1617 : RowSum cellPiece23 378 396 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x400003e000410003d000410003d000420003d000430003c000440003c000450003c000450003c,
        0x3f0003e])) (by decide +kernel)

theorem rowBound1618 : RowSum cellPiece23 396 414 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a000400003a000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1619 : RowSum cellPiece23 414 432 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003e000400003d000410003d000420003c000430003c000440003c000440003c000450003b,
        0x3f0003e])) (by decide +kernel)

theorem rowBound1620 : RowSum cellPiece23 432 450 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a000400003a000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1621 : RowSum cellPiece23 450 468 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003d000400003d000410003c000420003c000420003c000430003b000440003b000440003b,
        0x3e0003e])) (by decide +kernel)

theorem rowBound1622 : RowSum cellPiece23 468 486 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a000400003a000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1623 : RowSum cellPiece23 486 504 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003d000400003c000400003c000410003c000420003b000430003b000440003b000440003b,
        0x3e0003d])) (by decide +kernel)

theorem rowBound1624 : RowSum cellPiece23 504 522 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a0004000039000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1625 : RowSum cellPiece23 522 540 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3f0003d0003f0003c000400003c000410003b000420003b000430003b000430003b000440003b,
        0x3e0003d])) (by decide +kernel)

theorem rowBound1626 : RowSum cellPiece23 540 558 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a0004000039000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1627 : RowSum cellPiece23 558 576 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3e0003c0003f0003c000400003b000410003b000420003b000420003b000430003a000440003a,
        0x3e0003d])) (by decide +kernel)

theorem rowBound1628 : RowSum cellPiece23 576 594 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a0004000039000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1629 : RowSum cellPiece23 594 612 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3e0003c0003f0003c000400003b000410003b000410003b000420003a000430003a000430003a,
        0x3d0003d])) (by decide +kernel)

theorem rowBound1630 : RowSum cellPiece23 612 630 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a0004000039000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1631 : RowSum cellPiece23 630 648 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3e0003c0003f0003b000400003b000400003b000410003a000420003a000430003a000430003a,
        0x3d0003d])) (by decide +kernel)

theorem rowBound1632 : RowSum cellPiece23 648 666 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a0004000039000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1633 : RowSum cellPiece23 666 684 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3e0003c0003f0003b0003f0003b000400003b000410003a000420003a000430003a000430003a,
        0x3d0003c])) (by decide +kernel)

theorem rowBound1634 : RowSum cellPiece23 684 702 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a0003f0003a0004000039000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1635 : RowSum cellPiece23 702 720 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3e0003c0003e0003b0003f0003b000400003a000410003a000420003a000420003a000430003a,
        0x3d0003c])) (by decide +kernel)

theorem rowBound1636 : RowSum cellPiece23 720 738 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a0003f0003a0004000039000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1637 : RowSum cellPiece23 738 756 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3e0003c0003e0003b0003f0003b000400003a000410003a000420003a000420003a000430003a,
        0x3d0003c])) (by decide +kernel)

theorem rowBound1638 : RowSum cellPiece23 756 774 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a0003f0003a0004000039000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1639 : RowSum cellPiece23 774 792 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003b000400003a000410003a000420003a000420003a0004300039,
        0x3d0003c])) (by decide +kernel)

theorem rowBound1640 : RowSum cellPiece23 792 810 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a0003f0003a0004000039000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1641 : RowSum cellPiece23 810 828 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a000410003a000420003a00042000390004300039,
        0x3d0003c])) (by decide +kernel)

theorem rowBound1642 : RowSum cellPiece23 828 846 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a0003f0003a0004000039000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1643 : RowSum cellPiece23 846 864 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a000410003a000410003a00042000390004200039,
        0x3d0003c])) (by decide +kernel)

theorem rowBound1644 : RowSum cellPiece23 864 882 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a0003f0003a0004000039000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1645 : RowSum cellPiece23 882 900 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a000410003a000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1646 : RowSum cellPiece23 900 918 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a0004000039000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1647 : RowSum cellPiece23 918 936 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a000410003a000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1648 : RowSum cellPiece23 936 954 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a0004000039000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1649 : RowSum cellPiece23 954 972 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a000400003a000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1650 : RowSum cellPiece23 972 990 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a0004000039000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1651 : RowSum cellPiece23 990 1008 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a000400003a000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem rowBound1652 : RowSum cellPiece23 1008 1026 0x11ffffffffffffffffffffff6330e
    0x1200000000000000000000009ccf3 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x3d0003b0003e0003b0003f0003a000400003a000400003a000410003900042000390004200039,
        0x3c0003c])) (by decide +kernel)

theorem fileBound72 : RowSum cellPiece23 0 1026 0x401ffffffffffffffffffffdd15e1e
    0x4020000000000000000000022ea21b :=
  (((((rowBound1596.join (rowBound1597.join rowBound1598)).join ((rowBound1599.join
      rowBound1600).join (rowBound1601.join rowBound1602))).join ((rowBound1603.join
      (rowBound1604.join rowBound1605)).join ((rowBound1606.join rowBound1607).join
      (rowBound1608.join rowBound1609)))).join (((rowBound1610.join (rowBound1611.join
      rowBound1612)).join ((rowBound1613.join rowBound1614).join (rowBound1615.join
      rowBound1616))).join ((rowBound1617.join (rowBound1618.join rowBound1619)).join
      ((rowBound1620.join rowBound1621).join (rowBound1622.join rowBound1623))))).join
      ((((rowBound1624.join (rowBound1625.join rowBound1626)).join ((rowBound1627.join
      rowBound1628).join (rowBound1629.join rowBound1630))).join ((rowBound1631.join
      (rowBound1632.join rowBound1633)).join ((rowBound1634.join rowBound1635).join
      (rowBound1636.join rowBound1637)))).join (((rowBound1638.join (rowBound1639.join
      rowBound1640)).join ((rowBound1641.join rowBound1642).join (rowBound1643.join
      rowBound1644))).join (((rowBound1645.join rowBound1646).join (rowBound1647.join
      rowBound1648)).join ((rowBound1649.join rowBound1650).join (rowBound1651.join
      rowBound1652)))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
