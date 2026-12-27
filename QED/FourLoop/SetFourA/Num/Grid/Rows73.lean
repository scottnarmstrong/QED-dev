/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 24, part 73

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound1653 : RowSum cellPiece24 0 22 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x4800044000480004300049000430004a000430004a000430004b000430004b000420004c00042,
        0x460004500046000450004700044])) (by decide +kernel)

theorem rowBound1654 : RowSum cellPiece24 22 44 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x59000550005a000550005a000540005b000540005c000540005c000540005d000540005d00054,
        0x570005600058000560005800055])) (by decide +kernel)

theorem rowBound1655 : RowSum cellPiece24 44 66 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x4800044000480004300049000430004a000430004a000430004b000430004b000420004c00042,
        0x460004500046000450004700044])) (by decide +kernel)

theorem rowBound1656 : RowSum cellPiece24 66 88 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x540005000055000500005500050000560004f000570004f000570004f000580004f000580004f,
        0x520005200053000510005300051])) (by decide +kernel)

theorem rowBound1657 : RowSum cellPiece24 88 110 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x4800044000480004300049000430004a000430004a000430004b000430004b000420004c00042,
        0x460004500046000450004700044])) (by decide +kernel)

theorem rowBound1658 : RowSum cellPiece24 110 132 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x510004e000520004d000530004d000540004d000540004d000550004d000550004c000560004c,
        0x500004f000500004f000510004e])) (by decide +kernel)

theorem rowBound1659 : RowSum cellPiece24 132 154 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x4800044000480004300049000430004a000430004a000430004b000430004b000420004c00042,
        0x460004500046000450004700044])) (by decide +kernel)

theorem rowBound1660 : RowSum cellPiece24 154 176 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x500004c000500004c000510004b000520004b000530004b000530004b000540004b000540004b,
        0x4e0004d0004e0004d0004f0004c])) (by decide +kernel)

theorem rowBound1661 : RowSum cellPiece24 176 198 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x4800044000480004300049000430004a000430004a000430004b000430004b000420004c00042,
        0x460004500046000450004700044])) (by decide +kernel)

theorem rowBound1662 : RowSum cellPiece24 198 220 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4e0004b0004f0004a000500004a000510004a000510004a000520004900052000490005300049,
        0x4d0004c0004d0004c0004e0004b])) (by decide +kernel)

theorem rowBound1663 : RowSum cellPiece24 220 242 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x4800044000480004300049000430004a000430004a000430004b000430004b000420004c00042,
        0x460004500046000450004700044])) (by decide +kernel)

theorem rowBound1664 : RowSum cellPiece24 242 264 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4d0004a0004e000490004f0004900050000490005000049000510004800051000480005200048,
        0x4c0004b0004c0004a0004d0004a])) (by decide +kernel)

theorem rowBound1665 : RowSum cellPiece24 264 286 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000430004b000420004c00042,
        0x460004500046000450004700044])) (by decide +kernel)

theorem rowBound1666 : RowSum cellPiece24 286 308 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4d000490004d000480004e000480004f000480004f00048000500004800050000480005100047,
        0x4b0004a0004b0004a0004c00049])) (by decide +kernel)

theorem rowBound1667 : RowSum cellPiece24 308 330 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000430004b000420004c00042,
        0x460004500046000450004700044])) (by decide +kernel)

theorem rowBound1668 : RowSum cellPiece24 330 352 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4c000480004d000480004d000470004e000470004f000470004f0004700050000470005000047,
        0x4a000490004b000490004b00048])) (by decide +kernel)

theorem rowBound1669 : RowSum cellPiece24 352 374 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000430004b000420004c00042,
        0x460004500046000450004700044])) (by decide +kernel)

theorem rowBound1670 : RowSum cellPiece24 374 396 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4b000470004c000470004d000470004d000470004e000460004f000460004f000460004f00046,
        0x49000490004a000480004b00048])) (by decide +kernel)

theorem rowBound1671 : RowSum cellPiece24 396 418 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000430004b000420004c00042,
        0x460004500046000450004700044])) (by decide +kernel)

theorem rowBound1672 : RowSum cellPiece24 418 440 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4b000470004b000470004c000460004d000460004e000460004e000460004f000460004f00046,
        0x490004800049000480004a00047])) (by decide +kernel)

theorem rowBound1673 : RowSum cellPiece24 440 462 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000430004b000420004c00042,
        0x460004500046000450004700044])) (by decide +kernel)

theorem rowBound1674 : RowSum cellPiece24 462 484 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4a000470004b000460004c000460004c000460004d000450004e000450004e000450004e00045,
        0x480004800049000470004a00047])) (by decide +kernel)

theorem rowBound1675 : RowSum cellPiece24 484 506 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000430004b000420004c00042,
        0x460004500046000450004700044])) (by decide +kernel)

theorem rowBound1676 : RowSum cellPiece24 506 528 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4a000460004b000460004b000450004c000450004d000450004d000450004e000450004e00045,
        0x480004700049000470004900047])) (by decide +kernel)

theorem rowBound1677 : RowSum cellPiece24 528 550 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000430004b000420004c00042,
        0x460004500046000450004700044])) (by decide +kernel)

theorem rowBound1678 : RowSum cellPiece24 550 572 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4a000460004a000450004b000450004c000450004c000450004d000450004d000440004e00044,
        0x480004700048000470004900046])) (by decide +kernel)

theorem rowBound1679 : RowSum cellPiece24 572 594 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000420004b000420004c00042,
        0x460004500046000450004700044])) (by decide +kernel)

theorem rowBound1680 : RowSum cellPiece24 594 616 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x49000450004a000450004b000450004b000450004c000440004d000440004d000440004d00044,
        0x470004700048000460004900046])) (by decide +kernel)

theorem rowBound1681 : RowSum cellPiece24 616 638 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000420004b000420004c00042,
        0x460004500046000450004700044])) (by decide +kernel)

theorem rowBound1682 : RowSum cellPiece24 638 660 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x49000450004a000450004a000450004b000440004c000440004c000440004d000440004d00044,
        0x470004700048000460004800046])) (by decide +kernel)

theorem rowBound1683 : RowSum cellPiece24 660 682 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000420004b000420004c00042,
        0x460004500046000450004700044])) (by decide +kernel)

theorem fileBound73 : RowSum cellPiece24 0 682 0x2a9ffffffffffffffffffffa709e9e
    0x2aa0000000000000000000058f6181 :=
  ((((rowBound1653.join (rowBound1654.join rowBound1655)).join ((rowBound1656.join
      rowBound1657).join (rowBound1658.join rowBound1659))).join (((rowBound1660.join
      rowBound1661).join (rowBound1662.join rowBound1663)).join ((rowBound1664.join
      rowBound1665).join (rowBound1666.join rowBound1667)))).join ((((rowBound1668.join
      rowBound1669).join (rowBound1670.join rowBound1671)).join ((rowBound1672.join
      rowBound1673).join (rowBound1674.join rowBound1675))).join (((rowBound1676.join
      rowBound1677).join (rowBound1678.join rowBound1679)).join ((rowBound1680.join
      rowBound1681).join (rowBound1682.join rowBound1683))))).round (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
