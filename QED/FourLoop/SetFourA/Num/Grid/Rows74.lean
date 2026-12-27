/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 24, part 74

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound1684 : RowSum cellPiece24 682 704 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x490004500049000450004a000440004b000440004c000440004c000440004d000440004d00044,
        0x470004600047000460004800045])) (by decide +kernel)

theorem rowBound1685 : RowSum cellPiece24 704 726 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000420004b000420004c00042,
        0x460004500046000440004700044])) (by decide +kernel)

theorem rowBound1686 : RowSum cellPiece24 726 748 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x490004500049000440004a000440004b000440004b000440004c000440004c000430004d00043,
        0x470004600047000460004800045])) (by decide +kernel)

theorem rowBound1687 : RowSum cellPiece24 748 770 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000420004b000420004c00042,
        0x460004500046000440004700044])) (by decide +kernel)

theorem rowBound1688 : RowSum cellPiece24 770 792 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x480004500049000440004a000440004a000440004b000440004c000430004c000430004c00043,
        0x460004600047000450004800045])) (by decide +kernel)

theorem rowBound1689 : RowSum cellPiece24 792 814 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000420004b000420004b00042,
        0x450004500046000440004700044])) (by decide +kernel)

theorem rowBound1690 : RowSum cellPiece24 814 836 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x480004400049000440004a000440004a000440004b000430004c000430004c000430004c00043,
        0x460004600047000450004800045])) (by decide +kernel)

theorem rowBound1691 : RowSum cellPiece24 836 858 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000420004b000420004b00042,
        0x450004500046000440004700044])) (by decide +kernel)

theorem rowBound1692 : RowSum cellPiece24 858 880 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4800044000490004400049000440004a000430004b000430004b000430004c000430004c00043,
        0x460004600047000450004700045])) (by decide +kernel)

theorem rowBound1693 : RowSum cellPiece24 880 902 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000420004b000420004b00042,
        0x450004500046000440004700044])) (by decide +kernel)

theorem rowBound1694 : RowSum cellPiece24 902 924 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4800044000490004400049000440004a000430004b000430004b000430004c000430004c00043,
        0x460004600047000450004700045])) (by decide +kernel)

theorem rowBound1695 : RowSum cellPiece24 924 946 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000420004b000420004b00042,
        0x450004500046000440004700044])) (by decide +kernel)

theorem rowBound1696 : RowSum cellPiece24 946 968 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4800044000490004400049000430004a000430004b000430004b000430004c000430004c00043,
        0x460004500047000450004700044])) (by decide +kernel)

theorem rowBound1697 : RowSum cellPiece24 968 990 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000420004b000420004b00042,
        0x450004500046000440004700044])) (by decide +kernel)

theorem rowBound1698 : RowSum cellPiece24 990 1012 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4800044000480004400049000430004a000430004b000430004b000430004c000430004c00043,
        0x460004500046000450004700044])) (by decide +kernel)

theorem rowBound1699 : RowSum cellPiece24 1012 1034 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000420004b000420004b00042,
        0x450004500046000440004700044])) (by decide +kernel)

theorem rowBound1700 : RowSum cellPiece24 1034 1056 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4800044000480004400049000430004a000430004a000430004b000430004c000430004c00043,
        0x460004500046000450004700044])) (by decide +kernel)

theorem rowBound1701 : RowSum cellPiece24 1056 1078 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000420004b000420004b00042,
        0x450004500046000440004700044])) (by decide +kernel)

theorem rowBound1702 : RowSum cellPiece24 1078 1100 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4800044000480004400049000430004a000430004a000430004b000430004b000430004c00043,
        0x460004500046000450004700044])) (by decide +kernel)

theorem rowBound1703 : RowSum cellPiece24 1100 1122 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000420004b000420004b00042,
        0x450004500046000440004700044])) (by decide +kernel)

theorem rowBound1704 : RowSum cellPiece24 1122 1144 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4800044000480004300049000430004a000430004a000430004b000430004b000430004c00042,
        0x460004500046000450004700044])) (by decide +kernel)

theorem rowBound1705 : RowSum cellPiece24 1144 1166 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000420004b000420004c00042,
        0x460004500046000440004700044])) (by decide +kernel)

theorem rowBound1706 : RowSum cellPiece24 1166 1188 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4800044000480004300049000430004a000430004a000430004b000430004b000420004c00042,
        0x460004500046000450004700044])) (by decide +kernel)

theorem rowBound1707 : RowSum cellPiece24 1188 1210 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000420004b000420004c00042,
        0x460004500046000450004700044])) (by decide +kernel)

theorem rowBound1708 : RowSum cellPiece24 1210 1232 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000430004b000420004c00042,
        0x460004500046000450004700044])) (by decide +kernel)

theorem rowBound1709 : RowSum cellPiece24 1232 1254 0x15fffffffffffffffffffffd215a2
    0x160000000000000000000002dea5f :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := (join 320
        [0x4700044000480004300049000430004a000430004a000430004b000430004b000420004c00042,
        0x460004500046000450004700044])) (by decide +kernel)

theorem fileBound74 : RowSum cellPiece24 682 1254 0x23bffffffffffffffffffffb563274
    0x23c000000000000000000004a9cda6 :=
  ((((rowBound1684.join (rowBound1685.join rowBound1686)).join (rowBound1687.join (rowBound1688.join
      rowBound1689))).join ((rowBound1690.join (rowBound1691.join rowBound1692)).join
      ((rowBound1693.join rowBound1694).join (rowBound1695.join rowBound1696)))).join
      (((rowBound1697.join (rowBound1698.join rowBound1699)).join (rowBound1700.join
      (rowBound1701.join rowBound1702))).join ((rowBound1703.join (rowBound1704.join
      rowBound1705)).join ((rowBound1706.join rowBound1707).join (rowBound1708.join
      rowBound1709))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
