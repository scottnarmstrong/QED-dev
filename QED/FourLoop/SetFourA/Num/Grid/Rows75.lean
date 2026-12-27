/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 25, part 75

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound1710 : RowSum cellPiece25 0 15 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000430004c00042)
        (by decide +kernel)

theorem rowBound1711 : RowSum cellPiece25 15 30 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x570005800056000580005500059000550005a000540005b000540005c000540005d00054)
        (by decide +kernel)

theorem rowBound1712 : RowSum cellPiece25 30 45 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000430004c00042)
        (by decide +kernel)

theorem rowBound1713 : RowSum cellPiece25 45 60 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x520005300051000540005100055000500005600050000570004f000580004f000580004f)
        (by decide +kernel)

theorem rowBound1714 : RowSum cellPiece25 60 75 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000430004c00042)
        (by decide +kernel)

theorem rowBound1715 : RowSum cellPiece25 75 90 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4f000500004f000510004e000520004d000530004d000540004d000550004d000560004c)
        (by decide +kernel)

theorem rowBound1716 : RowSum cellPiece25 90 105 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000430004c00042)
        (by decide +kernel)

theorem rowBound1717 : RowSum cellPiece25 105 120 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4e0004e0004d0004f0004c000500004c000510004b000520004b000530004b000540004b)
        (by decide +kernel)

theorem rowBound1718 : RowSum cellPiece25 120 135 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000430004c00042)
        (by decide +kernel)

theorem rowBound1719 : RowSum cellPiece25 135 150 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4c0004d0004c0004e0004b0004f0004a000500004a000510004a00052000490005200049)
        (by decide +kernel)

theorem rowBound1720 : RowSum cellPiece25 150 165 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000430004c00042)
        (by decide +kernel)

theorem rowBound1721 : RowSum cellPiece25 165 180 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4b0004c0004b0004d0004a0004e000490004f00049000500004900051000480005100048)
        (by decide +kernel)

theorem rowBound1722 : RowSum cellPiece25 180 195 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000430004c00042)
        (by decide +kernel)

theorem rowBound1723 : RowSum cellPiece25 195 210 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4a0004b0004a0004c000490004d000490004e000480004f0004800050000480005100047)
        (by decide +kernel)

theorem rowBound1724 : RowSum cellPiece25 210 225 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000430004c00042)
        (by decide +kernel)

theorem rowBound1725 : RowSum cellPiece25 225 240 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4a0004a000490004b000480004c000480004d000470004e000470004f000470005000047)
        (by decide +kernel)

theorem rowBound1726 : RowSum cellPiece25 240 255 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000430004c00042)
        (by decide +kernel)

theorem rowBound1727 : RowSum cellPiece25 255 270 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x490004a000480004b000480004c000470004d000470004e000460004f000460004f00046)
        (by decide +kernel)

theorem rowBound1728 : RowSum cellPiece25 270 285 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000430004c00042)
        (by decide +kernel)

theorem rowBound1729 : RowSum cellPiece25 285 300 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4900049000480004a000470004b000470004c000460004d000460004e000460004f00046)
        (by decide +kernel)

theorem rowBound1730 : RowSum cellPiece25 300 315 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000420004c00042)
        (by decide +kernel)

theorem rowBound1731 : RowSum cellPiece25 315 330 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4800049000470004a000470004b000460004c000460004d000460004e000450004e00045)
        (by decide +kernel)

theorem rowBound1732 : RowSum cellPiece25 330 345 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000420004b00042)
        (by decide +kernel)

theorem rowBound1733 : RowSum cellPiece25 345 360 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x48000490004700049000460004a000460004c000450004d000450004d000450004e00045)
        (by decide +kernel)

theorem rowBound1734 : RowSum cellPiece25 360 375 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000420004b00042)
        (by decide +kernel)

theorem rowBound1735 : RowSum cellPiece25 375 390 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x47000480004700049000460004a000450004b000450004c000450004d000450004e00044)
        (by decide +kernel)

theorem rowBound1736 : RowSum cellPiece25 390 405 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000420004b00042)
        (by decide +kernel)

theorem rowBound1737 : RowSum cellPiece25 405 420 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x47000480004600049000460004a000450004b000450004c000440004d000440004d00044)
        (by decide +kernel)

theorem rowBound1738 : RowSum cellPiece25 420 435 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000420004b00042)
        (by decide +kernel)

theorem rowBound1739 : RowSum cellPiece25 435 450 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x47000480004600049000450004a000450004b000450004c000440004c000440004d00044)
        (by decide +kernel)

theorem rowBound1740 : RowSum cellPiece25 450 465 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000420004b00042)
        (by decide +kernel)

theorem rowBound1741 : RowSum cellPiece25 465 480 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x470004700046000480004500049000450004a000440004b000440004c000440004d00044)
        (by decide +kernel)

theorem rowBound1742 : RowSum cellPiece25 480 495 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000420004b00042)
        (by decide +kernel)

theorem rowBound1743 : RowSum cellPiece25 495 510 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x460004700046000480004500049000440004a000440004b000440004c000440004d00043)
        (by decide +kernel)

theorem rowBound1744 : RowSum cellPiece25 510 525 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000420004b00042)
        (by decide +kernel)

theorem rowBound1745 : RowSum cellPiece25 525 540 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x460004700045000480004500049000440004a000440004b000440004c000430004c00043)
        (by decide +kernel)

theorem rowBound1746 : RowSum cellPiece25 540 555 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000440004700044000480004300049000430004a000430004b000420004b00042)
        (by decide +kernel)

theorem rowBound1747 : RowSum cellPiece25 555 570 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x460004700045000480004500049000440004a000440004b000430004c000430004c00043)
        (by decide +kernel)

theorem rowBound1748 : RowSum cellPiece25 570 585 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000440004700044000480004300049000430004a000430004b000420004b00042)
        (by decide +kernel)

theorem rowBound1749 : RowSum cellPiece25 585 600 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x460004700045000480004500049000440004a000440004b000430004c000430004c00043)
        (by decide +kernel)

theorem rowBound1750 : RowSum cellPiece25 600 615 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000440004700044000480004300049000430004a000430004b000420004b00042)
        (by decide +kernel)

theorem rowBound1751 : RowSum cellPiece25 615 630 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x460004700045000480004400049000440004a000430004b000430004b000430004c00043)
        (by decide +kernel)

theorem rowBound1752 : RowSum cellPiece25 630 645 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000440004700044000480004300049000430004a000430004b000420004b00042)
        (by decide +kernel)

theorem rowBound1753 : RowSum cellPiece25 645 660 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4600046000450004700044000480004400049000430004a000430004b000430004c00043)
        (by decide +kernel)

theorem rowBound1754 : RowSum cellPiece25 660 675 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000440004700044000480004300049000430004a000430004b000420004b00042)
        (by decide +kernel)

theorem rowBound1755 : RowSum cellPiece25 675 690 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4600046000450004700044000480004400049000430004a000430004b000430004c00043)
        (by decide +kernel)

theorem rowBound1756 : RowSum cellPiece25 690 705 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000440004700044000480004300049000430004a000430004b000420004b00042)
        (by decide +kernel)

theorem rowBound1757 : RowSum cellPiece25 705 720 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4600046000450004700044000480004400049000430004a000430004b000430004c00043)
        (by decide +kernel)

theorem rowBound1758 : RowSum cellPiece25 720 735 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000440004700044000480004300049000430004a000430004b000420004b00042)
        (by decide +kernel)

theorem rowBound1759 : RowSum cellPiece25 735 750 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004400049000430004a000430004b000430004c00043)
        (by decide +kernel)

theorem rowBound1760 : RowSum cellPiece25 750 765 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000440004700044000480004300049000430004a000430004b000420004b00042)
        (by decide +kernel)

theorem rowBound1761 : RowSum cellPiece25 765 780 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004400049000430004a000430004b000430004c00042)
        (by decide +kernel)

theorem rowBound1762 : RowSum cellPiece25 780 795 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000420004b00042)
        (by decide +kernel)

theorem rowBound1763 : RowSum cellPiece25 795 810 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000430004c00042)
        (by decide +kernel)

theorem rowBound1764 : RowSum cellPiece25 810 825 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000420004b00042)
        (by decide +kernel)

theorem rowBound1765 : RowSum cellPiece25 825 840 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000430004c00042)
        (by decide +kernel)

theorem rowBound1766 : RowSum cellPiece25 840 855 0xeffffffffffffffffffffff7d536
    0xf000000000000000000000082acb :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4500046000450004700044000480004300049000430004a000430004b000420004b00042)
        (by decide +kernel)

theorem fileBound75 : RowSum cellPiece25 0 855 0x356ffffffffffffffffffffe2e7906
    0x357000000000000000000001d18733 :=
  (((((rowBound1710.join (rowBound1711.join rowBound1712)).join ((rowBound1713.join
      rowBound1714).join (rowBound1715.join rowBound1716))).join ((rowBound1717.join
      (rowBound1718.join rowBound1719)).join ((rowBound1720.join rowBound1721).join
      (rowBound1722.join rowBound1723)))).join (((rowBound1724.join (rowBound1725.join
      rowBound1726)).join ((rowBound1727.join rowBound1728).join (rowBound1729.join
      rowBound1730))).join ((rowBound1731.join (rowBound1732.join rowBound1733)).join
      ((rowBound1734.join rowBound1735).join (rowBound1736.join rowBound1737))))).join
      ((((rowBound1738.join (rowBound1739.join rowBound1740)).join ((rowBound1741.join
      rowBound1742).join (rowBound1743.join rowBound1744))).join ((rowBound1745.join
      (rowBound1746.join rowBound1747)).join ((rowBound1748.join rowBound1749).join
      (rowBound1750.join rowBound1751)))).join (((rowBound1752.join (rowBound1753.join
      rowBound1754)).join ((rowBound1755.join rowBound1756).join (rowBound1757.join
      rowBound1758))).join (((rowBound1759.join rowBound1760).join (rowBound1761.join
      rowBound1762)).join ((rowBound1763.join rowBound1764).join (rowBound1765.join
      rowBound1766)))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
