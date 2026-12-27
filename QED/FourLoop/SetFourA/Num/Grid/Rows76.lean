/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 26, part 76

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound1767 : RowSum cellPiece26 0 14 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004e000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1768 : RowSum cellPiece26 14 28 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x6000060000610005f000620005e000640005e000650005d000660005d000660005d)
        (by decide +kernel)

theorem rowBound1769 : RowSum cellPiece26 28 42 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004e000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1770 : RowSum cellPiece26 42 56 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x5c0005b0005d0005a0005e000590005f00059000600005900061000580006100058)
        (by decide +kernel)

theorem rowBound1771 : RowSum cellPiece26 56 70 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004e000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1772 : RowSum cellPiece26 70 84 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x59000580005a000580005b000570005c000560005d000560005e000560005f00056)
        (by decide +kernel)

theorem rowBound1773 : RowSum cellPiece26 84 98 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004e000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1774 : RowSum cellPiece26 98 112 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x5700056000580005600059000550005a000550005b000540005c000540005d00054)
        (by decide +kernel)

theorem rowBound1775 : RowSum cellPiece26 112 126 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004e000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1776 : RowSum cellPiece26 126 140 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x56000550005700054000580005400059000530005a000530005b000530005c00053)
        (by decide +kernel)

theorem rowBound1777 : RowSum cellPiece26 140 154 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004e000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1778 : RowSum cellPiece26 154 168 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x550005400056000530005700053000580005200059000520005a000520005b00052)
        (by decide +kernel)

theorem rowBound1779 : RowSum cellPiece26 168 182 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004e000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1780 : RowSum cellPiece26 182 196 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x5400053000550005300056000520005700051000580005100059000510005a00051)
        (by decide +kernel)

theorem rowBound1781 : RowSum cellPiece26 196 210 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1782 : RowSum cellPiece26 210 224 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x5300053000540005200055000510005600051000580005000059000500005900050)
        (by decide +kernel)

theorem rowBound1783 : RowSum cellPiece26 224 238 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1784 : RowSum cellPiece26 238 252 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x530005200054000510005500051000560005000057000500005800050000590004f)
        (by decide +kernel)

theorem rowBound1785 : RowSum cellPiece26 252 266 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1786 : RowSum cellPiece26 266 280 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x5200051000530005100054000500005500050000560004f000570004f000580004f)
        (by decide +kernel)

theorem rowBound1787 : RowSum cellPiece26 280 294 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1788 : RowSum cellPiece26 294 308 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x520005100053000500005400050000550004f000560004f000570004f000580004e)
        (by decide +kernel)

theorem rowBound1789 : RowSum cellPiece26 308 322 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1790 : RowSum cellPiece26 322 336 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x51000510005200050000530004f000550004f000560004e000570004e000570004e)
        (by decide +kernel)

theorem rowBound1791 : RowSum cellPiece26 336 350 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1792 : RowSum cellPiece26 350 364 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x51000500005200050000530004f000540004e000550004e000560004e000570004e)
        (by decide +kernel)

theorem rowBound1793 : RowSum cellPiece26 364 378 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1794 : RowSum cellPiece26 378 392 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x5100050000520004f000530004f000540004e000550004e000560004e000570004d)
        (by decide +kernel)

theorem rowBound1795 : RowSum cellPiece26 392 406 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1796 : RowSum cellPiece26 406 420 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x5100050000510004f000530004e000540004e000550004e000560004d000560004d)
        (by decide +kernel)

theorem rowBound1797 : RowSum cellPiece26 420 434 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1798 : RowSum cellPiece26 434 448 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x500004f000510004f000520004e000530004e000540004d000550004d000560004d)
        (by decide +kernel)

theorem rowBound1799 : RowSum cellPiece26 448 462 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1800 : RowSum cellPiece26 462 476 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x500004f000510004f000520004e000530004d000540004d000550004d000560004d)
        (by decide +kernel)

theorem rowBound1801 : RowSum cellPiece26 476 490 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1802 : RowSum cellPiece26 490 504 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x500004f000510004e000520004e000530004d000540004d000550004d000560004d)
        (by decide +kernel)

theorem rowBound1803 : RowSum cellPiece26 504 518 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1804 : RowSum cellPiece26 518 532 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x500004f000510004e000520004e000530004d000540004d000550004d000550004c)
        (by decide +kernel)

theorem rowBound1805 : RowSum cellPiece26 532 546 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1806 : RowSum cellPiece26 546 560 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x500004f000510004e000520004d000530004d000540004d000550004c000550004c)
        (by decide +kernel)

theorem rowBound1807 : RowSum cellPiece26 560 574 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1808 : RowSum cellPiece26 574 588 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004f000500004e000510004d000530004d000540004d000550004c000550004c)
        (by decide +kernel)

theorem rowBound1809 : RowSum cellPiece26 588 602 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1810 : RowSum cellPiece26 602 616 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004f000500004e000510004d000520004d000540004c000550004c000550004c)
        (by decide +kernel)

theorem rowBound1811 : RowSum cellPiece26 616 630 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1812 : RowSum cellPiece26 630 644 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004e000510004d000520004d000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1813 : RowSum cellPiece26 644 658 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1814 : RowSum cellPiece26 658 672 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004e000510004d000520004d000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1815 : RowSum cellPiece26 672 686 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1816 : RowSum cellPiece26 686 700 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004e000510004d000520004d000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1817 : RowSum cellPiece26 700 714 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1818 : RowSum cellPiece26 714 728 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004e000510004d000520004d000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1819 : RowSum cellPiece26 728 742 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1820 : RowSum cellPiece26 742 756 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004e000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1821 : RowSum cellPiece26 756 770 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1822 : RowSum cellPiece26 770 784 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem rowBound1823 : RowSum cellPiece26 784 798 0xdffffffffffffffffffffff490f4
    0xe0000000000000000000000b6f0d :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 39)
    (hints := 0x4f0004e000500004d000510004d000520004c000530004c000540004c000550004c)
        (by decide +kernel)

theorem fileBound76 : RowSum cellPiece26 0 798 0x31dffffffffffffffffffffd744654
    0x31e0000000000000000000028bb9e5 :=
  (((((rowBound1767.join (rowBound1768.join rowBound1769)).join ((rowBound1770.join
      rowBound1771).join (rowBound1772.join rowBound1773))).join ((rowBound1774.join
      (rowBound1775.join rowBound1776)).join ((rowBound1777.join rowBound1778).join
      (rowBound1779.join rowBound1780)))).join (((rowBound1781.join (rowBound1782.join
      rowBound1783)).join ((rowBound1784.join rowBound1785).join (rowBound1786.join
      rowBound1787))).join ((rowBound1788.join (rowBound1789.join rowBound1790)).join
      ((rowBound1791.join rowBound1792).join (rowBound1793.join rowBound1794))))).join
      ((((rowBound1795.join (rowBound1796.join rowBound1797)).join ((rowBound1798.join
      rowBound1799).join (rowBound1800.join rowBound1801))).join ((rowBound1802.join
      (rowBound1803.join rowBound1804)).join ((rowBound1805.join rowBound1806).join
      (rowBound1807.join rowBound1808)))).join (((rowBound1809.join (rowBound1810.join
      rowBound1811)).join ((rowBound1812.join rowBound1813).join (rowBound1814.join
      rowBound1815))).join (((rowBound1816.join rowBound1817).join (rowBound1818.join
      rowBound1819)).join ((rowBound1820.join rowBound1821).join (rowBound1822.join
      rowBound1823)))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
