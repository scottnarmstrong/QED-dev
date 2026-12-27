/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 27, part 77

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound1824 : RowSum cellPiece27 0 11 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1825 : RowSum cellPiece27 11 22 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x60000610005f000620005e000640005e000650005d000660005d) (by decide +kernel)

theorem rowBound1826 : RowSum cellPiece27 22 33 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1827 : RowSum cellPiece27 33 44 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x5b0005c0005a0005e000590005f0005900060000590006100058) (by decide +kernel)

theorem rowBound1828 : RowSum cellPiece27 44 55 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1829 : RowSum cellPiece27 55 66 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x590005a000580005b000570005c000560005e000560005f00056) (by decide +kernel)

theorem rowBound1830 : RowSum cellPiece27 66 77 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1831 : RowSum cellPiece27 77 88 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x57000580005600059000550005b000550005c000540005d00054) (by decide +kernel)

theorem rowBound1832 : RowSum cellPiece27 88 99 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1833 : RowSum cellPiece27 99 110 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x560005700055000580005400059000530005b000530005c00053) (by decide +kernel)

theorem rowBound1834 : RowSum cellPiece27 110 121 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 40)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1835 : RowSum cellPiece27 121 132 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x550005600054000570005300058000520005a000520005b00052) (by decide +kernel)

theorem rowBound1836 : RowSum cellPiece27 132 143 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1837 : RowSum cellPiece27 143 154 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x5400055000530005600052000580005100059000510005a00051) (by decide +kernel)

theorem rowBound1838 : RowSum cellPiece27 154 165 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1839 : RowSum cellPiece27 165 176 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x5300054000520005500051000570005100058000500005900050) (by decide +kernel)

theorem rowBound1840 : RowSum cellPiece27 176 187 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1841 : RowSum cellPiece27 187 198 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x520005300051000550005100056000500005800050000580004f) (by decide +kernel)

theorem rowBound1842 : RowSum cellPiece27 198 209 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1843 : RowSum cellPiece27 209 220 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x52000530005100054000500005600050000570004f000580004f) (by decide +kernel)

theorem rowBound1844 : RowSum cellPiece27 220 231 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1845 : RowSum cellPiece27 231 242 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x5100053000500005400050000550004f000570004f000570004e) (by decide +kernel)

theorem rowBound1846 : RowSum cellPiece27 242 253 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1847 : RowSum cellPiece27 253 264 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x510005200050000530004f000550004f000560004e000570004e) (by decide +kernel)

theorem rowBound1848 : RowSum cellPiece27 264 275 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1849 : RowSum cellPiece27 275 286 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x510005200050000530004f000540004e000560004e000570004e) (by decide +kernel)

theorem rowBound1850 : RowSum cellPiece27 286 297 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1851 : RowSum cellPiece27 297 308 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x50000510004f000530004f000540004e000560004e000560004d) (by decide +kernel)

theorem rowBound1852 : RowSum cellPiece27 308 319 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1853 : RowSum cellPiece27 319 330 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x50000510004f000530004e000540004e000550004d000560004d) (by decide +kernel)

theorem rowBound1854 : RowSum cellPiece27 330 341 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1855 : RowSum cellPiece27 341 352 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x50000510004f000520004e000540004e000550004d000560004d) (by decide +kernel)

theorem rowBound1856 : RowSum cellPiece27 352 363 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1857 : RowSum cellPiece27 363 374 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x50000510004f000520004e000530004d000550004d000560004d) (by decide +kernel)

theorem rowBound1858 : RowSum cellPiece27 374 385 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1859 : RowSum cellPiece27 385 396 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000510004f000520004e000530004d000550004d000560004d) (by decide +kernel)

theorem rowBound1860 : RowSum cellPiece27 396 407 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1861 : RowSum cellPiece27 407 418 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000520004e000530004d000540004d000550004c) (by decide +kernel)

theorem rowBound1862 : RowSum cellPiece27 418 429 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1863 : RowSum cellPiece27 429 440 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000520004d000530004d000540004c000550004c) (by decide +kernel)

theorem rowBound1864 : RowSum cellPiece27 440 451 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1865 : RowSum cellPiece27 451 462 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000520004d000530004d000540004c000550004c) (by decide +kernel)

theorem rowBound1866 : RowSum cellPiece27 462 473 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4e000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1867 : RowSum cellPiece27 473 484 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000530004d000540004c000550004c) (by decide +kernel)

theorem rowBound1868 : RowSum cellPiece27 484 495 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4e000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1869 : RowSum cellPiece27 495 506 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000530004d000540004c000550004c) (by decide +kernel)

theorem rowBound1870 : RowSum cellPiece27 506 517 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4e000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1871 : RowSum cellPiece27 517 528 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000530004d000540004c000550004c) (by decide +kernel)

theorem rowBound1872 : RowSum cellPiece27 528 539 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1873 : RowSum cellPiece27 539 550 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000530004c000540004c000550004c) (by decide +kernel)

theorem rowBound1874 : RowSum cellPiece27 550 561 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1875 : RowSum cellPiece27 561 572 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000530004c000540004c000550004c) (by decide +kernel)

theorem rowBound1876 : RowSum cellPiece27 572 583 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1877 : RowSum cellPiece27 583 594 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1878 : RowSum cellPiece27 594 605 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1879 : RowSum cellPiece27 605 616 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem rowBound1880 : RowSum cellPiece27 616 627 0xaffffffffffffffffffffffa02c1
    0xb00000000000000000000005fd40 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x4f000500004e000510004d000520004c000540004c000550004c) (by decide +kernel)

theorem fileBound77 : RowSum cellPiece27 0 627 0x272ffffffffffffffffffffeaa9cf9
    0x273000000000000000000001556340 :=
  (((((rowBound1824.join (rowBound1825.join rowBound1826)).join ((rowBound1827.join
      rowBound1828).join (rowBound1829.join rowBound1830))).join ((rowBound1831.join
      (rowBound1832.join rowBound1833)).join ((rowBound1834.join rowBound1835).join
      (rowBound1836.join rowBound1837)))).join (((rowBound1838.join (rowBound1839.join
      rowBound1840)).join ((rowBound1841.join rowBound1842).join (rowBound1843.join
      rowBound1844))).join ((rowBound1845.join (rowBound1846.join rowBound1847)).join
      ((rowBound1848.join rowBound1849).join (rowBound1850.join rowBound1851))))).join
      ((((rowBound1852.join (rowBound1853.join rowBound1854)).join ((rowBound1855.join
      rowBound1856).join (rowBound1857.join rowBound1858))).join ((rowBound1859.join
      (rowBound1860.join rowBound1861)).join ((rowBound1862.join rowBound1863).join
      (rowBound1864.join rowBound1865)))).join (((rowBound1866.join (rowBound1867.join
      rowBound1868)).join ((rowBound1869.join rowBound1870).join (rowBound1871.join
      rowBound1872))).join (((rowBound1873.join rowBound1874).join (rowBound1875.join
      rowBound1876)).join ((rowBound1877.join rowBound1878).join (rowBound1879.join
      rowBound1880)))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
