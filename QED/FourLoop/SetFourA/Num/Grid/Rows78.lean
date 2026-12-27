/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 28, part 78

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound1881 : RowSum cellPiece28 0 6 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005e00055) (by decide +kernel)

theorem rowBound1882 : RowSum cellPiece28 6 12 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x6a000680006d000670006f00066) (by decide +kernel)

theorem rowBound1883 : RowSum cellPiece28 12 18 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005e00055) (by decide +kernel)

theorem rowBound1884 : RowSum cellPiece28 18 24 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x650006400068000620006a00062) (by decide +kernel)

theorem rowBound1885 : RowSum cellPiece28 24 30 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005e00055) (by decide +kernel)

theorem rowBound1886 : RowSum cellPiece28 30 36 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x63000610006500060000680005f) (by decide +kernel)

theorem rowBound1887 : RowSum cellPiece28 36 42 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005e00055) (by decide +kernel)

theorem rowBound1888 : RowSum cellPiece28 42 48 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x610005f000640005e000660005d) (by decide +kernel)

theorem rowBound1889 : RowSum cellPiece28 48 54 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005e00055) (by decide +kernel)

theorem rowBound1890 : RowSum cellPiece28 54 60 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x600005e000620005d000640005c) (by decide +kernel)

theorem rowBound1891 : RowSum cellPiece28 60 66 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005e00055) (by decide +kernel)

theorem rowBound1892 : RowSum cellPiece28 66 72 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5f0005d000610005c000630005b) (by decide +kernel)

theorem rowBound1893 : RowSum cellPiece28 72 78 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005e00055) (by decide +kernel)

theorem rowBound1894 : RowSum cellPiece28 78 84 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5e0005c000600005b000630005a) (by decide +kernel)

theorem rowBound1895 : RowSum cellPiece28 84 90 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005e00055) (by decide +kernel)

theorem rowBound1896 : RowSum cellPiece28 90 96 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5d0005b000600005a0006200059) (by decide +kernel)

theorem rowBound1897 : RowSum cellPiece28 96 102 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005d00055) (by decide +kernel)

theorem rowBound1898 : RowSum cellPiece28 102 108 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x5d0005b0005f0005a0006100059) (by decide +kernel)

theorem rowBound1899 : RowSum cellPiece28 108 114 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005d00055) (by decide +kernel)

theorem rowBound1900 : RowSum cellPiece28 114 120 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x5c0005a0005e000590006100058) (by decide +kernel)

theorem rowBound1901 : RowSum cellPiece28 120 126 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005d00055) (by decide +kernel)

theorem rowBound1902 : RowSum cellPiece28 126 132 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x5c0005a0005e000590006000058) (by decide +kernel)

theorem rowBound1903 : RowSum cellPiece28 132 138 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005d00055) (by decide +kernel)

theorem rowBound1904 : RowSum cellPiece28 138 144 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x5b000590005e000580006000057) (by decide +kernel)

theorem rowBound1905 : RowSum cellPiece28 144 150 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005d00055) (by decide +kernel)

theorem rowBound1906 : RowSum cellPiece28 150 156 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x5b000590005d000580006000057) (by decide +kernel)

theorem rowBound1907 : RowSum cellPiece28 156 162 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005d00055) (by decide +kernel)

theorem rowBound1908 : RowSum cellPiece28 162 168 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x5b000590005d000580005f00057) (by decide +kernel)

theorem rowBound1909 : RowSum cellPiece28 168 174 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005d00055) (by decide +kernel)

theorem rowBound1910 : RowSum cellPiece28 174 180 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x5a000590005d000570005f00057) (by decide +kernel)

theorem rowBound1911 : RowSum cellPiece28 180 186 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005d00055) (by decide +kernel)

theorem rowBound1912 : RowSum cellPiece28 186 192 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x5a000580005c000570005f00056) (by decide +kernel)

theorem rowBound1913 : RowSum cellPiece28 192 198 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005d00055) (by decide +kernel)

theorem rowBound1914 : RowSum cellPiece28 198 204 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x5a000580005c000570005f00056) (by decide +kernel)

theorem rowBound1915 : RowSum cellPiece28 204 210 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005d00055) (by decide +kernel)

theorem rowBound1916 : RowSum cellPiece28 210 216 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x5a000580005c000570005e00056) (by decide +kernel)

theorem rowBound1917 : RowSum cellPiece28 216 222 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005d00055) (by decide +kernel)

theorem rowBound1918 : RowSum cellPiece28 222 228 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x5a000580005c000560005e00056) (by decide +kernel)

theorem rowBound1919 : RowSum cellPiece28 228 234 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005d00055) (by decide +kernel)

theorem rowBound1920 : RowSum cellPiece28 234 240 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000580005c000560005e00056) (by decide +kernel)

theorem rowBound1921 : RowSum cellPiece28 240 246 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005d00055) (by decide +kernel)

theorem rowBound1922 : RowSum cellPiece28 246 252 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005c000560005e00056) (by decide +kernel)

theorem rowBound1923 : RowSum cellPiece28 252 258 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005d00055) (by decide +kernel)

theorem rowBound1924 : RowSum cellPiece28 258 264 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005c000560005e00055) (by decide +kernel)

theorem rowBound1925 : RowSum cellPiece28 264 270 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005d00055) (by decide +kernel)

theorem rowBound1926 : RowSum cellPiece28 270 276 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005c000560005e00055) (by decide +kernel)

theorem rowBound1927 : RowSum cellPiece28 276 282 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005d00055) (by decide +kernel)

theorem rowBound1928 : RowSum cellPiece28 282 288 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005e00055) (by decide +kernel)

theorem rowBound1929 : RowSum cellPiece28 288 294 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005d00055) (by decide +kernel)

theorem rowBound1930 : RowSum cellPiece28 294 300 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005e00055) (by decide +kernel)

theorem rowBound1931 : RowSum cellPiece28 300 306 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005d00055) (by decide +kernel)

theorem rowBound1932 : RowSum cellPiece28 306 312 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005e00055) (by decide +kernel)

theorem rowBound1933 : RowSum cellPiece28 312 318 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005d00055) (by decide +kernel)

theorem rowBound1934 : RowSum cellPiece28 318 324 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005e00055) (by decide +kernel)

theorem rowBound1935 : RowSum cellPiece28 324 330 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005d00055) (by decide +kernel)

theorem rowBound1936 : RowSum cellPiece28 330 336 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005d00055) (by decide +kernel)

theorem rowBound1937 : RowSum cellPiece28 336 342 0x5fffffffffffffffffffffff7492
    0x6000000000000000000000008b6f :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x59000570005b000560005d00055) (by decide +kernel)

theorem fileBound78 : RowSum cellPiece28 0 342 0x155fffffffffffffffffffffe0f482
    0x1560000000000000000000001f0bb7 :=
  (((((rowBound1881.join (rowBound1882.join rowBound1883)).join ((rowBound1884.join
      rowBound1885).join (rowBound1886.join rowBound1887))).join ((rowBound1888.join
      (rowBound1889.join rowBound1890)).join ((rowBound1891.join rowBound1892).join
      (rowBound1893.join rowBound1894)))).join (((rowBound1895.join (rowBound1896.join
      rowBound1897)).join ((rowBound1898.join rowBound1899).join (rowBound1900.join
      rowBound1901))).join ((rowBound1902.join (rowBound1903.join rowBound1904)).join
      ((rowBound1905.join rowBound1906).join (rowBound1907.join rowBound1908))))).join
      ((((rowBound1909.join (rowBound1910.join rowBound1911)).join ((rowBound1912.join
      rowBound1913).join (rowBound1914.join rowBound1915))).join ((rowBound1916.join
      (rowBound1917.join rowBound1918)).join ((rowBound1919.join rowBound1920).join
      (rowBound1921.join rowBound1922)))).join (((rowBound1923.join (rowBound1924.join
      rowBound1925)).join ((rowBound1926.join rowBound1927).join (rowBound1928.join
      rowBound1929))).join (((rowBound1930.join rowBound1931).join (rowBound1932.join
      rowBound1933)).join ((rowBound1934.join rowBound1935).join (rowBound1936.join
      rowBound1937)))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
