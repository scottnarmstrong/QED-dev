/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 34, part 92

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound2254 : RowSum cellPiece34 1085 1120 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x470003b000480003b0004a0003b0004c0003b0004f0003a000530003a000580003a000610003a,
        0x3f0003d000400003d000410003d000420003c000420003c000430003c000440003b000460003b,
        0x3e0003f0003e])) (by decide +kernel)

theorem rowBound2255 : RowSum cellPiece34 1120 1155 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000470003a00049000390004b000390004e00039000510003900056000390006000039,
        0x3e0003c0003f0003c0003f0003b000400003b000410003b000420003a000430003a000440003a,
        0x3d0003e0003d])) (by decide +kernel)

theorem rowBound2256 : RowSum cellPiece34 1155 1190 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x470003b000480003b0004a0003a0004c0003a0004f0003a000520003a000580003a000610003a,
        0x3f0003d000400003d000410003c000410003c000420003c000430003b000440003b000450003b,
        0x3e0003f0003e])) (by decide +kernel)

theorem rowBound2257 : RowSum cellPiece34 1190 1225 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000470003a00049000390004b000390004e00039000510003900056000390006000039,
        0x3e0003c0003f0003c0003f0003b000400003b000410003b000420003a000430003a000440003a,
        0x3d0003e0003d])) (by decide +kernel)

theorem rowBound2258 : RowSum cellPiece34 1225 1260 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x470003b000480003a0004a0003a0004c0003a0004f0003a000520003a000570003a000610003a,
        0x3f0003d000400003d000400003c000410003c000420003c000430003b000440003b000450003b,
        0x3e0003e0003d])) (by decide +kernel)

theorem rowBound2259 : RowSum cellPiece34 1260 1295 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000470003a00049000390004b000390004e00039000510003900056000390006000039,
        0x3e0003c0003f0003c0003f0003b000400003b000410003b000420003a000430003a000440003a,
        0x3d0003e0003c])) (by decide +kernel)

theorem rowBound2260 : RowSum cellPiece34 1295 1330 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000480003a0004a0003a0004c0003a0004f0003a000520003a000570003a000610003a,
        0x3f0003d000400003c000400003c000410003c000420003b000430003b000440003b000450003b,
        0x3e0003e0003d])) (by decide +kernel)

theorem rowBound2261 : RowSum cellPiece34 1330 1365 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000470003a00049000390004b000390004e00039000510003900056000390006000039,
        0x3e0003c0003f0003c0003f0003b000400003b000410003b000420003a000430003a000440003a,
        0x3d0003e0003c])) (by decide +kernel)

theorem rowBound2262 : RowSum cellPiece34 1365 1400 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000480003a0004a0003a0004c0003a0004e0003a000520003a000570003a000610003a,
        0x3f0003d0003f0003c000400003c000410003c000420003b000430003b000440003b000450003b,
        0x3e0003e0003d])) (by decide +kernel)

theorem rowBound2263 : RowSum cellPiece34 1400 1435 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000470003900049000390004b000390004e00039000510003900056000390006000039,
        0x3e0003c0003f0003c0003f0003b000400003b000410003b000420003a000430003a000440003a,
        0x3d0003e0003c])) (by decide +kernel)

theorem rowBound2264 : RowSum cellPiece34 1435 1470 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000480003a000490003a0004c0003a0004e0003a000520003a000570003a000610003a,
        0x3f0003d0003f0003c000400003c000410003b000420003b000430003b000440003b000450003a,
        0x3e0003e0003d])) (by decide +kernel)

theorem rowBound2265 : RowSum cellPiece34 1470 1505 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000470003900049000390004b000390004e00039000510003900056000390006000039,
        0x3e0003c0003f0003c0003f0003b000400003b000410003b000420003a000430003a000440003a,
        0x3d0003e0003c])) (by decide +kernel)

theorem rowBound2266 : RowSum cellPiece34 1505 1540 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000480003a000490003a0004c0003a0004e0003a000520003a00057000390006100039,
        0x3f0003c0003f0003c000400003c000410003b000420003b000420003b000430003b000450003a,
        0x3d0003e0003d])) (by decide +kernel)

theorem rowBound2267 : RowSum cellPiece34 1540 1575 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000470003900049000390004b000390004e00039000510003900056000390006000039,
        0x3e0003c0003f0003c0003f0003b000400003b000410003b000420003a000430003a000440003a,
        0x3d0003e0003c])) (by decide +kernel)

theorem rowBound2268 : RowSum cellPiece34 1575 1610 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000470003a000490003a0004b0003a0004e0003a000520003900057000390006000039,
        0x3e0003c0003f0003c000400003c000410003b000410003b000420003b000430003a000450003a,
        0x3d0003e0003d])) (by decide +kernel)

theorem rowBound2269 : RowSum cellPiece34 1610 1645 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000470003900049000390004b000390004e00039000510003900056000390006000039,
        0x3e0003c0003f0003c0003f0003b000400003b000410003b000420003a000430003a000440003a,
        0x3d0003e0003c])) (by decide +kernel)

theorem rowBound2270 : RowSum cellPiece34 1645 1680 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000470003a000490003a0004b0003a0004e00039000520003900057000390006000039,
        0x3e0003c0003f0003c000400003c000400003b000410003b000420003b000430003a000450003a,
        0x3d0003e0003d])) (by decide +kernel)

theorem rowBound2271 : RowSum cellPiece34 1680 1715 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000470003a00049000390004b000390004e00039000510003900056000390006000039,
        0x3e0003c0003f0003c0003f0003b000400003b000410003b000420003a000430003a000440003a,
        0x3d0003e0003c])) (by decide +kernel)

theorem rowBound2272 : RowSum cellPiece34 1715 1750 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000470003a000490003a0004b000390004e00039000520003900057000390006000039,
        0x3e0003c0003f0003c000400003b000400003b000410003b000420003b000430003a000440003a,
        0x3d0003e0003d])) (by decide +kernel)

theorem rowBound2273 : RowSum cellPiece34 1750 1785 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000470003a00049000390004b000390004e00039000510003900056000390006000039,
        0x3e0003c0003f0003c0003f0003b000400003b000410003b000420003a000430003a000440003a,
        0x3d0003e0003d])) (by decide +kernel)

theorem rowBound2274 : RowSum cellPiece34 1785 1820 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000470003a000490003a0004b000390004e00039000510003900057000390006000039,
        0x3e0003c0003f0003c000400003b000400003b000410003b000420003b000430003a000440003a,
        0x3d0003e0003d])) (by decide +kernel)

theorem rowBound2275 : RowSum cellPiece34 1820 1855 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000470003a00049000390004b000390004e00039000510003900056000390006000039,
        0x3e0003c0003f0003c0003f0003b000400003b000410003b000420003a000430003a000440003a,
        0x3d0003e0003d])) (by decide +kernel)

theorem rowBound2276 : RowSum cellPiece34 1855 1890 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000470003a00049000390004b000390004e00039000510003900057000390006000039,
        0x3e0003c0003f0003c000400003b000400003b000410003b000420003a000430003a000440003a,
        0x3d0003e0003d])) (by decide +kernel)

theorem rowBound2277 : RowSum cellPiece34 1890 1925 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000470003a00049000390004b000390004e00039000510003900057000390006000039,
        0x3e0003c0003f0003c0003f0003b000400003b000410003b000420003a000430003a000440003a,
        0x3d0003e0003d])) (by decide +kernel)

theorem rowBound2278 : RowSum cellPiece34 1925 1960 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000470003a00049000390004b000390004e00039000510003900057000390006000039,
        0x3e0003c0003f0003c000400003b000400003b000410003b000420003a000430003a000440003a,
        0x3d0003e0003d])) (by decide +kernel)

theorem rowBound2279 : RowSum cellPiece34 1960 1995 0x22fffffffffffffffffffffd38935
    0x230000000000000000000002c76cc :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 35)
    (hints := (join 320
        [0x460003a000470003a00049000390004b000390004e00039000510003900057000390006000039,
        0x3e0003c0003f0003c0003f0003b000400003b000410003b000420003a000430003a000440003a,
        0x3d0003e0003d])) (by decide +kernel)

theorem fileBound92 : RowSum cellPiece34 1085 1995 0x38dffffffffffffffffffffb7bef62
    0x38e0000000000000000000048410b8 :=
  ((((rowBound2254.join (rowBound2255.join rowBound2256)).join (rowBound2257.join (rowBound2258.join
      rowBound2259))).join ((rowBound2260.join (rowBound2261.join rowBound2262)).join
      ((rowBound2263.join rowBound2264).join (rowBound2265.join rowBound2266)))).join
      (((rowBound2267.join (rowBound2268.join rowBound2269)).join (rowBound2270.join
      (rowBound2271.join rowBound2272))).join ((rowBound2273.join (rowBound2274.join
      rowBound2275)).join ((rowBound2276.join rowBound2277).join (rowBound2278.join
      rowBound2279))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
