/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 36, part 95

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound2337 : RowSum cellPiece36 0 24 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4b000440004c000440004e000430005000043000530004300056000430005c000420006500042,
        0x4700046000480004500049000450004a00044])) (by decide +kernel)

theorem rowBound2338 : RowSum cellPiece36 24 48 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 40)
    (hints := (join 320
        [0x5c000550005e0005500060000550006200054000640005400068000540006d000540007700054,
        0x580005700059000570005a000560005b00056])) (by decide +kernel)

theorem rowBound2339 : RowSum cellPiece36 48 72 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000440004e000430005000043000530004300056000430005c000420006500042,
        0x4700046000480004500049000450004a00044])) (by decide +kernel)

theorem rowBound2340 : RowSum cellPiece36 72 96 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x570005000059000500005b000500005d0004f000600004f000630004f000680004f000720004f,
        0x5300053000540005200055000510005600051])) (by decide +kernel)

theorem rowBound2341 : RowSum cellPiece36 96 120 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000440004e000430005000043000530004300056000430005c000420006500042,
        0x4700046000480004500049000450004a00044])) (by decide +kernel)

theorem rowBound2342 : RowSum cellPiece36 120 144 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x550004e000560004d000580004d0005a0004d0005d0004d000600004d000660004c0006f0004c,
        0x5100050000520004f000530004f000540004e])) (by decide +kernel)

theorem rowBound2343 : RowSum cellPiece36 144 168 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000440004e000430005000043000530004300056000430005c000420006500042,
        0x4700046000480004500049000450004a00044])) (by decide +kernel)

theorem rowBound2344 : RowSum cellPiece36 168 192 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x530004c000550004c000560004b000590004b0005b0004b0005f0004b000640004b0006d0004b,
        0x4f0004e000500004e000510004d000520004d])) (by decide +kernel)

theorem rowBound2345 : RowSum cellPiece36 192 216 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000440004e000430005000043000530004300056000430005c000420006500042,
        0x4700046000480004500049000450004a00044])) (by decide +kernel)

theorem rowBound2346 : RowSum cellPiece36 216 240 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x520004b000530004a000550004a000570004a0005a0004a0005d0004a00063000490006c00049,
        0x4e0004d0004f0004c000500004c000510004b])) (by decide +kernel)

theorem rowBound2347 : RowSum cellPiece36 240 264 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000440004e000430005000043000530004300056000430005c000420006500042,
        0x4700046000480004500049000450004a00044])) (by decide +kernel)

theorem rowBound2348 : RowSum cellPiece36 264 288 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x510004a00052000490005400049000560004900059000490005c0004800062000480006b00048,
        0x4d0004c0004e0004b0004e0004b000500004a])) (by decide +kernel)

theorem rowBound2349 : RowSum cellPiece36 288 312 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000430005c000420006500042,
        0x4700046000480004500049000450004a00044])) (by decide +kernel)

theorem rowBound2350 : RowSum cellPiece36 312 336 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x500004900051000490005300048000550004800058000480005c0004800061000480006a00047,
        0x4c0004b0004d0004a0004e0004a0004f00049])) (by decide +kernel)

theorem rowBound2351 : RowSum cellPiece36 336 360 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000430005c000420006500042,
        0x4700046000480004500049000450004a00044])) (by decide +kernel)

theorem rowBound2352 : RowSum cellPiece36 360 384 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4f0004800051000480005200048000550004700057000470005b0004700060000470006a00047,
        0x4b0004a0004c0004a0004d000490004e00049])) (by decide +kernel)

theorem rowBound2353 : RowSum cellPiece36 384 408 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000430005c000420006500042,
        0x4700046000480004500049000450004a00044])) (by decide +kernel)

theorem rowBound2354 : RowSum cellPiece36 408 432 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4f0004800050000470005200047000540004700057000460005a000460005f000460006900046,
        0x4a0004a0004b000490004c000490004d00048])) (by decide +kernel)

theorem rowBound2355 : RowSum cellPiece36 432 456 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000430005c000420006500042,
        0x4700046000480004500049000450004a00044])) (by decide +kernel)

theorem rowBound2356 : RowSum cellPiece36 456 480 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4e0004700050000470005100046000530004600056000460005a000460005f000460006800046,
        0x4a000490004b000490004c000480004d00048])) (by decide +kernel)

theorem rowBound2357 : RowSum cellPiece36 480 504 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000430005c000420006500042,
        0x4700046000480004500049000450004a00044])) (by decide +kernel)

theorem rowBound2358 : RowSum cellPiece36 504 528 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4e000470004f0004600051000460005300046000560004500059000450005e000450006800045,
        0x4a000490004a000480004b000480004c00047])) (by decide +kernel)

theorem rowBound2359 : RowSum cellPiece36 528 552 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000430005c000420006500042,
        0x4700046000480004500049000450004a00044])) (by decide +kernel)

theorem rowBound2360 : RowSum cellPiece36 552 576 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4d000460004f0004600051000460005300045000550004500059000450005e000450006800045,
        0x49000480004a000480004b000470004c00047])) (by decide +kernel)

theorem rowBound2361 : RowSum cellPiece36 576 600 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000430005c000420006500042,
        0x4700046000480004500049000450004a00044])) (by decide +kernel)

theorem rowBound2362 : RowSum cellPiece36 600 624 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4d000460004e0004600050000450005200045000550004500058000450005e000440006700044,
        0x49000480004a000470004b000470004c00046])) (by decide +kernel)

theorem rowBound2363 : RowSum cellPiece36 624 648 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000430005c000420006500042,
        0x4700046000480004500049000450004a00044])) (by decide +kernel)

theorem rowBound2364 : RowSum cellPiece36 648 672 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4d000460004e0004500050000450005200045000550004400058000440005d000440006700044,
        0x480004800049000470004a000470004b00046])) (by decide +kernel)

theorem rowBound2365 : RowSum cellPiece36 672 696 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000420005c000420006500042,
        0x4700046000480004500048000450004a00044])) (by decide +kernel)

theorem rowBound2366 : RowSum cellPiece36 696 720 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4c000450004e0004500050000450005200044000540004400058000440005d000440006700044,
        0x480004700049000470004a000460004b00046])) (by decide +kernel)

theorem rowBound2367 : RowSum cellPiece36 720 744 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000420005c000420006500042,
        0x4700046000480004500048000450004a00044])) (by decide +kernel)

theorem rowBound2368 : RowSum cellPiece36 744 768 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4c000450004e000450004f000440005200044000540004400058000440005d000440006600044,
        0x480004700049000470004a000460004b00046])) (by decide +kernel)

theorem rowBound2369 : RowSum cellPiece36 768 792 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000420005c000420006500042,
        0x4700046000480004500048000450004a00044])) (by decide +kernel)

theorem rowBound2370 : RowSum cellPiece36 792 816 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4c000450004d000450004f000440005100044000540004400057000440005d000430006600043,
        0x480004700049000460004a000460004b00045])) (by decide +kernel)

theorem rowBound2371 : RowSum cellPiece36 816 840 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000420005c000420006500042,
        0x4700046000480004500048000450004a00044])) (by decide +kernel)

theorem rowBound2372 : RowSum cellPiece36 840 864 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4c000450004d000440004f000440005100044000540004400057000430005c000430006600043,
        0x4800047000480004600049000460004b00045])) (by decide +kernel)

theorem rowBound2373 : RowSum cellPiece36 864 888 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000420005c000420006500042,
        0x4700046000470004500048000450004a00044])) (by decide +kernel)

theorem rowBound2374 : RowSum cellPiece36 888 912 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4c000450004d000440004f000440005100044000540004300057000430005c000430006600043,
        0x4700047000480004600049000450004a00045])) (by decide +kernel)

theorem rowBound2375 : RowSum cellPiece36 912 936 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000420005b000420006500042,
        0x4700046000470004500048000450004a00044])) (by decide +kernel)

theorem rowBound2376 : RowSum cellPiece36 936 960 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004d000440004f000440005100043000530004300057000430005c000430006600043,
        0x4700047000480004600049000450004a00045])) (by decide +kernel)

theorem rowBound2377 : RowSum cellPiece36 960 984 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000420005b000420006500042,
        0x4700046000470004500048000450004a00044])) (by decide +kernel)

theorem rowBound2378 : RowSum cellPiece36 984 1008 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004d000440004f000440005100043000530004300057000430005c000430006600043,
        0x4700046000480004600049000450004a00045])) (by decide +kernel)

theorem rowBound2379 : RowSum cellPiece36 1008 1032 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000420005b000420006500042,
        0x4700046000470004500048000450004a00044])) (by decide +kernel)

theorem rowBound2380 : RowSum cellPiece36 1032 1056 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004d000440004e000440005100043000530004300057000430005c000430006600043,
        0x4700046000480004600049000450004a00045])) (by decide +kernel)

theorem rowBound2381 : RowSum cellPiece36 1056 1080 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000420005b000420006500042,
        0x4700046000470004500048000450004a00044])) (by decide +kernel)

theorem rowBound2382 : RowSum cellPiece36 1080 1104 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004d000440004e000430005100043000530004300057000430005c000430006500043,
        0x4700046000480004600049000450004a00045])) (by decide +kernel)

theorem rowBound2383 : RowSum cellPiece36 1104 1128 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000420005b000420006500042,
        0x4700046000470004500048000450004a00044])) (by decide +kernel)

theorem rowBound2384 : RowSum cellPiece36 1128 1152 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004d000440004e000430005000043000530004300057000430005c000430006500043,
        0x4700046000480004600049000450004a00044])) (by decide +kernel)

theorem rowBound2385 : RowSum cellPiece36 1152 1176 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000420005b000420006500042,
        0x4700046000470004500048000450004a00044])) (by decide +kernel)

theorem rowBound2386 : RowSum cellPiece36 1176 1200 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004d000440004e000430005000043000530004300057000430005c000430006500043,
        0x4700046000480004500049000450004a00044])) (by decide +kernel)

theorem rowBound2387 : RowSum cellPiece36 1200 1224 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000420005c000420006500042,
        0x4700046000480004500048000450004a00044])) (by decide +kernel)

theorem rowBound2388 : RowSum cellPiece36 1224 1248 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000440004e000430005000043000530004300057000430005c000430006500042,
        0x4700046000480004500049000450004a00044])) (by decide +kernel)

theorem rowBound2389 : RowSum cellPiece36 1248 1272 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000420005c000420006500042,
        0x4700046000480004500048000450004a00044])) (by decide +kernel)

theorem rowBound2390 : RowSum cellPiece36 1272 1296 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000440004e000430005000043000530004300056000430005c000420006500042,
        0x4700046000480004500049000450004a00044])) (by decide +kernel)

theorem rowBound2391 : RowSum cellPiece36 1296 1320 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000420005c000420006500042,
        0x4700046000480004500048000450004a00044])) (by decide +kernel)

theorem rowBound2392 : RowSum cellPiece36 1320 1344 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000430005c000420006500042,
        0x4700046000480004500049000450004a00044])) (by decide +kernel)

theorem rowBound2393 : RowSum cellPiece36 1344 1368 0x17ffffffffffffffffffffff749c3
    0x1800000000000000000000008b63e :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4b000440004c000430004e000430005000043000530004300056000430005c000420006500042,
        0x4700046000480004500049000450004a00044])) (by decide +kernel)

theorem fileBound95 : RowSum cellPiece36 0 1368 0x557ffffffffffffffffffffe0f6c6b
    0x558000000000000000000001f093ce :=
  (((((rowBound2337.join (rowBound2338.join rowBound2339)).join ((rowBound2340.join
      rowBound2341).join (rowBound2342.join rowBound2343))).join ((rowBound2344.join
      (rowBound2345.join rowBound2346)).join ((rowBound2347.join rowBound2348).join
      (rowBound2349.join rowBound2350)))).join (((rowBound2351.join (rowBound2352.join
      rowBound2353)).join ((rowBound2354.join rowBound2355).join (rowBound2356.join
      rowBound2357))).join ((rowBound2358.join (rowBound2359.join rowBound2360)).join
      ((rowBound2361.join rowBound2362).join (rowBound2363.join rowBound2364))))).join
      ((((rowBound2365.join (rowBound2366.join rowBound2367)).join ((rowBound2368.join
      rowBound2369).join (rowBound2370.join rowBound2371))).join ((rowBound2372.join
      (rowBound2373.join rowBound2374)).join ((rowBound2375.join rowBound2376).join
      (rowBound2377.join rowBound2378)))).join (((rowBound2379.join (rowBound2380.join
      rowBound2381)).join ((rowBound2382.join rowBound2383).join (rowBound2384.join
      rowBound2385))).join (((rowBound2386.join rowBound2387).join (rowBound2388.join
      rowBound2389)).join ((rowBound2390.join rowBound2391).join (rowBound2392.join
      rowBound2393)))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
