/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 35, part 93

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound2280 : RowSum cellPiece35 0 27 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4c000440004e000430004f000430005200043000540004300058000430005d000420006700042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2281 : RowSum cellPiece35 27 54 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x5e000550005f0005500061000540006300054000660005400069000540006e000540007800054,
        0x58000580005700059000570005a000560005b000560005c00055])) (by decide +kernel)

theorem rowBound2282 : RowSum cellPiece35 54 81 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4c000440004e000430004f000430005200043000540004300058000430005d000420006700042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2283 : RowSum cellPiece35 81 108 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x59000500005a000500005c000500005e0004f000610004f000640004f0006a0004f000730004f,
        0x5300054000520005400052000550005100056000510005700050])) (by decide +kernel)

theorem rowBound2284 : RowSum cellPiece35 108 135 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4c000440004e000430004f000430005200043000540004300058000430005d000420006700042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2285 : RowSum cellPiece35 135 162 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x560004e000580004d000590004d0005c0004d0005e0004d000620004d000670004c000710004c,
        0x500005100050000520004f000530004f000540004e000550004e])) (by decide +kernel)

theorem rowBound2286 : RowSum cellPiece35 162 189 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4c000440004e000430004f000430005200043000540004300058000430005d000420006700042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2287 : RowSum cellPiece35 189 216 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x540004c000560004c000580004b0005a0004b0005c0004b000600004b000650004b0006f0004b,
        0x4f0004f0004e000500004d000510004d000520004d000530004c])) (by decide +kernel)

theorem rowBound2288 : RowSum cellPiece35 216 243 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4c000440004e000430004f000430005200043000540004300058000430005d000420006700042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2289 : RowSum cellPiece35 243 270 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x530004a000550004a000560004a000590004a0005b0004a0005f0004900064000490006d00049,
        0x4d0004e0004d0004f0004c000500004c000510004b000520004b])) (by decide +kernel)

theorem rowBound2290 : RowSum cellPiece35 270 297 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4c000440004e000430004f000430005200043000540004300058000430005d000420006700042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2291 : RowSum cellPiece35 297 324 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x52000490005400049000550004900057000490005a000490005e0004800063000480006c00048,
        0x4c0004d0004c0004e0004b0004f0004b000500004a000510004a])) (by decide +kernel)

theorem rowBound2292 : RowSum cellPiece35 324 351 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4c000440004e000430004f000430005200043000540004300058000430005d000420006700042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2293 : RowSum cellPiece35 351 378 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x510004900053000480005400048000570004800059000480005d0004800062000470006c00047,
        0x4b0004c0004b0004d0004a0004e0004a0004f000490005000049])) (by decide +kernel)

theorem rowBound2294 : RowSum cellPiece35 378 405 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4c000440004e000430004f000430005200043000540004300058000430005d000420006700042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2295 : RowSum cellPiece35 405 432 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x510004800052000480005400047000560004700059000470005c0004700061000470006b00047,
        0x4b0004b0004a0004c0004a0004d000490004e000490004f00048])) (by decide +kernel)

theorem rowBound2296 : RowSum cellPiece35 432 459 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4c000440004e000430004f000430005200043000540004300058000430005d000420006600042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2297 : RowSum cellPiece35 459 486 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x500004700051000470005300047000550004700058000460005c0004600061000460006a00046,
        0x4a0004b000490004c000490004c000480004d000480004f00048])) (by decide +kernel)

theorem rowBound2298 : RowSum cellPiece35 486 513 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4c000440004e000430004f000430005200043000540004300058000430005d000420006600042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2299 : RowSum cellPiece35 513 540 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4f0004700051000460005300046000550004600057000460005b0004600060000460006a00046,
        0x4a0004a000490004b000480004c000480004d000470004e00047])) (by decide +kernel)

theorem rowBound2300 : RowSum cellPiece35 540 567 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4c000440004e000430004f000430005200043000540004300058000420005d000420006600042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2301 : RowSum cellPiece35 567 594 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4f0004600050000460005200046000540004600057000450005b0004500060000450006900045,
        0x490004a000490004b000480004c000470004c000470004e00047])) (by decide +kernel)

theorem rowBound2302 : RowSum cellPiece35 594 621 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4c000440004e000430004f000430005200043000540004300058000420005d000420006600042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2303 : RowSum cellPiece35 621 648 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4f0004600050000460005200045000540004500057000450005a000450005f000450006900045,
        0x4900049000480004a000480004b000470004c000470004d00046])) (by decide +kernel)

theorem rowBound2304 : RowSum cellPiece35 648 675 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4c000440004e000430004f000430005200043000540004300058000420005d000420006600042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2305 : RowSum cellPiece35 675 702 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4e0004600050000450005100045000540004500056000450005a000450005f000440006900044,
        0x4800049000480004a000470004b000470004c000460004d00046])) (by decide +kernel)

theorem rowBound2306 : RowSum cellPiece35 702 729 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4c000430004e000430004f000430005200043000540004300058000420005d000420006600042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2307 : RowSum cellPiece35 729 756 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4e000450004f0004500051000450005300045000560004400059000440005f000440006800044,
        0x4800049000470004a000470004a000460004b000460004d00046])) (by decide +kernel)

theorem rowBound2308 : RowSum cellPiece35 756 783 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4c000430004e000430004f000430005200043000540004300058000420005d000420006600042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2309 : RowSum cellPiece35 783 810 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4e000450004f0004500051000440005300044000560004400059000440005e000440006800044,
        0x48000490004700049000470004a000460004b000460004c00045])) (by decide +kernel)

theorem rowBound2310 : RowSum cellPiece35 810 837 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4c000430004e000430004f000430005100043000540004300058000420005d000420006600042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2311 : RowSum cellPiece35 837 864 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4d000450004f0004400051000440005300044000550004400059000440005e000440006800044,
        0x48000480004700049000460004a000460004b000460004c00045])) (by decide +kernel)

theorem rowBound2312 : RowSum cellPiece35 864 891 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4c000430004e000430004f000430005100043000540004300058000420005d000420006600042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2313 : RowSum cellPiece35 891 918 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4d000450004f0004400050000440005300044000550004400059000440005e000430006800043,
        0x47000480004700049000460004a000460004b000450004c00045])) (by decide +kernel)

theorem rowBound2314 : RowSum cellPiece35 918 945 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4c000430004e000430004f000430005100043000540004300058000420005d000420006600042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2315 : RowSum cellPiece35 945 972 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4d000440004f0004400050000440005200044000550004300059000430005e000430006700043,
        0x47000480004700049000460004a000460004b000450004c00045])) (by decide +kernel)

theorem rowBound2316 : RowSum cellPiece35 972 999 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4c000430004e000430004f000430005100043000540004300058000420005d000420006600042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2317 : RowSum cellPiece35 999 1026 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4d000440004e0004400050000440005200044000550004300058000430005e000430006700043,
        0x470004800046000490004600049000450004a000450004c00045])) (by decide +kernel)

theorem rowBound2318 : RowSum cellPiece35 1026 1053 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 36)
    (hints := (join 320
        [0x4c000430004e000430004f000430005100043000540004300058000420005d000420006600042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2319 : RowSum cellPiece35 1053 1080 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4d000440004e0004400050000440005200043000550004300058000430005d000430006700043,
        0x470004800046000480004600049000450004a000450004b00044])) (by decide +kernel)

theorem rowBound2320 : RowSum cellPiece35 1080 1107 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4c000430004e000430004f000430005100043000540004300058000420005d000420006600042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2321 : RowSum cellPiece35 1107 1134 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4d000440004e0004400050000430005200043000550004300058000430005d000430006700043,
        0x470004800046000480004600049000450004a000450004b00044])) (by decide +kernel)

theorem rowBound2322 : RowSum cellPiece35 1134 1161 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4c000430004e000430004f000430005100043000540004300058000420005d000420006600042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2323 : RowSum cellPiece35 1161 1188 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4d000440004e0004400050000430005200043000550004300058000430005d000430006700043,
        0x470004700046000480004600049000450004a000450004b00044])) (by decide +kernel)

theorem rowBound2324 : RowSum cellPiece35 1188 1215 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4c000430004e000430004f000430005100043000540004300058000420005d000420006600042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2325 : RowSum cellPiece35 1215 1242 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4c000440004e0004400050000430005200043000540004300058000430005d000430006700043,
        0x470004700046000480004500049000450004a000450004b00044])) (by decide +kernel)

theorem rowBound2326 : RowSum cellPiece35 1242 1269 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4c000430004e000430004f000430005100043000540004300058000420005d000420006600042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2327 : RowSum cellPiece35 1269 1296 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4c000440004e0004300050000430005200043000540004300058000430005d000430006700043,
        0x470004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2328 : RowSum cellPiece35 1296 1323 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4c000430004e000430004f000430005100043000540004300058000420005d000420006600042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem fileBound93 : RowSum cellPiece35 0 1323 0x52affffffffffffffffffffb4f7579
    0x52b000000000000000000004b08ab8 :=
  (((((rowBound2280.join (rowBound2281.join rowBound2282)).join (rowBound2283.join
      (rowBound2284.join rowBound2285))).join ((rowBound2286.join (rowBound2287.join
      rowBound2288)).join (rowBound2289.join (rowBound2290.join rowBound2291)))).join
      (((rowBound2292.join (rowBound2293.join rowBound2294)).join (rowBound2295.join
      (rowBound2296.join rowBound2297))).join ((rowBound2298.join (rowBound2299.join
      rowBound2300)).join (rowBound2301.join (rowBound2302.join rowBound2303))))).join
      ((((rowBound2304.join (rowBound2305.join rowBound2306)).join (rowBound2307.join
      (rowBound2308.join rowBound2309))).join ((rowBound2310.join (rowBound2311.join
      rowBound2312)).join (rowBound2313.join (rowBound2314.join rowBound2315)))).join
      (((rowBound2316.join (rowBound2317.join rowBound2318)).join (rowBound2319.join
      (rowBound2320.join rowBound2321))).join ((rowBound2322.join (rowBound2323.join
      rowBound2324)).join ((rowBound2325.join rowBound2326).join (rowBound2327.join
      rowBound2328)))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
