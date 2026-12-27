/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 19, part 63

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound1368 : RowSum cellPiece19 0 30 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000310003700030000370003000038000300003800030000390003000039000300003900030,
        0x3300033000330003200034000320003400032000350003100035000310003600031])) (by decide +kernel)

theorem rowBound1369 : RowSum cellPiece19 30 60 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x49000450004a000450004a000450004b000450004b000450004b000450004b000450004b00045,
        0x4700047000470004600048000460004800046000480004600049000450004900045])) (by decide +kernel)

theorem rowBound1370 : RowSum cellPiece19 60 90 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000310003700030000370003000038000300003800030000390003000039000300003900030,
        0x3300033000330003200034000320003400032000350003100035000310003600031])) (by decide +kernel)

theorem rowBound1371 : RowSum cellPiece19 90 120 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x430003e000430003e000440003e000440003e000450003d000450003d000450003d000460003d,
        0x400003f000400003f000400003f000410003f000410003e000420003e000420003e])) (by decide +kernel)

theorem rowBound1372 : RowSum cellPiece19 120 150 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000310003700030000370003000038000300003800030000390003000039000300003900030,
        0x3300033000330003200034000320003400032000350003100035000310003600031])) (by decide +kernel)

theorem rowBound1373 : RowSum cellPiece19 150 180 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x400003b000410003a000410003a000420003a000420003a000430003a000430003a000430003a,
        0x3d0003d0003d0003c0003e0003c0003e0003c0003f0003b0003f0003b000400003b])) (by decide +kernel)

theorem rowBound1374 : RowSum cellPiece19 180 210 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000310003700030000370003000038000300003800030000390003000039000300003900030,
        0x3300033000330003200034000320003400032000350003100035000310003600031])) (by decide +kernel)

theorem rowBound1375 : RowSum cellPiece19 210 240 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x3f000390003f00039000400003800040000380004100038000410003800041000380004100038,
        0x3b0003b0003c0003a0003c0003a0003d0003a0003d0003a0003e000390003e00039])) (by decide +kernel)

theorem rowBound1376 : RowSum cellPiece19 240 270 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000310003700030000370003000038000300003800030000390003000039000300003900030,
        0x3300033000330003200034000320003400032000350003100035000310003600031])) (by decide +kernel)

theorem rowBound1377 : RowSum cellPiece19 270 300 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x3d000370003e000370003e000370003f000370003f00037000400003700040000370004000037,
        0x3a0003a0003a000390003b000390003b000380003c000380003c000380003d00038])) (by decide +kernel)

theorem rowBound1378 : RowSum cellPiece19 300 330 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000310003700030000370003000038000300003800030000390003000039000300003900030,
        0x3300033000330003200034000320003400032000350003100035000310003600031])) (by decide +kernel)

theorem rowBound1379 : RowSum cellPiece19 330 360 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x3c000360003d000360003d000360003e000360003e000360003f000360003f000360003f00036,
        0x390003800039000380003a000380003a000370003b000370003b000370003c00037])) (by decide +kernel)

theorem rowBound1380 : RowSum cellPiece19 360 390 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000310003700030000370003000038000300003800030000390003000039000300003900030,
        0x3300033000330003200034000320003400032000350003100035000310003600031])) (by decide +kernel)

theorem rowBound1381 : RowSum cellPiece19 390 420 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x3b000360003c000350003c000350003d000350003d000350003e000350003e000350003e00035,
        0x38000380003800037000390003700039000370003a000360003a000360003b00036])) (by decide +kernel)

theorem rowBound1382 : RowSum cellPiece19 420 450 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000310003700030000370003000038000300003800030000390003000039000300003900030,
        0x3300033000330003200034000320003400032000350003100035000310003600031])) (by decide +kernel)

theorem rowBound1383 : RowSum cellPiece19 450 480 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x3b000350003b000350003c000350003c000340003d000340003d000340003d000340003d00034,
        0x370003700038000370003800036000390003600039000360003a000350003a00035])) (by decide +kernel)

theorem rowBound1384 : RowSum cellPiece19 480 510 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000310003700030000370003000038000300003800030000390003000039000300003900030,
        0x3300033000330003200034000320003400032000350003100035000310003600031])) (by decide +kernel)

theorem rowBound1385 : RowSum cellPiece19 510 540 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x3a000340003b000340003b000340003c000340003c000340003c000340003d000340003d00034,
        0x3700036000370003600038000360003800035000390003500039000350003a00034])) (by decide +kernel)

theorem rowBound1386 : RowSum cellPiece19 540 570 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000310003700030000370003000038000300003800030000390003000039000300003900030,
        0x3300033000330003200034000320003400032000350003100035000310003600031])) (by decide +kernel)

theorem rowBound1387 : RowSum cellPiece19 570 600 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x3a000340003a000340003b000330003b000330003c000330003c000330003c000330003c00033,
        0x3600036000370003500037000350003800035000380003400039000340003900034])) (by decide +kernel)

theorem rowBound1388 : RowSum cellPiece19 600 630 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000310003700030000370003000038000300003800030000390003000039000300003900030,
        0x3300033000330003200034000320003400032000350003100035000310003600031])) (by decide +kernel)

theorem fileBound63 : RowSum cellPiece19 0 630 0x275ffffffffffffffffffff9f87b14
    0x276000000000000000000006078501 :=
  ((((rowBound1368.join rowBound1369).join (rowBound1370.join (rowBound1371.join
      rowBound1372))).join ((rowBound1373.join rowBound1374).join (rowBound1375.join
      (rowBound1376.join rowBound1377)))).join (((rowBound1378.join rowBound1379).join
      (rowBound1380.join (rowBound1381.join rowBound1382))).join ((rowBound1383.join
      (rowBound1384.join rowBound1385)).join (rowBound1386.join (rowBound1387.join
      rowBound1388))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
