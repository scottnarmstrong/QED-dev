/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 19, part 65

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound1410 : RowSum cellPiece19 1260 1290 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000300003700030000370003000038000300003800030000390003000039000300003900030,
        0x3300032000330003200034000320003400031000350003100035000310003600031])) (by decide +kernel)

theorem rowBound1411 : RowSum cellPiece19 1290 1320 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x37000310003700031000380003100038000300003900030000390003000039000300003900030,
        0x3300033000340003300034000320003500032000350003200036000310003600031])) (by decide +kernel)

theorem rowBound1412 : RowSum cellPiece19 1320 1350 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000300003700030000370003000038000300003800030000390003000039000300003900030,
        0x3300032000330003200034000320003400031000350003100035000310003600031])) (by decide +kernel)

theorem rowBound1413 : RowSum cellPiece19 1350 1380 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x37000310003700031000380003000038000300003900030000390003000039000300003900030,
        0x3300033000340003200034000320003500032000350003200036000310003600031])) (by decide +kernel)

theorem rowBound1414 : RowSum cellPiece19 1380 1410 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000300003700030000370003000038000300003800030000390003000039000300003900030,
        0x3300032000330003200034000320003400031000350003100035000310003600031])) (by decide +kernel)

theorem rowBound1415 : RowSum cellPiece19 1410 1440 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x37000310003700031000380003000038000300003800030000390003000039000300003900030,
        0x3300033000340003200034000320003400032000350003100035000310003600031])) (by decide +kernel)

theorem rowBound1416 : RowSum cellPiece19 1440 1470 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000300003700030000370003000038000300003800030000390003000039000300003900030,
        0x3300032000330003200034000320003400031000350003100035000310003600031])) (by decide +kernel)

theorem rowBound1417 : RowSum cellPiece19 1470 1500 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000310003700030000380003000038000300003800030000390003000039000300003900030,
        0x3300033000330003200034000320003400032000350003100035000310003600031])) (by decide +kernel)

theorem rowBound1418 : RowSum cellPiece19 1500 1530 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000300003700030000370003000038000300003800030000390003000039000300003900030,
        0x3300032000330003200034000320003400031000350003100035000310003600031])) (by decide +kernel)

theorem rowBound1419 : RowSum cellPiece19 1530 1560 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000310003700030000370003000038000300003800030000390003000039000300003900030,
        0x3300033000330003200034000320003400032000350003100035000310003600031])) (by decide +kernel)

theorem rowBound1420 : RowSum cellPiece19 1560 1590 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000300003700030000370003000038000300003800030000390003000039000300003900030,
        0x3300032000330003200034000320003400031000350003100035000310003600031])) (by decide +kernel)

theorem rowBound1421 : RowSum cellPiece19 1590 1620 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000310003700030000370003000038000300003800030000390003000039000300003900030,
        0x3300033000330003200034000320003400032000350003100035000310003600031])) (by decide +kernel)

theorem rowBound1422 : RowSum cellPiece19 1620 1650 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000300003700030000370003000038000300003800030000390003000039000300003900030,
        0x3300032000330003200034000320003400031000350003100035000310003600031])) (by decide +kernel)

theorem rowBound1423 : RowSum cellPiece19 1650 1680 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000310003700030000370003000038000300003800030000390003000039000300003900030,
        0x3300033000330003200034000320003400032000350003100035000310003600031])) (by decide +kernel)

theorem rowBound1424 : RowSum cellPiece19 1680 1710 0x1dfffffffffffffffffffffb67fc4
    0x1e00000000000000000000049803d :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000300003700030000370003000038000300003800030000390003000039000300003900030,
        0x3300033000330003200034000320003400031000350003100035000310003600031])) (by decide +kernel)

theorem fileBound65 : RowSum cellPiece19 1260 1710 0x1c1ffffffffffffffffffffbb17c7c
    0x1c20000000000000000000044e8393 :=
  (((rowBound1410.join (rowBound1411.join rowBound1412)).join ((rowBound1413.join rowBound1414).join
      (rowBound1415.join rowBound1416))).join (((rowBound1417.join rowBound1418).join
      (rowBound1419.join rowBound1420)).join ((rowBound1421.join rowBound1422).join
      (rowBound1423.join rowBound1424)))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
