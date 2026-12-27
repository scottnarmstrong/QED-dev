/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 20, part 66

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound1425 : RowSum cellPiece20 0 22 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003100037000300003800030000380003000039000300003900030,
        0x330003300034000320003400032])) (by decide +kernel)

theorem rowBound1426 : RowSum cellPiece20 22 44 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x4800046000490004500049000450004a000450004a000450004b000450004b000450004b00045,
        0x470004700047000460004800046])) (by decide +kernel)

theorem rowBound1427 : RowSum cellPiece20 44 66 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003100037000300003800030000380003000039000300003900030,
        0x330003300034000320003400032])) (by decide +kernel)

theorem rowBound1428 : RowSum cellPiece20 66 88 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants208_valid (E := rowFormat 240 522 896 38)
    (hints := (join 320
        [0x410003e000420003e000430003e000440003e000440003e000450003d000450003d000460003d,
        0x400003f000400003f000410003f])) (by decide +kernel)

theorem rowBound1429 : RowSum cellPiece20 88 110 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003100037000300003800030000380003000039000300003900030,
        0x330003300034000320003400032])) (by decide +kernel)

theorem rowBound1430 : RowSum cellPiece20 110 132 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x3f0003b000400003b000400003b000410003a000420003a000420003a000430003a000430003a,
        0x3d0003c0003e0003c0003e0003c])) (by decide +kernel)

theorem rowBound1431 : RowSum cellPiece20 132 154 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003100037000300003800030000380003000039000300003900030,
        0x330003300034000320003400032])) (by decide +kernel)

theorem rowBound1432 : RowSum cellPiece20 154 176 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x3d000390003e000390003f000390003f000390004000038000410003800041000380004100038,
        0x3b0003b0003c0003a0003d0003a])) (by decide +kernel)

theorem rowBound1433 : RowSum cellPiece20 176 198 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003100037000300003800030000380003000039000300003900030,
        0x330003300034000320003400032])) (by decide +kernel)

theorem rowBound1434 : RowSum cellPiece20 198 220 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x3c000380003d000380003d000380003e000370003f000370003f0003700040000370004000037,
        0x3a000390003b000390003b00039])) (by decide +kernel)

theorem rowBound1435 : RowSum cellPiece20 220 242 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003100037000300003800030000380003000039000300003900030,
        0x330003200034000320003400032])) (by decide +kernel)

theorem rowBound1436 : RowSum cellPiece20 242 264 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x3b000370003c000370003c000360003d000360003e000360003e000360003f000360003f00036,
        0x39000380003a000380003a00037])) (by decide +kernel)

theorem rowBound1437 : RowSum cellPiece20 264 286 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003100037000300003800030000380003000039000300003900030,
        0x330003200034000320003400032])) (by decide +kernel)

theorem rowBound1438 : RowSum cellPiece20 286 308 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x3a000360003b000360003b000360003c000350003d000350003d000350003e000350003e00035,
        0x380003800039000370003900037])) (by decide +kernel)

theorem rowBound1439 : RowSum cellPiece20 308 330 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003100037000300003800030000380003000039000300003900030,
        0x330003200034000320003400032])) (by decide +kernel)

theorem rowBound1440 : RowSum cellPiece20 330 352 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x39000360003a000350003b000350003b000350003c000340003d000340003d000340003d00034,
        0x370003700038000360003900036])) (by decide +kernel)

theorem rowBound1441 : RowSum cellPiece20 352 374 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003100037000300003800030000380003000039000300003900030,
        0x330003200034000320003400032])) (by decide +kernel)

theorem rowBound1442 : RowSum cellPiece20 374 396 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x390003500039000350003a000340003b000340003b000340003c000340003c000340003d00034,
        0x370003600037000360003800035])) (by decide +kernel)

theorem rowBound1443 : RowSum cellPiece20 396 418 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003100037000300003800030000380003000039000300003900030,
        0x330003200034000320003400032])) (by decide +kernel)

theorem rowBound1444 : RowSum cellPiece20 418 440 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x380003400039000340003a000340003a000340003b000330003c000330003c000330003c00033,
        0x360003600037000350003700035])) (by decide +kernel)

theorem rowBound1445 : RowSum cellPiece20 440 462 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003100037000300003800030000380003000039000300003900030,
        0x330003200034000320003400032])) (by decide +kernel)

theorem rowBound1446 : RowSum cellPiece20 462 484 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x3800034000380003400039000330003a000330003a000330003b000330003c000330003c00033,
        0x360003500036000350003700034])) (by decide +kernel)

theorem rowBound1447 : RowSum cellPiece20 484 506 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003100037000300003800030000380003000039000300003900030,
        0x330003200034000320003400032])) (by decide +kernel)

theorem rowBound1448 : RowSum cellPiece20 506 528 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x37000340003800033000390003300039000330003a000320003b000320003b000320003b00032,
        0x350003500036000340003700034])) (by decide +kernel)

theorem rowBound1449 : RowSum cellPiece20 528 550 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003100037000300003800030000380003000039000300003900030,
        0x330003200034000320003400032])) (by decide +kernel)

theorem rowBound1450 : RowSum cellPiece20 550 572 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x37000330003800033000380003300039000320003a000320003a000320003b000320003b00032,
        0x350003500036000340003600034])) (by decide +kernel)

theorem rowBound1451 : RowSum cellPiece20 572 594 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003000037000300003800030000380003000039000300003900030,
        0x330003200034000320003400032])) (by decide +kernel)

theorem rowBound1452 : RowSum cellPiece20 594 616 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x370003300037000330003800032000390003200039000320003a000320003a000320003b00032,
        0x350003400035000340003600033])) (by decide +kernel)

theorem rowBound1453 : RowSum cellPiece20 616 638 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003000037000300003800030000380003000039000300003900030,
        0x330003200034000320003400031])) (by decide +kernel)

theorem rowBound1454 : RowSum cellPiece20 638 660 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x360003300037000320003800032000390003200039000320003a000310003a000310003a00031,
        0x340003400035000330003600033])) (by decide +kernel)

theorem rowBound1455 : RowSum cellPiece20 660 682 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003000037000300003800030000380003000039000300003900030,
        0x330003200034000320003400031])) (by decide +kernel)

theorem rowBound1456 : RowSum cellPiece20 682 704 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x360003200037000320003800032000380003200039000310003a000310003a000310003a00031,
        0x340003400035000330003500033])) (by decide +kernel)

theorem rowBound1457 : RowSum cellPiece20 704 726 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003000037000300003800030000380003000039000300003900030,
        0x330003200034000320003400031])) (by decide +kernel)

theorem rowBound1458 : RowSum cellPiece20 726 748 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x3600032000370003200037000320003800031000390003100039000310003a000310003a00031,
        0x340003400035000330003500033])) (by decide +kernel)

theorem rowBound1459 : RowSum cellPiece20 748 770 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003000037000300003800030000380003000039000300003900030,
        0x330003200034000320003400031])) (by decide +kernel)

theorem rowBound1460 : RowSum cellPiece20 770 792 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x3600032000360003200037000310003800031000390003100039000310003a000310003a00031,
        0x340003300034000330003500032])) (by decide +kernel)

theorem rowBound1461 : RowSum cellPiece20 792 814 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003000037000300003800030000380003000039000300003900030,
        0x330003200034000320003400031])) (by decide +kernel)

theorem rowBound1462 : RowSum cellPiece20 814 836 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x36000320003600032000370003100038000310003800031000390003100039000310003a00031,
        0x340003300034000330003500032])) (by decide +kernel)

theorem rowBound1463 : RowSum cellPiece20 836 858 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003000037000300003800030000380003000039000300003900030,
        0x330003200034000320003400031])) (by decide +kernel)

theorem rowBound1464 : RowSum cellPiece20 858 880 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000320003600031000370003100038000310003800031000390003100039000300003a00030,
        0x340003300034000330003500032])) (by decide +kernel)

theorem rowBound1465 : RowSum cellPiece20 880 902 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003000037000300003800030000380003000039000300003900030,
        0x330003200033000320003400031])) (by decide +kernel)

theorem rowBound1466 : RowSum cellPiece20 902 924 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000320003600031000370003100037000310003800031000390003000039000300003900030,
        0x330003300034000320003500032])) (by decide +kernel)

theorem rowBound1467 : RowSum cellPiece20 924 946 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003000037000300003800030000380003000039000300003900030,
        0x330003200033000320003400031])) (by decide +kernel)

theorem rowBound1468 : RowSum cellPiece20 946 968 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000320003600031000370003100037000310003800030000390003000039000300003900030,
        0x330003300034000320003500032])) (by decide +kernel)

theorem rowBound1469 : RowSum cellPiece20 968 990 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003000037000300003800030000380003000039000300003900030,
        0x330003200033000320003400031])) (by decide +kernel)

theorem rowBound1470 : RowSum cellPiece20 990 1012 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000370003100037000310003800030000390003000039000300003900030,
        0x330003300034000320003400032])) (by decide +kernel)

theorem rowBound1471 : RowSum cellPiece20 1012 1034 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003000037000300003800030000380003000039000300003900030,
        0x330003200033000320003400031])) (by decide +kernel)

theorem rowBound1472 : RowSum cellPiece20 1034 1056 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000370003100037000300003800030000380003000039000300003900030,
        0x330003300034000320003400032])) (by decide +kernel)

theorem rowBound1473 : RowSum cellPiece20 1056 1078 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003000037000300003800030000380003000039000300003900030,
        0x330003200034000320003400031])) (by decide +kernel)

theorem rowBound1474 : RowSum cellPiece20 1078 1100 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003100037000300003800030000380003000039000300003900030,
        0x330003300034000320003400032])) (by decide +kernel)

theorem rowBound1475 : RowSum cellPiece20 1100 1122 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003000037000300003800030000380003000039000300003900030,
        0x330003200034000320003400031])) (by decide +kernel)

theorem rowBound1476 : RowSum cellPiece20 1122 1144 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003100037000300003800030000380003000039000300003900030,
        0x330003300034000320003400032])) (by decide +kernel)

theorem rowBound1477 : RowSum cellPiece20 1144 1166 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003000037000300003800030000380003000039000300003900030,
        0x330003200034000320003400031])) (by decide +kernel)

theorem rowBound1478 : RowSum cellPiece20 1166 1188 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003100037000300003800030000380003000039000300003900030,
        0x330003300034000320003400032])) (by decide +kernel)

theorem rowBound1479 : RowSum cellPiece20 1188 1210 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003000037000300003800030000380003000039000300003900030,
        0x330003200034000320003400031])) (by decide +kernel)

theorem rowBound1480 : RowSum cellPiece20 1210 1232 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003100037000300003800030000380003000039000300003900030,
        0x330003200034000320003400032])) (by decide +kernel)

theorem rowBound1481 : RowSum cellPiece20 1232 1254 0x15ffffffffffffffffffffff40583
    0x160000000000000000000000bfa7e :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x35000310003600031000360003100037000300003800030000380003000039000300003900030,
        0x330003200034000320003400032])) (by decide +kernel)

theorem fileBound66 : RowSum cellPiece20 0 1254 0x4e5ffffffffffffffffffffd553a2b
    0x4e6000000000000000000002aac60e :=
  (((((rowBound1425.join (rowBound1426.join rowBound1427)).join ((rowBound1428.join
      rowBound1429).join (rowBound1430.join rowBound1431))).join ((rowBound1432.join
      (rowBound1433.join rowBound1434)).join ((rowBound1435.join rowBound1436).join
      (rowBound1437.join rowBound1438)))).join (((rowBound1439.join (rowBound1440.join
      rowBound1441)).join ((rowBound1442.join rowBound1443).join (rowBound1444.join
      rowBound1445))).join ((rowBound1446.join (rowBound1447.join rowBound1448)).join
      ((rowBound1449.join rowBound1450).join (rowBound1451.join rowBound1452))))).join
      ((((rowBound1453.join (rowBound1454.join rowBound1455)).join ((rowBound1456.join
      rowBound1457).join (rowBound1458.join rowBound1459))).join ((rowBound1460.join
      (rowBound1461.join rowBound1462)).join ((rowBound1463.join rowBound1464).join
      (rowBound1465.join rowBound1466)))).join (((rowBound1467.join (rowBound1468.join
      rowBound1469)).join ((rowBound1470.join rowBound1471).join (rowBound1472.join
      rowBound1473))).join (((rowBound1474.join rowBound1475).join (rowBound1476.join
      rowBound1477)).join ((rowBound1478.join rowBound1479).join (rowBound1480.join
      rowBound1481)))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
