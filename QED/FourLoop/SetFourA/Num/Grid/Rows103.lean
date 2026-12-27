/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 41, part 103

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound2672 : RowSum cellPiece41 1075 1096 0x15000000013238676b5bbffe871c3
    0x15000000013238676b5bc0080e3de :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 631 28)
    (hints := (join 320
        [0x2f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f,
        0x2f0002f0002f0002f0002f])) (by decide +kernel)

theorem rowBound2673 : RowSum cellPiece41 1096 1118 0x1600000000aa8c9ac0a9fcc107e7a
    0x1600000000aa8c9ac0a9fccb032f9 :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 658 28)
    (hints := (join 320 [0x0,
        0x300003000030000300003000030000300003000030000300002f0000000000000000000000000,
        0x3c00037000350003300032000310003100030000300003000030])) (by decide +kernel)

theorem rowBound2674 : RowSum cellPiece41 1118 1139 0x15000000318ddb3fc190ca31ddaf3
    0x15000000318ddb3fc190ca3b64d0e :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 619 28)
    (hints := (join 320
        [0x27000270002700027000270002700027000270002700027000270002700027000270002700027,
        0x2700027000270002700027])) (by decide +kernel)

theorem rowBound2675 : RowSum cellPiece41 1139 1161 0x160000001a85800eae48e86dce103
    0x160000001a85800eae48e877c9582 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 623 28)
    (hints := (join 320 [0x0,
        0x27000270002700027000270002700027000270002700027000270000000000000000000000000,
        0x330002e0002c0002b0002a000290002800028000280002800027])) (by decide +kernel)

theorem rowBound2676 : RowSum cellPiece41 1161 1182 0x1500000001b02debd8c8ddfb378d6
    0x1500000001b02debd8c8de04beaf1 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 630 28)
    (hints := (join 320
        [0x2f0002f0002f0002f0002f0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e,
        0x2f0002f0002f0002f0002f])) (by decide +kernel)

theorem rowBound2677 : RowSum cellPiece41 1182 1204 0x1600000000f05b78a3962627f183f
    0x1600000000f05b78a3962631eccbe :=
  rowCheck_sound constants144_valid (E := rowFormat 200 442 681 29)
    (hints := (join 320 [0x0,
        0x2f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0000000000000000000000000,
        0x3b00036000340003200031000300003000030000300002f0002f])) (by decide +kernel)

theorem rowBound2678 : RowSum cellPiece41 1204 1225 0x1500000032286e3b171d17b949fc3
    0x1500000032286e3b171d17c2d11de :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 619 28)
    (hints := (join 320
        [0x27000270002700027000270002700027000270002700027000270002700027000270002700027,
        0x2700027000270002700027])) (by decide +kernel)

theorem rowBound2679 : RowSum cellPiece41 1225 1247 0x160000001adda0daf5a105d4f0464
    0x160000001adda0daf5a105deeb8e3 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 623 28)
    (hints := (join 320 [0x0,
        0x27000270002700027000270002700027000270002700027000270000000000000000000000000,
        0x330002f0002c0002b0002a000290002800028000280002800028])) (by decide +kernel)

theorem rowBound2680 : RowSum cellPiece41 1247 1268 0x1500000002506fdd37619fafc3065
    0x1500000002506fdd37619fb94a280 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 629 28)
    (hints := (join 320
        [0x2e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e,
        0x2e0002e0002e0002e0002e])) (by decide +kernel)

theorem rowBound2681 : RowSum cellPiece41 1268 1290 0x160000000148fe7b6b7e78e5ddcf7
    0x160000000148fe7b6b7e78efd9176 :=
  rowCheck_sound constants144_valid (E := rowFormat 200 442 680 29)
    (hints := (join 320 [0x0,
        0x2e0002e0002f0002f0002e0002e0002e0002e0002e0002e0002e0000000000000000000000000,
        0x3a0003600033000320003100030000300002f0002f0002f0002f])) (by decide +kernel)

theorem rowBound2682 : RowSum cellPiece41 1290 1311 0x15000000324b6c95d1d1fbb35eb33
    0x15000000324b6c95d1d1fbbce5d4e :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 620 28)
    (hints := (join 320
        [0x27000270002700027000270002700027000270002700027000270002700027000270002700027,
        0x2700027000270002700027])) (by decide +kernel)

theorem rowBound2683 : RowSum cellPiece41 1311 1333 0x160000001af62fac9e72098000357
    0x160000001af62fac9e720989fb7d6 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 623 28)
    (hints := (join 320 [0x0,
        0x28000280002800028000280002800028000280002700027000270000000000000000000000000,
        0x330002f0002c0002b0002a000290002900028000280002800028])) (by decide +kernel)

theorem rowBound2684 : RowSum cellPiece41 1333 1354 0x15000000031787d0f6cda7398cdc6
    0x15000000031787d0f6cda74313fe1 :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 652 28)
    (hints := (join 320
        [0x2e0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d,
        0x2e0002e0002e0002e0002e])) (by decide +kernel)

theorem rowBound2685 : RowSum cellPiece41 1354 1376 0x1600000001b6e11dad69c41ae1a7d
    0x1600000001b6e11dad69c424dcefc :=
  rowCheck_sound constants144_valid (E := rowFormat 200 442 680 29)
    (hints := (join 320 [0x0,
        0x2e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0000000000000000000000000,
        0x3a000350003300031000300002f0002f0002f0002f0002e0002e])) (by decide +kernel)

theorem rowBound2686 : RowSum cellPiece41 1376 1397 0x1500000031fb20bd6178e459566a5
    0x1500000031fb20bd6178e462dd8c0 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 620 28)
    (hints := (join 320
        [0x27000270002700027000270002700027000270002700027000270002700027000270002700027,
        0x2700027000270002700027])) (by decide +kernel)

theorem rowBound2687 : RowSum cellPiece41 1397 1419 0x160000001ad1519ffd8ff9bd6f0ad
    0x160000001ad1519ffd8ff9c76a52c :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 623 28)
    (hints := (join 320 [0x0,
        0x28000280002800028000280002800028000280002800028000270000000000000000000000000,
        0x340002f0002d0002b0002a000290002900028000280002800028])) (by decide +kernel)

theorem rowBound2688 : RowSum cellPiece41 1419 1440 0x1500000004099e36b06527f098961
    0x1500000004099e36b06527fa1fb7c :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 651 28)
    (hints := (join 320
        [0x2d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d,
        0x2d0002d0002d0002d0002d])) (by decide +kernel)

theorem rowBound2689 : RowSum cellPiece41 1440 1462 0x16000000023c348ec47dba7ea0b97
    0x16000000023c348ec47dba889c016 :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 655 28)
    (hints := (join 320 [0x0,
        0x2d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0000000000000000000000000,
        0x39000350003200031000300002f0002f0002e0002e0002e0002e])) (by decide +kernel)

theorem rowBound2690 : RowSum cellPiece41 1462 1483 0x15000000313d74bc2baf20e8ee8a8
    0x15000000313d74bc2baf20f275ac3 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 620 28)
    (hints := (join 320
        [0x27000270002700027000270002700027000270002700027000270002700027000270002700027,
        0x2800028000270002700027])) (by decide +kernel)

theorem rowBound2691 : RowSum cellPiece41 1483 1505 0x160000001a72075a491d05470b8ba
    0x160000001a72075a491d055106d39 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 623 28)
    (hints := (join 320 [0x0,
        0x28000280002800028000280002800028000280002800028000280000000000000000000000000,
        0x340002f0002d0002b0002a000290002900029000280002800028])) (by decide +kernel)

theorem rowBound2692 : RowSum cellPiece41 1505 1526 0x15000000052a47f3bebfe03e6bb2d
    0x15000000052a47f3bebfe047f2d48 :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 651 28)
    (hints := (join 320
        [0x2d0002d0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c,
        0x2d0002d0002d0002d0002d])) (by decide +kernel)

theorem rowBound2693 : RowSum cellPiece41 1526 1548 0x1600000002dad48149e87fe499357
    0x1600000002dad48149e87fee947d6 :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 654 28)
    (hints := (join 320 [0x0,
        0x2d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0000000000000000000000000,
        0x390003400032000300002f0002e0002e0002e0002e0002d0002d])) (by decide +kernel)

theorem rowBound2694 : RowSum cellPiece41 1548 1569 0x150000003019d18daa7ccd2d0175b
    0x150000003019d18daa7ccd3688976 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 620 28)
    (hints := (join 320
        [0x28000270002700027000270002700027000270002700027000270002700027000270002700027,
        0x2800028000280002800028])) (by decide +kernel)

theorem rowBound2695 : RowSum cellPiece41 1569 1591 0x1600000019dc1ce459a55a9e2b319
    0x1600000019dc1ce459a55aa826798 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 624 28)
    (hints := (join 320 [0x0,
        0x28000280002800028000280002800028000280002800028000280000000000000000000000000,
        0x340002f0002d0002b0002a000290002900029000290002800028])) (by decide +kernel)

theorem rowBound2696 : RowSum cellPiece41 1591 1612 0x15000000067c553617d9312477123
    0x15000000067c553617d9312dfe33e :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 650 28)
    (hints := (join 320
        [0x2c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c,
        0x2c0002c0002c0002c0002c])) (by decide +kernel)

theorem fileBound103 : RowSum cellPiece41 1075 1612 0x219000001ea794dab49b3b9f6add5f
    0x219000001ea794dab49b3baea51eb2 :=
  ((((rowBound2672.join (rowBound2673.join rowBound2674)).join (rowBound2675.join (rowBound2676.join
      rowBound2677))).join ((rowBound2678.join (rowBound2679.join rowBound2680)).join
      (rowBound2681.join (rowBound2682.join rowBound2683)))).join (((rowBound2684.join
      (rowBound2685.join rowBound2686)).join (rowBound2687.join (rowBound2688.join
      rowBound2689))).join ((rowBound2690.join (rowBound2691.join rowBound2692)).join
      ((rowBound2693.join rowBound2694).join (rowBound2695.join rowBound2696))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
