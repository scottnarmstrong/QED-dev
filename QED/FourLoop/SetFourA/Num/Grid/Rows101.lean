/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 41, part 101

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound2622 : RowSum cellPiece41 0 21 0x1500000003eb1149fd123b578850c
    0x1500000003eb1149fd123b610f727 :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 571 26)
    (hints := (join 320
        [0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x2600026000260002600026])) (by decide +kernel)

theorem rowBound2623 : RowSum cellPiece41 21 43 0x16000000021619b3718b27930e1e3
    0x16000000021619b3718b279d09662 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 622 28)
    (hints := (join 320 [0x0,
        0x27000270002700027000270002700027000270002700027000260000000000000000000000000,
        0x330002e0002c0002a00029000280002800027000270002700027])) (by decide +kernel)

theorem rowBound2624 : RowSum cellPiece41 43 64 0x1500000000000012bfea2e87f8a11
    0x1500000000000012bfea2e917fc2c :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 735 30)
    (hints := (join 320
        [0x47000470004700047000470004700047000470004700047000470004700047000470004700047,
        0x4800048000480004700047])) (by decide +kernel)

theorem rowBound2625 : RowSum cellPiece41 64 86 0x160000000000000a8bcbef41bece9
    0x160000000000000a8bcbef4bba168 :=
  rowCheck_sound constants160_valid (E := rowFormat 232 506 810 33)
    (hints := (join 320 [0x0,
        0x48000480004800048000480004800048000480004800048000480000000000000000000000000,
        0x540004f0004d0004b0004a000490004900049000480004800048])) (by decide +kernel)

theorem rowBound2626 : RowSum cellPiece41 86 107 0x150000000913f23d94945d42da552
    0x150000000913f23d94945d4c6176d :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 571 26)
    (hints := (join 320
        [0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x2600026000260002600026])) (by decide +kernel)

theorem rowBound2627 : RowSum cellPiece41 107 129 0x1600000004d581f716e93cf41bf5e
    0x1600000004d581f716e93cfe173dd :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 622 28)
    (hints := (join 320 [0x0,
        0x27000270002700027000270002700027000270002700027000260000000000000000000000000,
        0x330002e0002c0002a00029000280002800027000270002700027])) (by decide +kernel)

theorem rowBound2628 : RowSum cellPiece41 129 150 0x15000000000004b803b1f18a48f54
    0x15000000000004b803b1f193d016f :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 749 31)
    (hints := (join 320
        [0x40000400004000040000400004000040000400004000040000400004000040000400004000040,
        0x4000040000400004000040])) (by decide +kernel)

theorem rowBound2629 : RowSum cellPiece41 150 172 0x16000000000002a75ade091c6e05c
    0x16000000000002a75ade0926694db :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 753 31)
    (hints := (join 320 [0x0,
        0x41000410004100041000410004100041000410004100041000400000000000000000000000000,
        0x4c00048000450004400043000420004200041000410004100041])) (by decide +kernel)

theorem rowBound2630 : RowSum cellPiece41 172 193 0x150000000e2492b3f65c8f53097c3
    0x150000000e2492b3f65c8f5c909de :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 571 26)
    (hints := (join 320
        [0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x2600026000260002600026])) (by decide +kernel)

theorem rowBound2631 : RowSum cellPiece41 193 215 0x1600000007883290e22e5f9a8263e
    0x1600000007883290e22e5fa47dabd :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 622 28)
    (hints := (join 320 [0x0,
        0x27000270002700027000270002700027000270002700027000270000000000000000000000000,
        0x330002e0002c0002a00029000280002800027000270002700027])) (by decide +kernel)

theorem rowBound2632 : RowSum cellPiece41 215 236 0x1500000000002c8a0e3b6c75b95d8
    0x1500000000002c8a0e3b6c7f407f3 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 720 30)
    (hints := (join 320
        [0x3c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c,
        0x3d0003c0003c0003c0003c])) (by decide +kernel)

theorem rowBound2633 : RowSum cellPiece41 236 258 0x160000000000190a486a726bfb9cc
    0x160000000000190a486a7275f6e4b :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 723 30)
    (hints := (join 320 [0x0,
        0x3d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0000000000000000000000000,
        0x490004400042000400003f0003e0003e0003e0003d0003d0003d])) (by decide +kernel)

theorem rowBound2634 : RowSum cellPiece41 258 279 0x15000000130c9ffb44565883f047c
    0x15000000130c9ffb4456588d77697 :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 571 26)
    (hints := (join 320
        [0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x2600026000260002600026])) (by decide +kernel)

theorem rowBound2635 : RowSum cellPiece41 279 301 0x160000000a259509e21d0069413bc
    0x160000000a259509e21d00733c83b :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 622 28)
    (hints := (join 320 [0x0,
        0x27000270002700027000270002700027000270002700027000270000000000000000000000000,
        0x330002e0002c0002a00029000280002800028000270002700027])) (by decide +kernel)

theorem rowBound2636 : RowSum cellPiece41 301 322 0x150000000000cfb86ff80f5be287f
    0x150000000000cfb86ff80f6569a9a :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 716 30)
    (hints := (join 320
        [0x3a0003a0003a0003a0003a0003a0003a0003a0003a00039000390003900039000390003900039,
        0x3a0003a0003a0003a0003a])) (by decide +kernel)

theorem rowBound2637 : RowSum cellPiece41 322 344 0x16000000000074bb1f3ed52cde23a
    0x16000000000074bb1f3ed536d96b9 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 720 30)
    (hints := (join 320 [0x0,
        0x3a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0000000000000000000000000,
        0x46000410003f0003d0003c0003b0003b0003b0003b0003a0003a])) (by decide +kernel)

theorem rowBound2638 : RowSum cellPiece41 344 365 0x1500000017be0f66a7f3f7ae8e5c0
    0x1500000017be0f66a7f3f7b8157db :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 571 26)
    (hints := (join 320
        [0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x2700026000260002600026])) (by decide +kernel)

theorem rowBound2639 : RowSum cellPiece41 365 387 0x160000000ca647216efa624ef191f
    0x160000000ca647216efa6258ecd9e :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 622 28)
    (hints := (join 320 [0x0,
        0x27000270002700027000270002700027000270002700027000270000000000000000000000000,
        0x330002e0002c0002a00029000280002800028000270002700027])) (by decide +kernel)

theorem rowBound2640 : RowSum cellPiece41 387 408 0x1500000000029d74bd2b109ee284a
    0x1500000000029d74bd2b10a869a65 :=
  rowCheck_sound constants144_valid (E := rowFormat 200 442 690 29)
    (hints := (join 320
        [0x38000380003800038000380003700037000370003700037000370003700037000370003700037,
        0x3800038000380003800038])) (by decide +kernel)

theorem rowBound2641 : RowSum cellPiece41 408 430 0x16000000000177ff9ead42279a244
    0x16000000000177ff9ead4231956c3 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 741 31)
    (hints := (join 320 [0x0,
        0x38000380003800038000380003800038000380003800038000380000000000000000000000000,
        0x440003f0003d0003b0003a000390003900039000390003800038])) (by decide +kernel)

theorem rowBound2642 : RowSum cellPiece41 430 451 0x150000001c2bc676b3e1af8d17429
    0x150000001c2bc676b3e1af969e644 :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 571 26)
    (hints := (join 320
        [0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x2700027000260002600026])) (by decide +kernel)

theorem rowBound2643 : RowSum cellPiece41 451 473 0x160000000f0362d53a105aed88086
    0x160000000f0362d53a105af783505 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 622 28)
    (hints := (join 320 [0x0,
        0x27000270002700027000270002700027000270002700027000270000000000000000000000000,
        0x330002e0002c0002a00029000280002800028000270002700027])) (by decide +kernel)

theorem rowBound2644 : RowSum cellPiece41 473 494 0x150000000006b4e02b09b547b1401
    0x150000000006b4e02b09b5513861c :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 663 28)
    (hints := (join 320
        [0x36000360003600036000360003600036000360003600036000360003600036000360003600036,
        0x3600036000360003600036])) (by decide +kernel)

theorem rowBound2645 : RowSum cellPiece41 494 516 0x160000000003c39f3f704779e97f8
    0x160000000003c39f3f704783e4c77 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 739 31)
    (hints := (join 320 [0x0,
        0x36000360003600036000360003600036000360003600036000360000000000000000000000000,
        0x420003d0003b0003a00039000380003700037000370003700037])) (by decide +kernel)

theorem rowBound2646 : RowSum cellPiece41 516 537 0x150000002049b50e4e60efdbb7143
    0x150000002049b50e4e60efe53e35e :=
  rowCheck_sound constants112_valid (E := rowFormat 176 394 595 27)
    (hints := (join 320
        [0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x2700027000270002600026])) (by decide +kernel)

theorem fileBound101 : RowSum cellPiece41 0 537 0x219000000b6b6edd6c2cfc4b31be37
    0x219000000b6b6edd6c2cfc5a6bff8a :=
  ((((rowBound2622.join (rowBound2623.join rowBound2624)).join (rowBound2625.join (rowBound2626.join
      rowBound2627))).join ((rowBound2628.join (rowBound2629.join rowBound2630)).join
      (rowBound2631.join (rowBound2632.join rowBound2633)))).join (((rowBound2634.join
      (rowBound2635.join rowBound2636)).join (rowBound2637.join (rowBound2638.join
      rowBound2639))).join ((rowBound2640.join (rowBound2641.join rowBound2642)).join
      ((rowBound2643.join rowBound2644).join (rowBound2645.join rowBound2646))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
