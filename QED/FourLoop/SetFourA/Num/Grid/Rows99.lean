/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 39, part 99

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound2508 : RowSum cellPiece39 0 8 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 42)
    (hints := 0x5a000580005d0005700062000560006c00055) (by decide +kernel)

theorem rowBound2509 : RowSum cellPiece39 8 16 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants272_valid (E := rowFormat 304 650 1152 45)
    (hints := 0x6b000690006f0006800073000670007d00066) (by decide +kernel)

theorem rowBound2510 : RowSum cellPiece39 16 24 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005700062000560006c00055) (by decide +kernel)

theorem rowBound2511 : RowSum cellPiece39 24 32 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x67000650006a000630006f000620007800062) (by decide +kernel)

theorem rowBound2512 : RowSum cellPiece39 32 40 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005700062000560006c00055) (by decide +kernel)

theorem rowBound2513 : RowSum cellPiece39 40 48 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x640006200067000610006c00060000760005f) (by decide +kernel)

theorem rowBound2514 : RowSum cellPiece39 48 56 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005700062000560006c00055) (by decide +kernel)

theorem rowBound2515 : RowSum cellPiece39 56 64 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x6200060000660005f0006a0005e000740005d) (by decide +kernel)

theorem rowBound2516 : RowSum cellPiece39 64 72 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005700062000560006c00055) (by decide +kernel)

theorem rowBound2517 : RowSum cellPiece39 72 80 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x610005f000640005d000690005d000730005c) (by decide +kernel)

theorem rowBound2518 : RowSum cellPiece39 80 88 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005700062000560006c00055) (by decide +kernel)

theorem rowBound2519 : RowSum cellPiece39 88 96 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x600005e000630005c000680005b000710005b) (by decide +kernel)

theorem rowBound2520 : RowSum cellPiece39 96 104 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005700062000560006c00055) (by decide +kernel)

theorem rowBound2521 : RowSum cellPiece39 104 112 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5f0005d000620005c000670005b000710005a) (by decide +kernel)

theorem rowBound2522 : RowSum cellPiece39 112 120 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005700062000560006c00055) (by decide +kernel)

theorem rowBound2523 : RowSum cellPiece39 120 128 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5e0005c000620005b000660005a0007000059) (by decide +kernel)

theorem rowBound2524 : RowSum cellPiece39 128 136 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005700062000560006c00055) (by decide +kernel)

theorem rowBound2525 : RowSum cellPiece39 136 144 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5e0005c000610005a00066000590006f00059) (by decide +kernel)

theorem rowBound2526 : RowSum cellPiece39 144 152 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005600062000560006c00055) (by decide +kernel)

theorem rowBound2527 : RowSum cellPiece39 152 160 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5d0005b000600005a00065000590006f00058) (by decide +kernel)

theorem rowBound2528 : RowSum cellPiece39 160 168 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005600062000560006c00055) (by decide +kernel)

theorem rowBound2529 : RowSum cellPiece39 168 176 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5d0005b000600005900065000580006e00058) (by decide +kernel)

theorem rowBound2530 : RowSum cellPiece39 176 184 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005600062000560006c00055) (by decide +kernel)

theorem rowBound2531 : RowSum cellPiece39 184 192 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5c0005a000600005900065000580006e00057) (by decide +kernel)

theorem rowBound2532 : RowSum cellPiece39 192 200 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005600062000560006c00055) (by decide +kernel)

theorem rowBound2533 : RowSum cellPiece39 200 208 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5c0005a0005f0005900064000580006e00057) (by decide +kernel)

theorem rowBound2534 : RowSum cellPiece39 208 216 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005600062000560006c00055) (by decide +kernel)

theorem rowBound2535 : RowSum cellPiece39 216 224 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5c0005a0005f0005800064000570006d00057) (by decide +kernel)

theorem rowBound2536 : RowSum cellPiece39 224 232 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005600062000560006c00055) (by decide +kernel)

theorem rowBound2537 : RowSum cellPiece39 232 240 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5c000590005f0005800064000570006d00057) (by decide +kernel)

theorem rowBound2538 : RowSum cellPiece39 240 248 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005600062000550006b00055) (by decide +kernel)

theorem rowBound2539 : RowSum cellPiece39 248 256 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5b000590005e0005800063000570006d00056) (by decide +kernel)

theorem rowBound2540 : RowSum cellPiece39 256 264 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005600062000550006b00055) (by decide +kernel)

theorem rowBound2541 : RowSum cellPiece39 264 272 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5b000590005e0005800063000570006d00056) (by decide +kernel)

theorem rowBound2542 : RowSum cellPiece39 272 280 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005600062000550006b00055) (by decide +kernel)

theorem rowBound2543 : RowSum cellPiece39 280 288 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5b000590005e0005700063000560006c00056) (by decide +kernel)

theorem rowBound2544 : RowSum cellPiece39 288 296 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005600062000550006b00055) (by decide +kernel)

theorem rowBound2545 : RowSum cellPiece39 296 304 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5b000590005e0005700063000560006c00056) (by decide +kernel)

theorem rowBound2546 : RowSum cellPiece39 304 312 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005600062000550006b00055) (by decide +kernel)

theorem rowBound2547 : RowSum cellPiece39 312 320 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5b000590005e0005700063000560006c00056) (by decide +kernel)

theorem rowBound2548 : RowSum cellPiece39 320 328 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005600062000550006b00055) (by decide +kernel)

theorem rowBound2549 : RowSum cellPiece39 328 336 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5b000580005e0005700063000560006c00056) (by decide +kernel)

theorem rowBound2550 : RowSum cellPiece39 336 344 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005600062000550006b00055) (by decide +kernel)

theorem rowBound2551 : RowSum cellPiece39 344 352 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005e0005700062000560006c00055) (by decide +kernel)

theorem rowBound2552 : RowSum cellPiece39 352 360 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005600062000550006b00055) (by decide +kernel)

theorem rowBound2553 : RowSum cellPiece39 360 368 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005e0005700062000560006c00055) (by decide +kernel)

theorem rowBound2554 : RowSum cellPiece39 368 376 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005600062000550006b00055) (by decide +kernel)

theorem rowBound2555 : RowSum cellPiece39 376 384 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005700062000560006c00055) (by decide +kernel)

theorem rowBound2556 : RowSum cellPiece39 384 392 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005600062000550006b00055) (by decide +kernel)

theorem rowBound2557 : RowSum cellPiece39 392 400 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005700062000560006c00055) (by decide +kernel)

theorem rowBound2558 : RowSum cellPiece39 400 408 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005600062000550006b00055) (by decide +kernel)

theorem rowBound2559 : RowSum cellPiece39 408 416 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005700062000560006c00055) (by decide +kernel)

theorem rowBound2560 : RowSum cellPiece39 416 424 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005600062000550006b00055) (by decide +kernel)

theorem rowBound2561 : RowSum cellPiece39 424 432 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005700062000560006c00055) (by decide +kernel)

theorem rowBound2562 : RowSum cellPiece39 432 440 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005600062000560006c00055) (by decide +kernel)

theorem rowBound2563 : RowSum cellPiece39 440 448 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005600062000560006c00055) (by decide +kernel)

theorem rowBound2564 : RowSum cellPiece39 448 456 0x7ffffffffffffffffffffffc5ebf
    0x800000000000000000000003a142 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a000580005d0005600062000560006c00055) (by decide +kernel)

theorem fileBound99 : RowSum cellPiece39 0 456 0x1c7fffffffffffffffffffff311887
    0x1c8000000000000000000000cee7b2 :=
  (((((rowBound2508.join (rowBound2509.join rowBound2510)).join ((rowBound2511.join
      rowBound2512).join (rowBound2513.join rowBound2514))).join ((rowBound2515.join
      (rowBound2516.join rowBound2517)).join ((rowBound2518.join rowBound2519).join
      (rowBound2520.join rowBound2521)))).join (((rowBound2522.join (rowBound2523.join
      rowBound2524)).join ((rowBound2525.join rowBound2526).join (rowBound2527.join
      rowBound2528))).join ((rowBound2529.join (rowBound2530.join rowBound2531)).join
      ((rowBound2532.join rowBound2533).join (rowBound2534.join rowBound2535))))).join
      ((((rowBound2536.join (rowBound2537.join rowBound2538)).join ((rowBound2539.join
      rowBound2540).join (rowBound2541.join rowBound2542))).join ((rowBound2543.join
      (rowBound2544.join rowBound2545)).join ((rowBound2546.join rowBound2547).join
      (rowBound2548.join rowBound2549)))).join (((rowBound2550.join (rowBound2551.join
      rowBound2552)).join ((rowBound2553.join rowBound2554).join (rowBound2555.join
      rowBound2556))).join (((rowBound2557.join rowBound2558).join (rowBound2559.join
      rowBound2560)).join ((rowBound2561.join rowBound2562).join (rowBound2563.join
      rowBound2564)))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
