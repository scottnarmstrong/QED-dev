/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 38, part 98

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound2451 : RowSum cellPiece38 0 11 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x590005b000580005d00057000610005600066000550006f00055) (by decide +kernel)

theorem rowBound2452 : RowSum cellPiece38 11 22 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x6a0006c000690006f00068000720006700077000670008000066) (by decide +kernel)

theorem rowBound2453 : RowSum cellPiece38 22 33 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x590005b000580005d00057000610005600066000550006f00055) (by decide +kernel)

theorem rowBound2454 : RowSum cellPiece38 33 44 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x6600067000640006a000630006d0006200072000620007c00062) (by decide +kernel)

theorem rowBound2455 : RowSum cellPiece38 44 55 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x590005b000580005d00057000610005600066000550006f00055) (by decide +kernel)

theorem rowBound2456 : RowSum cellPiece38 55 66 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x63000650006200067000610006b00060000700005f000790005f) (by decide +kernel)

theorem rowBound2457 : RowSum cellPiece38 66 77 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x590005b000580005d00057000610005600066000550006f00055) (by decide +kernel)

theorem rowBound2458 : RowSum cellPiece38 77 88 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x610006300060000650005f000690005e0006e0005e000770005d) (by decide +kernel)

theorem rowBound2459 : RowSum cellPiece38 88 99 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x590005b000580005d00057000610005600066000550006f00055) (by decide +kernel)

theorem rowBound2460 : RowSum cellPiece38 99 110 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x60000620005f000640005d000670005d0006c0005c000760005c) (by decide +kernel)

theorem rowBound2461 : RowSum cellPiece38 110 121 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x590005b000580005d00057000610005600066000550006f00055) (by decide +kernel)

theorem rowBound2462 : RowSum cellPiece38 121 132 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5f000610005d000630005c000660005c0006b0005b000750005b) (by decide +kernel)

theorem rowBound2463 : RowSum cellPiece38 132 143 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x590005b000580005d00057000610005600066000550006f00055) (by decide +kernel)

theorem rowBound2464 : RowSum cellPiece38 143 154 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5e000600005d000620005c000660005b0006b0005a000740005a) (by decide +kernel)

theorem rowBound2465 : RowSum cellPiece38 154 165 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x590005b000580005d00057000610005600066000550006f00055) (by decide +kernel)

theorem rowBound2466 : RowSum cellPiece38 165 176 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5d0005f0005c000620005b000650005a0006a0005a0007300059) (by decide +kernel)

theorem rowBound2467 : RowSum cellPiece38 176 187 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x590005b000580005d00057000610005600066000550006f00055) (by decide +kernel)

theorem rowBound2468 : RowSum cellPiece38 187 198 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5d0005f0005b000610005a000640005a00069000590007300059) (by decide +kernel)

theorem rowBound2469 : RowSum cellPiece38 198 209 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x590005b000580005d00057000600005600066000550006f00055) (by decide +kernel)

theorem rowBound2470 : RowSum cellPiece38 209 220 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5c0005e0005b000600005a000640005900069000590007200058) (by decide +kernel)

theorem rowBound2471 : RowSum cellPiece38 220 231 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x590005b000580005d00057000600005600066000550006f00055) (by decide +kernel)

theorem rowBound2472 : RowSum cellPiece38 231 242 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5c0005e0005a0006000059000630005900068000580007200058) (by decide +kernel)

theorem rowBound2473 : RowSum cellPiece38 242 253 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x590005b000580005d00057000600005600066000550006f00055) (by decide +kernel)

theorem rowBound2474 : RowSum cellPiece38 253 264 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5b0005d0005a0006000059000630005800068000580007100057) (by decide +kernel)

theorem rowBound2475 : RowSum cellPiece38 264 275 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := 0x590005b000580005d00056000600005600065000550006f00055) (by decide +kernel)

theorem rowBound2476 : RowSum cellPiece38 275 286 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5b0005d0005a0005f00059000630005800068000570007100057) (by decide +kernel)

theorem rowBound2477 : RowSum cellPiece38 286 297 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000580005d00056000600005600065000550006f00055) (by decide +kernel)

theorem rowBound2478 : RowSum cellPiece38 297 308 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5b0005c000590005f00058000620005800067000570007100057) (by decide +kernel)

theorem rowBound2479 : RowSum cellPiece38 308 319 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000580005d00056000600005600065000550006f00055) (by decide +kernel)

theorem rowBound2480 : RowSum cellPiece38 319 330 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a0005c000590005f00058000620005700067000570007100056) (by decide +kernel)

theorem rowBound2481 : RowSum cellPiece38 330 341 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000570005d00056000600005600065000550006f00055) (by decide +kernel)

theorem rowBound2482 : RowSum cellPiece38 341 352 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a0005c000590005e00058000620005700067000570007000056) (by decide +kernel)

theorem rowBound2483 : RowSum cellPiece38 352 363 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000570005d00056000600005600065000550006f00055) (by decide +kernel)

theorem rowBound2484 : RowSum cellPiece38 363 374 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a0005c000590005e00058000620005700067000560007000056) (by decide +kernel)

theorem rowBound2485 : RowSum cellPiece38 374 385 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000570005d00056000600005600065000550006f00055) (by decide +kernel)

theorem rowBound2486 : RowSum cellPiece38 385 396 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a0005c000580005e00057000610005700066000560007000056) (by decide +kernel)

theorem rowBound2487 : RowSum cellPiece38 396 407 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000570005d00056000600005600065000550006f00055) (by decide +kernel)

theorem rowBound2488 : RowSum cellPiece38 407 418 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a0005b000580005e00057000610005600066000560007000056) (by decide +kernel)

theorem rowBound2489 : RowSum cellPiece38 418 429 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000570005d00056000600005600065000550006f00055) (by decide +kernel)

theorem rowBound2490 : RowSum cellPiece38 429 440 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x5a0005b000580005e00057000610005600066000560007000056) (by decide +kernel)

theorem rowBound2491 : RowSum cellPiece38 440 451 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000570005d00056000600005600065000550006f00055) (by decide +kernel)

theorem rowBound2492 : RowSum cellPiece38 451 462 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000580005e00057000610005600066000560006f00055) (by decide +kernel)

theorem rowBound2493 : RowSum cellPiece38 462 473 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000570005d00056000600005600065000550006f00055) (by decide +kernel)

theorem rowBound2494 : RowSum cellPiece38 473 484 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000580005e00057000610005600066000560006f00055) (by decide +kernel)

theorem rowBound2495 : RowSum cellPiece38 484 495 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000570005d00056000600005600065000550006f00055) (by decide +kernel)

theorem rowBound2496 : RowSum cellPiece38 495 506 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000580005d00057000610005600066000560006f00055) (by decide +kernel)

theorem rowBound2497 : RowSum cellPiece38 506 517 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000570005d00056000600005600065000550006f00055) (by decide +kernel)

theorem rowBound2498 : RowSum cellPiece38 517 528 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000580005d00057000610005600066000550006f00055) (by decide +kernel)

theorem rowBound2499 : RowSum cellPiece38 528 539 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000570005d00056000600005600065000550006f00055) (by decide +kernel)

theorem rowBound2500 : RowSum cellPiece38 539 550 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000580005d00057000610005600066000550006f00055) (by decide +kernel)

theorem rowBound2501 : RowSum cellPiece38 550 561 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000570005d00056000600005600065000550006f00055) (by decide +kernel)

theorem rowBound2502 : RowSum cellPiece38 561 572 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000580005d00057000610005600066000550006f00055) (by decide +kernel)

theorem rowBound2503 : RowSum cellPiece38 572 583 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000570005d00056000600005600065000550006f00055) (by decide +kernel)

theorem rowBound2504 : RowSum cellPiece38 583 594 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000580005d00057000610005600066000550006f00055) (by decide +kernel)

theorem rowBound2505 : RowSum cellPiece38 594 605 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000580005d00056000600005600065000550006f00055) (by decide +kernel)

theorem rowBound2506 : RowSum cellPiece38 605 616 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000580005d00057000600005600066000550006f00055) (by decide +kernel)

theorem rowBound2507 : RowSum cellPiece38 616 627 0xaffffffffffffffffffffff7042d
    0xb00000000000000000000008fbd4 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x590005b000580005d00056000600005600065000550006f00055) (by decide +kernel)

theorem fileBound98 : RowSum cellPiece38 0 627 0x272ffffffffffffffffffffdffee05
    0x273000000000000000000002001234 :=
  (((((rowBound2451.join (rowBound2452.join rowBound2453)).join ((rowBound2454.join
      rowBound2455).join (rowBound2456.join rowBound2457))).join ((rowBound2458.join
      (rowBound2459.join rowBound2460)).join ((rowBound2461.join rowBound2462).join
      (rowBound2463.join rowBound2464)))).join (((rowBound2465.join (rowBound2466.join
      rowBound2467)).join ((rowBound2468.join rowBound2469).join (rowBound2470.join
      rowBound2471))).join ((rowBound2472.join (rowBound2473.join rowBound2474)).join
      ((rowBound2475.join rowBound2476).join (rowBound2477.join rowBound2478))))).join
      ((((rowBound2479.join (rowBound2480.join rowBound2481)).join ((rowBound2482.join
      rowBound2483).join (rowBound2484.join rowBound2485))).join ((rowBound2486.join
      (rowBound2487.join rowBound2488)).join ((rowBound2489.join rowBound2490).join
      (rowBound2491.join rowBound2492)))).join (((rowBound2493.join (rowBound2494.join
      rowBound2495)).join ((rowBound2496.join rowBound2497).join (rowBound2498.join
      rowBound2499))).join (((rowBound2500.join rowBound2501).join (rowBound2502.join
      rowBound2503)).join ((rowBound2504.join rowBound2505).join (rowBound2506.join
      rowBound2507)))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
