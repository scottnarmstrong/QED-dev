/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 37, part 96

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound2394 : RowSum cellPiece37 0 19 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004d0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2395 : RowSum cellPiece37 19 38 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 42)
    (hints := (join 320
        [0x630005f000650005f000660005e000680005e0006b0005e0006e0005d000740005d0007d0005d,
        0x610006200060])) (by decide +kernel)

theorem rowBound2396 : RowSum cellPiece37 38 57 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004d0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2397 : RowSum cellPiece37 57 76 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 42)
    (hints := (join 320
        [0x5e0005b000600005a000620005a000640005900066000590006a000590006f000580007800058,
        0x5c0005d0005b])) (by decide +kernel)

theorem rowBound2398 : RowSum cellPiece37 76 95 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004d0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2399 : RowSum cellPiece37 95 114 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x5c000580005d000570005f000570006100057000640005600067000560006c000560007600056,
        0x5a0005b00059])) (by decide +kernel)

theorem rowBound2400 : RowSum cellPiece37 114 133 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004d0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2401 : RowSum cellPiece37 133 152 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x5a000560005c000560005d000550005f00055000620005400065000540006b000540007400054,
        0x580005900057])) (by decide +kernel)

theorem rowBound2402 : RowSum cellPiece37 152 171 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004d0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2403 : RowSum cellPiece37 171 190 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x59000550005a000540005c000540005e000530006100053000640005300069000530007300053,
        0x570005800056])) (by decide +kernel)

theorem rowBound2404 : RowSum cellPiece37 190 209 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004d0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2405 : RowSum cellPiece37 209 228 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x580005400059000530005b000530005d000520006000052000630005200068000520007200052,
        0x560005700055])) (by decide +kernel)

theorem rowBound2406 : RowSum cellPiece37 228 247 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004d0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2407 : RowSum cellPiece37 247 266 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x570005300058000530005a000520005c000520005f00051000620005100067000510007100051,
        0x550005600054])) (by decide +kernel)

theorem rowBound2408 : RowSum cellPiece37 266 285 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004d0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2409 : RowSum cellPiece37 285 304 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x5600052000580005200059000510005b000510005e00051000610005000067000500007000050,
        0x540005500053])) (by decide +kernel)

theorem rowBound2410 : RowSum cellPiece37 304 323 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004d0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2411 : RowSum cellPiece37 323 342 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x5600052000570005100059000510005b000500005d0005000061000500006600050000700004f,
        0x530005400053])) (by decide +kernel)

theorem rowBound2412 : RowSum cellPiece37 342 361 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004d0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2413 : RowSum cellPiece37 361 380 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x5500051000560005100058000500005a000500005d0004f000600004f000650004f0006f0004f,
        0x530005400052])) (by decide +kernel)

theorem rowBound2414 : RowSum cellPiece37 380 399 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004d0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2415 : RowSum cellPiece37 399 418 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x5500051000560005000058000500005a0004f0005c0004f000600004f000650004f0006f0004e,
        0x520005300052])) (by decide +kernel)

theorem rowBound2416 : RowSum cellPiece37 418 437 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004c0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2417 : RowSum cellPiece37 437 456 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x54000500005600050000570004f000590004f0005c0004f000600004e000650004e0006e0004e,
        0x520005300051])) (by decide +kernel)

theorem rowBound2418 : RowSum cellPiece37 456 475 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004c0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2419 : RowSum cellPiece37 475 494 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x5400050000550004f000570004f000590004f0005c0004e0005f0004e000640004e0006e0004e,
        0x520005300051])) (by decide +kernel)

theorem rowBound2420 : RowSum cellPiece37 494 513 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004c0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2421 : RowSum cellPiece37 513 532 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x5400050000550004f000570004f000590004e0005b0004e0005f0004e000640004e0006e0004d,
        0x510005200051])) (by decide +kernel)

theorem rowBound2422 : RowSum cellPiece37 532 551 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004c0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2423 : RowSum cellPiece37 551 570 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x5300050000550004f000560004e000580004e0005b0004e0005f0004d000640004d0006d0004d,
        0x510005200050])) (by decide +kernel)

theorem rowBound2424 : RowSum cellPiece37 570 589 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004c0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2425 : RowSum cellPiece37 589 608 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x530004f000550004f000560004e000580004e0005b0004d0005e0004d000640004d0006d0004d,
        0x510005200050])) (by decide +kernel)

theorem rowBound2426 : RowSum cellPiece37 608 627 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004c0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2427 : RowSum cellPiece37 627 646 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x530004f000540004e000560004e000580004e0005b0004d0005e0004d000630004d0006d0004d,
        0x510005200050])) (by decide +kernel)

theorem rowBound2428 : RowSum cellPiece37 646 665 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004c0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2429 : RowSum cellPiece37 665 684 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x530004f000540004e000560004e000580004d0005b0004d0005e0004d000630004d0006d0004d,
        0x510005200050])) (by decide +kernel)

theorem rowBound2430 : RowSum cellPiece37 684 703 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004c0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2431 : RowSum cellPiece37 703 722 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x530004f000540004e000560004e000580004d0005a0004d0005e0004d000630004c0006d0004c,
        0x500005100050])) (by decide +kernel)

theorem rowBound2432 : RowSum cellPiece37 722 741 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004c0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2433 : RowSum cellPiece37 741 760 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004f000540004e000560004e000580004d0005a0004d0005e0004d000630004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2434 : RowSum cellPiece37 760 779 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004c0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2435 : RowSum cellPiece37 779 798 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004f000540004e000550004d000570004d0005a0004d0005e0004c000630004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2436 : RowSum cellPiece37 798 817 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004c0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2437 : RowSum cellPiece37 817 836 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000540004e000550004d000570004d0005a0004d0005d0004c000630004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2438 : RowSum cellPiece37 836 855 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004c0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2439 : RowSum cellPiece37 855 874 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000540004e000550004d000570004d0005a0004c0005d0004c000630004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2440 : RowSum cellPiece37 874 893 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004c0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2441 : RowSum cellPiece37 893 912 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004e000550004d000570004d0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2442 : RowSum cellPiece37 912 931 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004c0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2443 : RowSum cellPiece37 931 950 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004e000550004d000570004d0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem fileBound96 : RowSum cellPiece37 0 950 0x3b5ffffffffffffffffffffb491e48
    0x3b6000000000000000000004b6e1ea :=
  (((((rowBound2394.join (rowBound2395.join rowBound2396)).join (rowBound2397.join
      (rowBound2398.join rowBound2399))).join ((rowBound2400.join (rowBound2401.join
      rowBound2402)).join (rowBound2403.join (rowBound2404.join rowBound2405)))).join
      (((rowBound2406.join (rowBound2407.join rowBound2408)).join (rowBound2409.join
      (rowBound2410.join rowBound2411))).join ((rowBound2412.join (rowBound2413.join
      rowBound2414)).join ((rowBound2415.join rowBound2416).join (rowBound2417.join
      rowBound2418))))).join ((((rowBound2419.join (rowBound2420.join rowBound2421)).join
      (rowBound2422.join (rowBound2423.join rowBound2424))).join ((rowBound2425.join
      (rowBound2426.join rowBound2427)).join (rowBound2428.join (rowBound2429.join
      rowBound2430)))).join (((rowBound2431.join (rowBound2432.join rowBound2433)).join
      (rowBound2434.join (rowBound2435.join rowBound2436))).join ((rowBound2437.join
      (rowBound2438.join rowBound2439)).join ((rowBound2440.join rowBound2441).join
      (rowBound2442.join rowBound2443)))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
