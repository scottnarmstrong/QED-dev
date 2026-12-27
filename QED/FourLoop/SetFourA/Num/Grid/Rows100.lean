/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 40, part 100

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound2565 : RowSum cellPiece40 0 3 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2566 : RowSum cellPiece40 3 6 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants272_valid (E := rowFormat 304 650 1152 45)
    (hints := 0x740007c00070) (by decide +kernel)

theorem rowBound2567 : RowSum cellPiece40 6 9 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2568 : RowSum cellPiece40 9 12 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants272_valid (E := rowFormat 304 650 1152 45)
    (hints := 0x6f000770006c) (by decide +kernel)

theorem rowBound2569 : RowSum cellPiece40 12 15 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2570 : RowSum cellPiece40 15 18 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x6c0007500069) (by decide +kernel)

theorem rowBound2571 : RowSum cellPiece40 18 21 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2572 : RowSum cellPiece40 21 24 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x6a0007300067) (by decide +kernel)

theorem rowBound2573 : RowSum cellPiece40 24 27 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2574 : RowSum cellPiece40 27 30 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x690007200066) (by decide +kernel)

theorem rowBound2575 : RowSum cellPiece40 30 33 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2576 : RowSum cellPiece40 33 36 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x680007100065) (by decide +kernel)

theorem rowBound2577 : RowSum cellPiece40 36 39 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2578 : RowSum cellPiece40 39 42 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x670007000064) (by decide +kernel)

theorem rowBound2579 : RowSum cellPiece40 42 45 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2580 : RowSum cellPiece40 45 48 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x670006f00063) (by decide +kernel)

theorem rowBound2581 : RowSum cellPiece40 48 51 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2582 : RowSum cellPiece40 51 54 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x660006f00063) (by decide +kernel)

theorem rowBound2583 : RowSum cellPiece40 54 57 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2584 : RowSum cellPiece40 57 60 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x650006e00062) (by decide +kernel)

theorem rowBound2585 : RowSum cellPiece40 60 63 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2586 : RowSum cellPiece40 63 66 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x650006e00062) (by decide +kernel)

theorem rowBound2587 : RowSum cellPiece40 66 69 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2588 : RowSum cellPiece40 69 72 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x650006d00061) (by decide +kernel)

theorem rowBound2589 : RowSum cellPiece40 72 75 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2590 : RowSum cellPiece40 75 78 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x640006d00061) (by decide +kernel)

theorem rowBound2591 : RowSum cellPiece40 78 81 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2592 : RowSum cellPiece40 81 84 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x640006d00061) (by decide +kernel)

theorem rowBound2593 : RowSum cellPiece40 84 87 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2594 : RowSum cellPiece40 87 90 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x640006c00060) (by decide +kernel)

theorem rowBound2595 : RowSum cellPiece40 90 93 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2596 : RowSum cellPiece40 93 96 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x630006c00060) (by decide +kernel)

theorem rowBound2597 : RowSum cellPiece40 96 99 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2598 : RowSum cellPiece40 99 102 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x630006c00060) (by decide +kernel)

theorem rowBound2599 : RowSum cellPiece40 102 105 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2600 : RowSum cellPiece40 105 108 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x630006c00060) (by decide +kernel)

theorem rowBound2601 : RowSum cellPiece40 108 111 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2602 : RowSum cellPiece40 111 114 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x630006c00060) (by decide +kernel)

theorem rowBound2603 : RowSum cellPiece40 114 117 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2604 : RowSum cellPiece40 117 120 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x630006b0005f) (by decide +kernel)

theorem rowBound2605 : RowSum cellPiece40 120 123 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2606 : RowSum cellPiece40 123 126 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x630006b0005f) (by decide +kernel)

theorem rowBound2607 : RowSum cellPiece40 126 129 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2608 : RowSum cellPiece40 129 132 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x630006b0005f) (by decide +kernel)

theorem rowBound2609 : RowSum cellPiece40 132 135 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2610 : RowSum cellPiece40 135 138 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2611 : RowSum cellPiece40 138 141 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2612 : RowSum cellPiece40 141 144 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2613 : RowSum cellPiece40 144 147 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2614 : RowSum cellPiece40 147 150 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2615 : RowSum cellPiece40 150 153 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2616 : RowSum cellPiece40 153 156 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2617 : RowSum cellPiece40 156 159 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2618 : RowSum cellPiece40 159 162 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2619 : RowSum cellPiece40 162 165 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2620 : RowSum cellPiece40 165 168 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem rowBound2621 : RowSum cellPiece40 168 171 0x2fffffffffffffffffffffffba48
    0x30000000000000000000000045b9 :=
  rowCheck_sound constants256_valid (E := rowFormat 288 618 1088 43)
    (hints := 0x620006b0005f) (by decide +kernel)

theorem fileBound100 : RowSum cellPiece40 0 171 0xaaffffffffffffffffffffff07a08
    0xab0000000000000000000000f8631 :=
  (((((rowBound2565.join (rowBound2566.join rowBound2567)).join ((rowBound2568.join
      rowBound2569).join (rowBound2570.join rowBound2571))).join ((rowBound2572.join
      (rowBound2573.join rowBound2574)).join ((rowBound2575.join rowBound2576).join
      (rowBound2577.join rowBound2578)))).join (((rowBound2579.join (rowBound2580.join
      rowBound2581)).join ((rowBound2582.join rowBound2583).join (rowBound2584.join
      rowBound2585))).join ((rowBound2586.join (rowBound2587.join rowBound2588)).join
      ((rowBound2589.join rowBound2590).join (rowBound2591.join rowBound2592))))).join
      ((((rowBound2593.join (rowBound2594.join rowBound2595)).join ((rowBound2596.join
      rowBound2597).join (rowBound2598.join rowBound2599))).join ((rowBound2600.join
      (rowBound2601.join rowBound2602)).join ((rowBound2603.join rowBound2604).join
      (rowBound2605.join rowBound2606)))).join (((rowBound2607.join (rowBound2608.join
      rowBound2609)).join ((rowBound2610.join rowBound2611).join (rowBound2612.join
      rowBound2613))).join (((rowBound2614.join rowBound2615).join (rowBound2616.join
      rowBound2617)).join ((rowBound2618.join rowBound2619).join (rowBound2620.join
      rowBound2621)))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
