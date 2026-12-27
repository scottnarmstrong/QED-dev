/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 68, part 302

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6540 : RowSum cellPiece68 2560 2592 0x1ffffffffffffffffffffffb480ba
    0x200000000000000000000004b7f55 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1558 72)
    (hints := (join 320
        [0xa5000a5000a5000a5000a5000a5000a5000a5000a4000a4000a4000a4000a4000a4000a4000a4,
        0xb0000ab000a9000a7000a6000a6000a6000a5000a5000a5000a5000a5000a5000a5000a5000a5]))
        (by decide +kernel)

theorem rowBound6541 : RowSum cellPiece68 2592 2624 0x1ffffffffffffffffffffffb48954
    0x200000000000000000000004b87ef :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 34)
    (hints := (join 320
        [0x41100411004110041100411004110041100411004110081100811008110081100c1100c1101411,
        0x200001a0001700015000130001300412004120001200411004110041100411004110041100411]))
        (by decide +kernel)

theorem rowBound6542 : RowSum cellPiece68 2624 2656 0x1ffffffffffffffffffffffb480bb
    0x200000000000000000000004b7f56 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1558 72)
    (hints := (join 320
        [0xa5000a5000a5000a5000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4,
        0xaf000ab000a8000a7000a6000a6000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5]))
        (by decide +kernel)

theorem rowBound6543 : RowSum cellPiece68 2656 2688 0x1ffffffffffffffffffffffb48990
    0x200000000000000000000004b882b :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 34)
    (hints := (join 320
        [0x41100411004110041100411004110041100411008110081100811008110081100c110101101411,
        0x200001a0001700015000130001300013004120001200012004110041100411004110041100411]))
        (by decide +kernel)

theorem rowBound6544 : RowSum cellPiece68 2688 2720 0x1ffffffffffffffffffffffb480bc
    0x200000000000000000000004b7f57 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1558 72)
    (hints := (join 320
        [0xa5000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4,
        0xaf000ab000a8000a7000a6000a6000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5]))
        (by decide +kernel)

theorem rowBound6545 : RowSum cellPiece68 2720 2752 0x1ffffffffffffffffffffffb489cd
    0x200000000000000000000004b8868 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 34)
    (hints := (join 320
        [0x41100411004110041100411004110041100411008110081100811008110081100c110101101411,
        0x200001a0001700015000140001300013004120001200012000120001200411004110041100411]))
        (by decide +kernel)

theorem rowBound6546 : RowSum cellPiece68 2752 2784 0x1ffffffffffffffffffffffb480bd
    0x200000000000000000000004b7f58 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1558 72)
    (hints := (join 320
        [0xa4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4,
        0xaf000aa000a8000a7000a6000a5000a5000a5000a5000a5000a5000a5000a5000a4000a4000a4]))
        (by decide +kernel)

theorem rowBound6547 : RowSum cellPiece68 2784 2816 0x1ffffffffffffffffffffffb48a0b
    0x200000000000000000000004b88a6 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 34)
    (hints := (join 320
        [0x41100411004110041100411004110041100411008110081100811008110081100c110101101411,
        0x200001a0001700015000140001300013004120001200012000120001200012000120041100411]))
        (by decide +kernel)

theorem rowBound6548 : RowSum cellPiece68 2816 2848 0x1ffffffffffffffffffffffb480bf
    0x200000000000000000000004b7f5a :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1558 72)
    (hints := (join 320
        [0xa4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4,
        0xaf000aa000a8000a6000a6000a5000a5000a5000a4000a4000a4000a4000a4000a4000a4000a4]))
        (by decide +kernel)

theorem rowBound6549 : RowSum cellPiece68 2848 2880 0x1ffffffffffffffffffffffb48a49
    0x200000000000000000000004b88e4 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 34)
    (hints := (join 320
        [0x12000120001200012000120001200411004110081100811008110081100c1100c110101101411,
        0x200001a0001700015000140001300013000130001200012000120001200012000120001200012]))
        (by decide +kernel)

theorem rowBound6550 : RowSum cellPiece68 2880 2912 0x1ffffffffffffffffffffffb480c0
    0x200000000000000000000004b7f5b :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1557 72)
    (hints := (join 320
        [0xa4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4,
        0xaf000aa000a8000a6000a5000a5000a5000a4000a4000a4000a4000a4000a4000a4000a4000a4]))
        (by decide +kernel)

theorem rowBound6551 : RowSum cellPiece68 2912 2944 0x1ffffffffffffffffffffffb48a89
    0x200000000000000000000004b8924 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 34)
    (hints := (join 320
        [0x12000120001200012000120001200012000120041200412008110081100c1100c110101101411,
        0x200001a0001700015000140001300013000130041200012000120001200012000120001200012]))
        (by decide +kernel)

theorem rowBound6552 : RowSum cellPiece68 2944 2976 0x1ffffffffffffffffffffffb480c2
    0x200000000000000000000004b7f5d :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1557 72)
    (hints := (join 320
        [0xa4000a4000a4000a4000a4000a4000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3,
        0xaf000aa000a8000a6000a5000a5000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4]))
        (by decide +kernel)

theorem rowBound6553 : RowSum cellPiece68 2976 3008 0x1ffffffffffffffffffffffb48ac9
    0x200000000000000000000004b8964 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 34)
    (hints := (join 320
        [0x120001200012000120001200012000120041200412004120041200412008120081200c1201012,
        0x200001a0001700015000140001400013000130001300012000120001200012000120001200012]))
        (by decide +kernel)

theorem rowBound6554 : RowSum cellPiece68 3008 3040 0x1ffffffffffffffffffffffb480c4
    0x200000000000000000000004b7f5f :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1557 72)
    (hints := (join 320
        [0xa4000a4000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3,
        0xae000aa000a7000a6000a5000a5000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4]))
        (by decide +kernel)

theorem rowBound6555 : RowSum cellPiece68 3040 3072 0x1ffffffffffffffffffffffb48b09
    0x200000000000000000000004b89a4 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 34)
    (hints := (join 320
        [0x120001200012000120001200012000120041200412004120041200412008120081200c1201012,
        0x200001a0001700015000140001400013000130001300012000120001200012000120001200012]))
        (by decide +kernel)

theorem rowBound6556 : RowSum cellPiece68 3072 3104 0x1ffffffffffffffffffffffb480c6
    0x200000000000000000000004b7f61 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1556 72)
    (hints := (join 320
        [0xa3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3,
        0xae000a9000a7000a6000a5000a4000a4000a4000a4000a4000a4000a4000a4000a4000a3000a3]))
        (by decide +kernel)

theorem rowBound6557 : RowSum cellPiece68 3104 3136 0x1ffffffffffffffffffffffb48b4b
    0x200000000000000000000004b89e6 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 34)
    (hints := (join 320
        [0x120001200012000120001200012000120041200412004120041200412008120081200c1201012,
        0x200001a0001700015000140001400013000130001300013000130001200012000120001200012]))
        (by decide +kernel)

theorem rowBound6558 : RowSum cellPiece68 3136 3168 0x1ffffffffffffffffffffffb480c9
    0x200000000000000000000004b7f64 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1556 72)
    (hints := (join 320
        [0xa3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3,
        0xae000a9000a7000a5000a5000a4000a4000a4000a3000a3000a3000a3000a3000a3000a3000a3]))
        (by decide +kernel)

theorem rowBound6559 : RowSum cellPiece68 3168 3200 0x1ffffffffffffffffffffffb48b8d
    0x200000000000000000000004b8a28 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 34)
    (hints := (join 320
        [0x120001200012000120001200012004120041200412004120041200412008120081200c1201012,
        0x200001a0001700016000140001400014000130001300013000130001300013000120001200012]))
        (by decide +kernel)

theorem fileBound302 : RowSum cellPiece68 2560 3200 0x27fffffffffffffffffffffa1a6fba
    0x280000000000000000000005e653d6 :=
  ((((rowBound6540.join rowBound6541).join (rowBound6542.join (rowBound6543.join
      rowBound6544))).join ((rowBound6545.join rowBound6546).join (rowBound6547.join
      (rowBound6548.join rowBound6549)))).join (((rowBound6550.join rowBound6551).join
      (rowBound6552.join (rowBound6553.join rowBound6554))).join ((rowBound6555.join
      rowBound6556).join (rowBound6557.join (rowBound6558.join rowBound6559))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
