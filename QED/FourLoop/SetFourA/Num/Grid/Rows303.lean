/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 68, part 303

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6560 : RowSum cellPiece68 3200 3232 0x1ffffffffffffffffffffffb480cb
    0x200000000000000000000004b7f66 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1556 72)
    (hints := (join 320
        [0xa3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3,
        0xae000a9000a7000a5000a4000a4000a4000a3000a3000a3000a3000a3000a3000a3000a3000a3]))
        (by decide +kernel)

theorem rowBound6561 : RowSum cellPiece68 3232 3264 0x1ffffffffffffffffffffffb48bcf
    0x200000000000000000000004b8a6a :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 34)
    (hints := (join 320
        [0x120001200012000120001200012004120041200412004120041200412008120081200c1201012,
        0x210001a0001700016000150001400014000130001300013000130001300013000130001300012]))
        (by decide +kernel)

theorem rowBound6562 : RowSum cellPiece68 3264 3296 0x1ffffffffffffffffffffffb480cf
    0x200000000000000000000004b7f6a :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1555 72)
    (hints := (join 320
        [0xa3000a3000a3000a3000a3000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2,
        0xae000a9000a7000a5000a4000a4000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3]))
        (by decide +kernel)

theorem rowBound6563 : RowSum cellPiece68 3296 3328 0x1ffffffffffffffffffffffb48c12
    0x200000000000000000000004b8aad :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 34)
    (hints := (join 320
        [0x120001200012000120001200412004120041200412004120041200412008120081200c1201012,
        0x210001a0001700016000150001400014000140001300013000130001300013000130001300013]))
        (by decide +kernel)

theorem rowBound6564 : RowSum cellPiece68 3328 3360 0x1ffffffffffffffffffffffb480d2
    0x200000000000000000000004b7f6d :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1555 72)
    (hints := (join 320
        [0xa3000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2,
        0xad000a9000a6000a5000a4000a4000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3]))
        (by decide +kernel)

theorem rowBound6565 : RowSum cellPiece68 3360 3392 0x1ffffffffffffffffffffffb48c55
    0x200000000000000000000004b8af0 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 34)
    (hints := (join 320
        [0x130001300013000130001300013000130001300412004120041200812008120081200c1201012,
        0x210001a0001800016000150001400014000140001300013000130001300013000130001300013]))
        (by decide +kernel)

theorem rowBound6566 : RowSum cellPiece68 3392 3424 0x1ffffffffffffffffffffffb480d6
    0x200000000000000000000004b7f71 :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1579 73)
    (hints := (join 320
        [0xa2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2,
        0xad000a8000a6000a5000a4000a3000a3000a3000a3000a3000a3000a3000a3000a2000a2000a2]))
        (by decide +kernel)

theorem rowBound6567 : RowSum cellPiece68 3424 3456 0x1ffffffffffffffffffffffb48c99
    0x200000000000000000000004b8b34 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x13000130001300013000130001300013000130001300013000130041300413004130081300c13,
        0x210001a0001800016000150001500014000140001400013000130001300013000130001300013]))
        (by decide +kernel)

theorem rowBound6568 : RowSum cellPiece68 3456 3488 0x1ffffffffffffffffffffffb480db
    0x200000000000000000000004b7f76 :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1579 73)
    (hints := (join 320
        [0xa2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2,
        0xad000a8000a6000a4000a3000a3000a3000a3000a2000a2000a2000a2000a2000a2000a2000a2]))
        (by decide +kernel)

theorem rowBound6569 : RowSum cellPiece68 3488 3520 0x1ffffffffffffffffffffffb48cdd
    0x200000000000000000000004b8b78 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x13000130001300013000130001300013000130001300013000130041300413004130081300c13,
        0x210001a0001800016000150001500014000140001400014000140001400013000130001300013]))
        (by decide +kernel)

theorem rowBound6570 : RowSum cellPiece68 3520 3552 0x1ffffffffffffffffffffffb480e0
    0x200000000000000000000004b7f7b :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1578 73)
    (hints := (join 320
        [0xa2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a1000a1000a1000a1000a1,
        0xad000a8000a6000a4000a3000a3000a3000a2000a2000a2000a2000a2000a2000a2000a2000a2]))
        (by decide +kernel)

theorem rowBound6571 : RowSum cellPiece68 3552 3584 0x1ffffffffffffffffffffffb48d22
    0x200000000000000000000004b8bbd :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x13000130001300013000130001300013000130001300013000130041300413004130081300c13,
        0x210001b0001800016000150001500015000140001400014000140001400014000140001300013]))
        (by decide +kernel)

theorem rowBound6572 : RowSum cellPiece68 3584 3616 0x1ffffffffffffffffffffffb480e6
    0x200000000000000000000004b7f81 :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1578 73)
    (hints := (join 320
        [0xa2000a2000a2000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1,
        0xac000a8000a5000a4000a3000a3000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2]))
        (by decide +kernel)

theorem rowBound6573 : RowSum cellPiece68 3616 3648 0x1ffffffffffffffffffffffb48d66
    0x200000000000000000000004b8c01 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x13000130001300013000130001300013000130001300013000130041300413004130081300c13,
        0x210001b0001800017000150001500015000140001400014000140001400014000140001400014]))
        (by decide +kernel)

theorem rowBound6574 : RowSum cellPiece68 3648 3680 0x1ffffffffffffffffffffffb480ed
    0x200000000000000000000004b7f88 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1554 72)
    (hints := (join 320
        [0xa1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1,
        0xac000a7000a5000a4000a3000a2000a2000a2000a2000a2000a2000a2000a2000a2000a2000a1]))
        (by decide +kernel)

theorem rowBound6575 : RowSum cellPiece68 3680 3712 0x1ffffffffffffffffffffffb48daa
    0x200000000000000000000004b8c45 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x14000130001300013000130001300013000130001300013004130041300413008130081300c13,
        0x210001b0001800017000160001500015000150001400014000140001400014000140001400014]))
        (by decide +kernel)

theorem rowBound6576 : RowSum cellPiece68 3712 3744 0x1ffffffffffffffffffffffb480f5
    0x200000000000000000000004b7f90 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1554 72)
    (hints := (join 320
        [0xa1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1,
        0xac000a7000a5000a3000a3000a2000a2000a2000a1000a1000a1000a1000a1000a1000a1000a1]))
        (by decide +kernel)

theorem rowBound6577 : RowSum cellPiece68 3744 3776 0x1ffffffffffffffffffffffb48def
    0x200000000000000000000004b8c8a :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x14000140001400014000130001300013000130001300013004130041300413008130081300c13,
        0x210001b0001800017000160001500015000150001500014000140001400014000140001400014]))
        (by decide +kernel)

theorem rowBound6578 : RowSum cellPiece68 3776 3808 0x1ffffffffffffffffffffffb480fe
    0x200000000000000000000004b7f99 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1553 72)
    (hints := (join 320
        [0xa1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1,
        0xac000a7000a5000a3000a2000a2000a2000a1000a1000a1000a1000a1000a1000a1000a1000a1]))
        (by decide +kernel)

theorem rowBound6579 : RowSum cellPiece68 3808 3840 0x1ffffffffffffffffffffffb48e33
    0x200000000000000000000004b8cce :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x14000140001400014000140001400014000140001400014000140001400413008130081300c13,
        0x210001b0001900017000160001600015000150001500015000150001500015000140001400014]))
        (by decide +kernel)

theorem fileBound303 : RowSum cellPiece68 3200 3840 0x27fffffffffffffffffffffa1a8ac3
    0x280000000000000000000005e66edf :=
  ((((rowBound6560.join rowBound6561).join (rowBound6562.join (rowBound6563.join
      rowBound6564))).join ((rowBound6565.join rowBound6566).join (rowBound6567.join
      (rowBound6568.join rowBound6569)))).join (((rowBound6570.join rowBound6571).join
      (rowBound6572.join (rowBound6573.join rowBound6574))).join ((rowBound6575.join
      rowBound6576).join (rowBound6577.join (rowBound6578.join rowBound6579))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
