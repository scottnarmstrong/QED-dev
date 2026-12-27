/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 68, part 305

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6600 : RowSum cellPiece68 4480 4512 0x1ffffffffffffffffffffffb481d7
    0x200000000000000000000004b8072 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1549 72)
    (hints := (join 320
        [0x9e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e,
        0xa9000a4000a2000a00009f0009f0009f0009e0009e0009e0009e0009e0009e0009e0009e0009e]))
        (by decide +kernel)

theorem rowBound6601 : RowSum cellPiece68 4512 4544 0x1ffffffffffffffffffffffb49112
    0x200000000000000000000004b8fad :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x17000170001700017000170001700016000160001600016000160001600016000160001600416,
        0x230001d0001b0001a000190001800018000180001700017000170001700017000170001700017]))
        (by decide +kernel)

theorem rowBound6602 : RowSum cellPiece68 4544 4576 0x1ffffffffffffffffffffffb481fd
    0x200000000000000000000004b8098 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1549 72)
    (hints := (join 320
        [0x9e0009e0009e0009e0009e0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d,
        0xa9000a4000a2000a00009f0009f0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e]))
        (by decide +kernel)

theorem rowBound6603 : RowSum cellPiece68 4576 4608 0x1ffffffffffffffffffffffb49152
    0x200000000000000000000004b8fed :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x17000170001700017000170001700017000170001700017000170001700017000170001700017,
        0x230001e0001b0001a000190001800018000180001800018000180001700017000170001700017]))
        (by decide +kernel)

theorem rowBound6604 : RowSum cellPiece68 4608 4640 0x1ffffffffffffffffffffffb48227
    0x200000000000000000000004b80c2 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1549 72)
    (hints := (join 320
        [0x9d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d,
        0xa8000a3000a1000a00009f0009f0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e]))
        (by decide +kernel)

theorem rowBound6605 : RowSum cellPiece68 4640 4672 0x1ffffffffffffffffffffffb49191
    0x200000000000000000000004b902c :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x17000170001700017000170001700017000170001700017000170001700017000170001700017,
        0x230001e0001c0001a000190001900018000180001800018000180001800018000180001800017]))
        (by decide +kernel)

theorem rowBound6606 : RowSum cellPiece68 4672 4704 0x1ffffffffffffffffffffffb48257
    0x200000000000000000000004b80f2 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1524 71)
    (hints := (join 320
        [0x9d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d,
        0xa8000a3000a10009f0009f0009e0009e0009e0009d0009d0009d0009d0009d0009d0009d0009d]))
        (by decide +kernel)

theorem rowBound6607 : RowSum cellPiece68 4704 4736 0x1ffffffffffffffffffffffb491d0
    0x200000000000000000000004b906b :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x18000180001800017000170001700017000170001700017000170001700017000170001700017,
        0x230001e0001c0001a000190001900019000180001800018000180001800018000180001800018]))
        (by decide +kernel)

theorem rowBound6608 : RowSum cellPiece68 4736 4768 0x1ffffffffffffffffffffffb4828c
    0x200000000000000000000004b8127 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1524 71)
    (hints := (join 320
        [0x9d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d0009c0009c0009c0009c,
        0xa8000a3000a10009f0009e0009e0009e0009d0009d0009d0009d0009d0009d0009d0009d0009d]))
        (by decide +kernel)

theorem rowBound6609 : RowSum cellPiece68 4768 4800 0x1ffffffffffffffffffffffb4920e
    0x200000000000000000000004b90a9 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x18000180001800018000180001800018000180001800018000180001800018000180001700417,
        0x230001e0001c0001b0001a0001900019000190001800018000180001800018000180001800018]))
        (by decide +kernel)

theorem rowBound6610 : RowSum cellPiece68 4800 4832 0x1ffffffffffffffffffffffb482c7
    0x200000000000000000000004b8162 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1523 71)
    (hints := (join 320
        [0x9d0009d0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c,
        0xa7000a3000a00009f0009e0009e0009d0009d0009d0009d0009d0009d0009d0009d0009d0009d]))
        (by decide +kernel)

theorem rowBound6611 : RowSum cellPiece68 4832 4864 0x1ffffffffffffffffffffffb4924b
    0x200000000000000000000004b90e6 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x18000180001800018000180001800018000180001800018000180001800018000180001800018,
        0x230001f0001c0001b0001a0001a00019000190001900019000190001900019000180001800018]))
        (by decide +kernel)

theorem rowBound6612 : RowSum cellPiece68 4864 4896 0x1ffffffffffffffffffffffb48308
    0x200000000000000000000004b81a3 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1523 71)
    (hints := (join 320
        [0x9c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c,
        0xa7000a2000a00009f0009e0009d0009d0009d0009c0009d0009d0009d0009c0009c0009c0009c]))
        (by decide +kernel)

theorem rowBound6613 : RowSum cellPiece68 4896 4928 0x1ffffffffffffffffffffffb49288
    0x200000000000000000000004b9123 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x19000180001800018000180001800018000180001800018000180001800018000180001800018,
        0x240001f0001d0001b0001a0001a00019000190001900019000190001900019000190001900019]))
        (by decide +kernel)

theorem rowBound6614 : RowSum cellPiece68 4928 4960 0x1ffffffffffffffffffffffb48350
    0x200000000000000000000004b81eb :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1523 71)
    (hints := (join 320
        [0x9c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c,
        0xa7000a2000a00009e0009d0009d0009d0009c0009c0009c0009c0009c0009c0009c0009c0009c]))
        (by decide +kernel)

theorem rowBound6615 : RowSum cellPiece68 4960 4992 0x1ffffffffffffffffffffffb492c4
    0x200000000000000000000004b915f :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x19000190001900019000190001900019000180001800018000180001800018000180001800018,
        0x240001f0001d0001b0001a0001a0001a000190001900019000190001900019000190001900019]))
        (by decide +kernel)

theorem rowBound6616 : RowSum cellPiece68 4992 5024 0x1ffffffffffffffffffffffb4839f
    0x200000000000000000000004b823a :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1522 71)
    (hints := (join 320
        [0x9c0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa6000a20009f0009e0009d0009d0009c0009c0009c0009c0009c0009c0009c0009c0009c0009c]))
        (by decide +kernel)

theorem rowBound6617 : RowSum cellPiece68 5024 5056 0x1ffffffffffffffffffffffb49300
    0x200000000000000000000004b919b :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x19000190001900019000190001900019000190001900019000190001900019000190001900019,
        0x240001f0001d0001c0001b0001a0001a0001a0001a0001a0001a0001900019000190001900019]))
        (by decide +kernel)

theorem rowBound6618 : RowSum cellPiece68 5056 5088 0x1ffffffffffffffffffffffb483f6
    0x200000000000000000000004b8291 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1522 71)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa6000a10009f0009e0009d0009c0009c0009c0009c0009c0009c0009c0009c0009c0009b0009b]))
        (by decide +kernel)

theorem rowBound6619 : RowSum cellPiece68 5088 5120 0x1ffffffffffffffffffffffb4933a
    0x200000000000000000000004b91d5 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x19000190001900019000190001900019000190001900019000190001900019000190001900019,
        0x25000200001e0001c0001b0001b0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a]))
        (by decide +kernel)

theorem fileBound305 : RowSum cellPiece68 4480 5120 0x27fffffffffffffffffffffa1ad136
    0x280000000000000000000005e6b552 :=
  ((((rowBound6600.join rowBound6601).join (rowBound6602.join (rowBound6603.join
      rowBound6604))).join ((rowBound6605.join rowBound6606).join (rowBound6607.join
      (rowBound6608.join rowBound6609)))).join (((rowBound6610.join rowBound6611).join
      (rowBound6612.join (rowBound6613.join rowBound6614))).join ((rowBound6615.join
      rowBound6616).join (rowBound6617.join (rowBound6618.join rowBound6619))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
