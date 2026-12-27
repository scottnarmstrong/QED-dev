/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 68, part 304

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6580 : RowSum cellPiece68 3840 3872 0x1ffffffffffffffffffffffb48107
    0x200000000000000000000004b7fa2 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1553 72)
    (hints := (join 320
        [0xa1000a1000a1000a1000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0,
        0xab000a7000a4000a3000a2000a2000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1]))
        (by decide +kernel)

theorem rowBound6581 : RowSum cellPiece68 3872 3904 0x1ffffffffffffffffffffffb48e78
    0x200000000000000000000004b8d13 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x14000140001400014000140001400014000140001400014000140001400014004140041400c14,
        0x210001b0001900017000160001600016000150001500015000150001500015000150001500014]))
        (by decide +kernel)

theorem rowBound6582 : RowSum cellPiece68 3904 3936 0x1ffffffffffffffffffffffb48113
    0x200000000000000000000004b7fae :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1553 72)
    (hints := (join 320
        [0xa0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0,
        0xab000a6000a4000a3000a2000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1000a1]))
        (by decide +kernel)

theorem rowBound6583 : RowSum cellPiece68 3936 3968 0x1ffffffffffffffffffffffb48ebc
    0x200000000000000000000004b8d57 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x14000140001400014000140001400014000140001400014000140001400014004140041400c14,
        0x210001b0001900018000160001600016000150001500015000150001500015000150001500015]))
        (by decide +kernel)

theorem rowBound6584 : RowSum cellPiece68 3968 4000 0x1ffffffffffffffffffffffb4811f
    0x200000000000000000000004b7fba :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1552 72)
    (hints := (join 320
        [0xa0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0,
        0xab000a6000a4000a2000a2000a1000a1000a1000a0000a0000a0000a0000a0000a0000a0000a0]))
        (by decide +kernel)

theorem rowBound6585 : RowSum cellPiece68 4000 4032 0x1ffffffffffffffffffffffb48f00
    0x200000000000000000000004b8d9b :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x15000150001500014000140001400014000140001400014000140001400014004140041400c14,
        0x220001c0001900018000170001600016000160001500015000150001500015000150001500015]))
        (by decide +kernel)

theorem rowBound6586 : RowSum cellPiece68 4032 4064 0x1ffffffffffffffffffffffb4812e
    0x200000000000000000000004b7fc9 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1552 72)
    (hints := (join 320
        [0xa0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0,
        0xab000a6000a4000a2000a1000a1000a1000a0000a0000a0000a0000a0000a0000a0000a0000a0]))
        (by decide +kernel)

theorem rowBound6587 : RowSum cellPiece68 4064 4096 0x1ffffffffffffffffffffffb48f44
    0x200000000000000000000004b8ddf :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x15000150001500015000150001500015000150001500014000140001400014004140081400c14,
        0x220001c0001900018000170001700016000160001600016000160001500015000150001500015]))
        (by decide +kernel)

theorem rowBound6588 : RowSum cellPiece68 4096 4128 0x1ffffffffffffffffffffffb4813e
    0x200000000000000000000004b7fd9 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1552 72)
    (hints := (join 320
        [0xa0000a0000a0000a00009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f,
        0xaa000a6000a3000a2000a1000a1000a0000a0000a0000a0000a0000a0000a0000a0000a0000a0]))
        (by decide +kernel)

theorem rowBound6589 : RowSum cellPiece68 4128 4160 0x1ffffffffffffffffffffffb48f87
    0x200000000000000000000004b8e22 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 34)
    (hints := (join 320
        [0x15000150001500015000150001500015000150001500015000150001500015000150041500815,
        0x220001c0001a00018000170001700016000160001600016000160001600016000160001500015]))
        (by decide +kernel)

theorem rowBound6590 : RowSum cellPiece68 4160 4192 0x1ffffffffffffffffffffffb48151
    0x200000000000000000000004b7fec :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1551 72)
    (hints := (join 320
        [0x9f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f,
        0xaa000a5000a3000a2000a1000a0000a0000a0000a0000a0000a0000a0000a0000a0000a00009f]))
        (by decide +kernel)

theorem rowBound6591 : RowSum cellPiece68 4192 4224 0x1ffffffffffffffffffffffb48fca
    0x200000000000000000000004b8e65 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 34)
    (hints := (join 320
        [0x15000150001500015000150001500015000150001500015000150001500015000150041500815,
        0x220001c0001a00018000170001700017000160001600016000160001600016000160001600016]))
        (by decide +kernel)

theorem rowBound6592 : RowSum cellPiece68 4224 4256 0x1ffffffffffffffffffffffb48165
    0x200000000000000000000004b8000 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1551 72)
    (hints := (join 320
        [0x9f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f,
        0xaa000a5000a3000a1000a1000a0000a0000a00009f0009f0009f0009f0009f0009f0009f0009f]))
        (by decide +kernel)

theorem rowBound6593 : RowSum cellPiece68 4256 4288 0x1ffffffffffffffffffffffb4900c
    0x200000000000000000000004b8ea7 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 34)
    (hints := (join 320
        [0x16000160001600016000150001500015000150001500015000150001500015000150041500815,
        0x220001c0001a00019000180001700017000170001600016000160001600016000160001600016]))
        (by decide +kernel)

theorem rowBound6594 : RowSum cellPiece68 4288 4320 0x1ffffffffffffffffffffffb4817d
    0x200000000000000000000004b8018 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1550 72)
    (hints := (join 320
        [0x9f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009f0009e0009e0009e0009e0009e,
        0xaa000a5000a3000a1000a0000a0000a00009f0009f0009f0009f0009f0009f0009f0009f0009f]))
        (by decide +kernel)

theorem rowBound6595 : RowSum cellPiece68 4320 4352 0x1ffffffffffffffffffffffb4904f
    0x200000000000000000000004b8eea :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 34)
    (hints := (join 320
        [0x16000160001600016000160001600016000160001600016000160001600016000150041500815,
        0x220001d0001a00019000180001700017000170001700016000160001600016000160001600016]))
        (by decide +kernel)

theorem rowBound6596 : RowSum cellPiece68 4352 4384 0x1ffffffffffffffffffffffb48198
    0x200000000000000000000004b8033 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1550 72)
    (hints := (join 320
        [0x9f0009f0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e,
        0xa9000a5000a2000a1000a0000a00009f0009f0009f0009f0009f0009f0009f0009f0009f0009f]))
        (by decide +kernel)

theorem rowBound6597 : RowSum cellPiece68 4384 4416 0x1ffffffffffffffffffffffb49090
    0x200000000000000000000004b8f2b :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 34)
    (hints := (join 320
        [0x16000160001600016000160001600016000160001600016000160001600016000160001600416,
        0x220001d0001b00019000180001800017000170001700017000170001700017000170001600016]))
        (by decide +kernel)

theorem rowBound6598 : RowSum cellPiece68 4416 4448 0x1ffffffffffffffffffffffb481b5
    0x200000000000000000000004b8050 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1550 72)
    (hints := (join 320
        [0x9e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e0009e,
        0xa9000a4000a2000a1000a00009f0009f0009f0009f0009f0009f0009f0009f0009e0009e0009e]))
        (by decide +kernel)

theorem rowBound6599 : RowSum cellPiece68 4448 4480 0x1ffffffffffffffffffffffb490d1
    0x200000000000000000000004b8f6c :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 34)
    (hints := (join 320
        [0x17000160001600016000160001600016000160001600016000160001600016000160001600416,
        0x220001d0001b00019000180001800018000170001700017000170001700017000170001700017]))
        (by decide +kernel)

theorem fileBound304 : RowSum cellPiece68 3840 4480 0x27fffffffffffffffffffffa1aa9aa
    0x280000000000000000000005e68dc6 :=
  ((((rowBound6580.join rowBound6581).join (rowBound6582.join (rowBound6583.join
      rowBound6584))).join ((rowBound6585.join rowBound6586).join (rowBound6587.join
      (rowBound6588.join rowBound6589)))).join (((rowBound6590.join rowBound6591).join
      (rowBound6592.join (rowBound6593.join rowBound6594))).join ((rowBound6595.join
      rowBound6596).join (rowBound6597.join (rowBound6598.join rowBound6599))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
