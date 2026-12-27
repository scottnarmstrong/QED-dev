/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 329

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound7040 : RowSum cellPiece70 3534 3565 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1667 77)
    (hints := (join 320
        [0xae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae,
        0xb9000b4000b2000b1000b0000af000af000af000af000af000af000af000af000af000af]))
        (by decide +kernel)

theorem rowBound7041 : RowSum cellPiece70 3565 3596 0x1efffffffffffffffffffffb40c98
    0x1f0000000000000000000004bf37b :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x14000140001300013000130001300013000130001300013000130041300413004130081300c13,
        0x210001a00018000170001600015000150001500014000140001400014000140001400014]))
        (by decide +kernel)

theorem rowBound7042 : RowSum cellPiece70 3596 3627 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1667 77)
    (hints := (join 320
        [0xae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae,
        0xb9000b4000b2000b0000b0000af000af000af000ae000ae000ae000ae000ae000ae000ae]))
        (by decide +kernel)

theorem rowBound7043 : RowSum cellPiece70 3627 3658 0x1efffffffffffffffffffffb40c98
    0x1f0000000000000000000004bf37b :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x14000140001400014000130001300013000130001300013000130041300413004130081300c13,
        0x210001b00018000170001600015000150001500014000140001400014000140001400014]))
        (by decide +kernel)

theorem rowBound7044 : RowSum cellPiece70 3658 3689 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1666 77)
    (hints := (join 320
        [0xae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae,
        0xb9000b4000b2000b0000af000af000af000ae000ae000ae000ae000ae000ae000ae000ae]))
        (by decide +kernel)

theorem rowBound7045 : RowSum cellPiece70 3689 3720 0x1efffffffffffffffffffffb40c99
    0x1f0000000000000000000004bf37c :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x14000140001400014000140001400014000140001400014000140001400413008130081300c13,
        0x210001b00019000170001600016000150001500015000150001500015000140001400014]))
        (by decide +kernel)

theorem rowBound7046 : RowSum cellPiece70 3720 3751 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 464 970 1642 76)
    (hints := (join 320
        [0xae000ae000ae000ae000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad,
        0xb8000b4000b1000b0000af000af000ae000ae000ae000ae000ae000ae000ae000ae000ae]))
        (by decide +kernel)

theorem rowBound7047 : RowSum cellPiece70 3751 3782 0x1efffffffffffffffffffffb40c99
    0x1f0000000000000000000004bf37c :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x14000140001400014000140001400014000140001400014000140001400014004140041400814,
        0x210001b00019000170001600016000150001500015000150001500015000150001500014]))
        (by decide +kernel)

theorem rowBound7048 : RowSum cellPiece70 3782 3813 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 464 970 1642 76)
    (hints := (join 320
        [0xad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad,
        0xb8000b3000b1000b0000af000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae]))
        (by decide +kernel)

theorem rowBound7049 : RowSum cellPiece70 3813 3844 0x1efffffffffffffffffffffb40c99
    0x1f0000000000000000000004bf37c :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x15000140001400014000140001400014000140001400014000140001400014004140041400c14,
        0x210001b00019000170001600016000160001500015000150001500015000150001500015]))
        (by decide +kernel)

theorem rowBound7050 : RowSum cellPiece70 3844 3875 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 464 970 1642 76)
    (hints := (join 320
        [0xad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad,
        0xb8000b3000b1000af000af000ae000ae000ae000ad000ad000ad000ad000ad000ad000ad]))
        (by decide +kernel)

theorem rowBound7051 : RowSum cellPiece70 3875 3906 0x1efffffffffffffffffffffb40c99
    0x1f0000000000000000000004bf37c :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x15000150001500015000140001400014000140001400014000140001400014004140041400c14,
        0x210001b00019000180001700016000160001600015000150001500015000150001500015]))
        (by decide +kernel)

theorem rowBound7052 : RowSum cellPiece70 3906 3937 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 464 970 1641 76)
    (hints := (join 320
        [0xad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad,
        0xb8000b3000b1000af000ae000ae000ae000ad000ad000ad000ad000ad000ad000ad000ad]))
        (by decide +kernel)

theorem rowBound7053 : RowSum cellPiece70 3937 3968 0x1efffffffffffffffffffffb40c99
    0x1f0000000000000000000004bf37c :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x15000150001500015000150001500015000150001500014000140001400014004140041400c14,
        0x210001c00019000180001700016000160001600016000160001500015000150001500015]))
        (by decide +kernel)

theorem rowBound7054 : RowSum cellPiece70 3968 3999 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 464 970 1641 76)
    (hints := (join 320
        [0xad000ad000ad000ad000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac,
        0xb7000b3000b0000af000ae000ae000ad000ad000ad000ad000ad000ad000ad000ad000ad]))
        (by decide +kernel)

theorem rowBound7055 : RowSum cellPiece70 3999 4030 0x1efffffffffffffffffffffb40c9a
    0x1f0000000000000000000004bf37d :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x15000150001500015000150001500015000150001500015000150001500015000150001500815,
        0x220001c0001a000180001700017000160001600016000160001600016000160001600015]))
        (by decide +kernel)

theorem rowBound7056 : RowSum cellPiece70 4030 4061 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 464 970 1640 76)
    (hints := (join 320
        [0xac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac,
        0xb7000b2000b0000af000ae000ad000ad000ad000ad000ad000ad000ad000ad000ad000ad]))
        (by decide +kernel)

theorem rowBound7057 : RowSum cellPiece70 4061 4092 0x1efffffffffffffffffffffb40c9a
    0x1f0000000000000000000004bf37d :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x16000150001500015000150001500015000150001500015000150001500015000150041500815,
        0x220001c0001a000180001700017000170001600016000160001600016000160001600016]))
        (by decide +kernel)

theorem rowBound7058 : RowSum cellPiece70 4092 4123 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 464 970 1640 76)
    (hints := (join 320
        [0xac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac,
        0xb7000b2000b0000ae000ad000ad000ad000ac000ac000ac000ac000ac000ac000ac000ac]))
        (by decide +kernel)

theorem fileBound329 : RowSum cellPiece70 3534 4123 0x24cffffffffffffffffffffa5ceef7
    0x24d000000000000000000005a311d0 :=
  ((((rowBound7040.join rowBound7041).join (rowBound7042.join rowBound7043)).join
      ((rowBound7044.join rowBound7045).join (rowBound7046.join (rowBound7047.join
      rowBound7048)))).join (((rowBound7049.join rowBound7050).join (rowBound7051.join
      (rowBound7052.join rowBound7053))).join ((rowBound7054.join rowBound7055).join
      (rowBound7056.join (rowBound7057.join rowBound7058))))).round (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
