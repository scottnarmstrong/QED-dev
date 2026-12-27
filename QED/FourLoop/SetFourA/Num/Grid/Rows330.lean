/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 330

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound7059 : RowSum cellPiece70 4123 4154 0x1efffffffffffffffffffffb40c9a
    0x1f0000000000000000000004bf37d :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x16000160001600016000150001500015000150001500015000150001500015000150041500815,
        0x220001c0001a000180001800017000170001700016000160001600016000160001600016]))
        (by decide +kernel)

theorem rowBound7060 : RowSum cellPiece70 4154 4185 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 464 970 1640 76)
    (hints := (join 320
        [0xac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ab000ab000ab000ab000ab000ab,
        0xb7000b2000af000ae000ad000ad000ad000ac000ac000ac000ac000ac000ac000ac000ac]))
        (by decide +kernel)

theorem rowBound7061 : RowSum cellPiece70 4185 4216 0x1efffffffffffffffffffffb40c9a
    0x1f0000000000000000000004bf37d :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x16000160001600016000160001600016000160001600016000160001600015000150041500815,
        0x220001c0001a000190001800017000170001700016000160001600016000160001600016]))
        (by decide +kernel)

theorem rowBound7062 : RowSum cellPiece70 4216 4247 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 464 970 1639 76)
    (hints := (join 320
        [0xac000ac000ac000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab,
        0xb6000b1000af000ae000ad000ad000ac000ac000ac000ac000ac000ac000ac000ac000ac]))
        (by decide +kernel)

theorem rowBound7063 : RowSum cellPiece70 4247 4278 0x1efffffffffffffffffffffb40c9a
    0x1f0000000000000000000004bf37d :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x16000160001600016000160001600016000160001600016000160001600016000160001600416,
        0x220001d0001a000190001800018000170001700017000170001700017000170001600016]))
        (by decide +kernel)

theorem rowBound7064 : RowSum cellPiece70 4278 4309 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 464 970 1639 76)
    (hints := (join 320
        [0xab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab,
        0xb6000b1000af000ad000ad000ac000ac000ac000ac000ac000ac000ac000ac000ab000ab]))
        (by decide +kernel)

theorem rowBound7065 : RowSum cellPiece70 4309 4340 0x1efffffffffffffffffffffb40c9b
    0x1f0000000000000000000004bf37e :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x17000170001600016000160001600016000160001600016000160001600016000160001600416,
        0x220001d0001b000190001800018000180001700017000170001700017000170001700017]))
        (by decide +kernel)

theorem rowBound7066 : RowSum cellPiece70 4340 4371 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 464 970 1639 76)
    (hints := (join 320
        [0xab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab,
        0xb6000b1000af000ad000ac000ac000ac000ab000ab000ab000ab000ab000ab000ab000ab]))
        (by decide +kernel)

theorem rowBound7067 : RowSum cellPiece70 4371 4402 0x1efffffffffffffffffffffb40c9b
    0x1f0000000000000000000004bf37e :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x17000170001700017000170001700016000160001600016000160001600016000160001600416,
        0x220001d0001b000190001800018000180001700017000170001700017000170001700017]))
        (by decide +kernel)

theorem rowBound7068 : RowSum cellPiece70 4402 4433 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 464 970 1638 76)
    (hints := (join 320
        [0xab000ab000ab000ab000ab000ab000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa,
        0xb5000b1000ae000ad000ac000ac000ab000ab000ab000ab000ab000ab000ab000ab000ab]))
        (by decide +kernel)

theorem rowBound7069 : RowSum cellPiece70 4433 4464 0x1efffffffffffffffffffffb40c9b
    0x1f0000000000000000000004bf37e :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x17000170001700017000170001700017000170001700017000170001700017000170001700017,
        0x230001d0001b0001a0001900018000180001800018000180001800017000170001700017]))
        (by decide +kernel)

theorem rowBound7070 : RowSum cellPiece70 4464 4495 0x1efffffffffffffffffffffb40c90
    0x1f0000000000000000000004bf373 :=
  rowCheck_sound constants272_valid (E := rowFormat 464 970 1638 76)
    (hints := (join 320
        [0xaa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa,
        0xb5000b0000ae000ad000ac000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab]))
        (by decide +kernel)

theorem rowBound7071 : RowSum cellPiece70 4495 4526 0x1efffffffffffffffffffffb40c9b
    0x1f0000000000000000000004bf37e :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x17000170001700017000170001700017000170001700017000170001700017000170001700017,
        0x230001e0001b0001a0001900019000180001800018000180001800018000180001800017]))
        (by decide +kernel)

theorem rowBound7072 : RowSum cellPiece70 4526 4557 0x1efffffffffffffffffffffb40c90
    0x1f0000000000000000000004bf373 :=
  rowCheck_sound constants272_valid (E := rowFormat 464 970 1638 76)
    (hints := (join 320
        [0xaa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa,
        0xb5000b0000ae000ac000ac000ab000ab000ab000aa000aa000aa000aa000aa000aa000aa]))
        (by decide +kernel)

theorem rowBound7073 : RowSum cellPiece70 4557 4588 0x1efffffffffffffffffffffb40c9b
    0x1f0000000000000000000004bf37e :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x18000180001800017000170001700017000170001700017000170001700017000170001700017,
        0x230001e0001c0001a0001900019000190001800018000180001800018000180001800018]))
        (by decide +kernel)

theorem rowBound7074 : RowSum cellPiece70 4588 4619 0x1efffffffffffffffffffffb40c90
    0x1f0000000000000000000004bf373 :=
  rowCheck_sound constants272_valid (E := rowFormat 464 970 1637 76)
    (hints := (join 320
        [0xaa000aa000aa000aa000aa000aa000aa000aa000aa000aa000a9000a9000a9000a9000a9000a9,
        0xb5000b0000ad000ac000ab000ab000ab000aa000aa000aa000aa000aa000aa000aa000aa]))
        (by decide +kernel)

theorem rowBound7075 : RowSum cellPiece70 4619 4650 0x1efffffffffffffffffffffb40c9b
    0x1f0000000000000000000004bf37e :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x18000180001800018000180001800018000180001800018000180001800018000170001700017,
        0x230001e0001c0001a0001a00019000190001900018000180001800018000180001800018]))
        (by decide +kernel)

theorem rowBound7076 : RowSum cellPiece70 4650 4681 0x1efffffffffffffffffffffb40c90
    0x1f0000000000000000000004bf373 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1661 77)
    (hints := (join 320
        [0xaa000aa000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9,
        0xb4000af000ad000ac000ab000ab000aa000aa000aa000aa000aa000aa000aa000aa000aa]))
        (by decide +kernel)

theorem rowBound7077 : RowSum cellPiece70 4681 4712 0x1efffffffffffffffffffffb40c9c
    0x1f0000000000000000000004bf37f :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x18000180001800018000180001800018000180001800018000180001800018000180001800018,
        0x230001e0001c0001b0001a00019000190001900019000190001900019000180001800018]))
        (by decide +kernel)

theorem fileBound330 : RowSum cellPiece70 4123 4712 0x24cffffffffffffffffffffa5cef17
    0x24d000000000000000000005a311f0 :=
  ((((rowBound7059.join rowBound7060).join (rowBound7061.join rowBound7062)).join
      ((rowBound7063.join rowBound7064).join (rowBound7065.join (rowBound7066.join
      rowBound7067)))).join (((rowBound7068.join rowBound7069).join (rowBound7070.join
      (rowBound7071.join rowBound7072))).join ((rowBound7073.join rowBound7074).join
      (rowBound7075.join (rowBound7076.join rowBound7077))))).round (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
