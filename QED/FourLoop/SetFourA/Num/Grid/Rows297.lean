/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 67, part 297

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6454 : RowSum cellPiece67 1088 1120 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1590 73)
    (hints := (join 320
        [0xab000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa000aa,
        0xb5000b1000ae000ad000ac000ac000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab]))
        (by decide +kernel)

theorem rowBound6455 : RowSum cellPiece67 1120 1152 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1592 73)
    (hints := (join 320
        [0xac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac,
        0xb7000b2000b0000ae000ae000ad000ad000ad000ac000ac000ac000ac000ac000ac000ac000ac]))
        (by decide +kernel)

theorem rowBound6456 : RowSum cellPiece67 1152 1184 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1590 73)
    (hints := (join 320
        [0xab000ab000ab000ab000ab000ab000ab000aa000aa000aa000aa000aa000aa000aa000aa000aa,
        0xb6000b1000af000ad000ac000ac000ac000ab000ab000ab000ab000ab000ab000ab000ab000ab]))
        (by decide +kernel)

theorem rowBound6457 : RowSum cellPiece67 1184 1216 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1592 73)
    (hints := (join 320
        [0xac000ac000ac000ac000ac000ac000ac000ac000ab000ab000ab000ab000ab000ab000ab000ab,
        0xb7000b2000b0000ae000ad000ad000ad000ac000ac000ac000ac000ac000ac000ac000ac000ac]))
        (by decide +kernel)

theorem rowBound6458 : RowSum cellPiece67 1216 1248 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1591 73)
    (hints := (join 320
        [0xab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab,
        0xb6000b1000af000ad000ad000ac000ac000ac000ab000ab000ab000ab000ab000ab000ab000ab]))
        (by decide +kernel)

theorem rowBound6459 : RowSum cellPiece67 1248 1280 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1591 73)
    (hints := (join 320
        [0xab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab,
        0xb6000b1000af000ae000ad000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac000ac]))
        (by decide +kernel)

theorem fileBound297 : RowSum cellPiece67 1088 1280 0xbfffffffffffffffffffffe3b0432
    0xc0000000000000000000001c4fbd4 :=
  ((rowBound6454.join (rowBound6455.join rowBound6456)).join (rowBound6457.join (rowBound6458.join
      rowBound6459))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
