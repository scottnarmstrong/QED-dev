/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 69, part 322

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6920 : RowSum cellPiece69 992 1023 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1679 77)
    (hints := (join 320
        [0xb8000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7,
        0xc2000bd000bb000ba000b9000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8]))
        (by decide +kernel)

theorem rowBound6921 : RowSum cellPiece69 1023 1054 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1706 78)
    (hints := (join 320
        [0xb9000b9000b9000b9000b9000b9000b9000b9000b9000b9000b9000b9000b9000b9000b9000b9,
        0xc4000bf000bd000bb000bb000ba000ba000ba000b9000b9000b9000b9000b9000b9000b9]))
        (by decide +kernel)

theorem rowBound6922 : RowSum cellPiece69 1054 1085 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1680 77)
    (hints := (join 320
        [0xb8000b8000b8000b8000b8000b8000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7,
        0xc2000be000bb000ba000b9000b9000b8000b8000b8000b8000b8000b8000b8000b8000b8]))
        (by decide +kernel)

theorem rowBound6923 : RowSum cellPiece69 1085 1116 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1705 78)
    (hints := (join 320
        [0xb9000b9000b9000b9000b9000b9000b9000b9000b8000b8000b8000b8000b8000b8000b8000b8,
        0xc3000bf000bc000bb000ba000ba000b9000b9000b9000b9000b9000b9000b9000b9000b9]))
        (by decide +kernel)

theorem rowBound6924 : RowSum cellPiece69 1116 1147 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1680 77)
    (hints := (join 320
        [0xb8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8,
        0xc3000be000bc000ba000b9000b9000b9000b8000b8000b8000b8000b8000b8000b8000b8]))
        (by decide +kernel)

theorem rowBound6925 : RowSum cellPiece69 1147 1178 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1680 77)
    (hints := (join 320
        [0xb8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8000b8,
        0xc3000be000bc000bb000ba000b9000b9000b9000b9000b9000b9000b9000b9000b9000b9]))
        (by decide +kernel)

theorem fileBound322 : RowSum cellPiece69 992 1178 0xb9ffffffffffffffffffffe384b5a
    0xba000000000000000000001c7b4ac :=
  ((rowBound6920.join (rowBound6921.join rowBound6922)).join (rowBound6923.join (rowBound6924.join
      rowBound6925))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
