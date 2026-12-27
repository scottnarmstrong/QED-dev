/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 49, part 132

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound3451 : RowSum cellPiece49 2268 2310 0x2a000000002a2c49c7ec807bf2c8a
    0x2a000000002a2c49c7ec808855ab5 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 739 33)
    (hints := (join 320
        [0x36000360003600036000360003600036000360003600036000360003600036000360003600036,
        0x37000370003700037000370003700037000370003700037000360003600036000360003600036,
        0x420003e0003b0003a000390003800038000370003700037])) (by decide +kernel)

theorem fileBound132 : RowSum cellPiece49 2268 2310 0x2a000000002a2c49c7ec807bf2c8a
    0x2a000000002a2c49c7ec808855ab5 :=
  rowBound3451.round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
