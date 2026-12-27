/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 66, part 294

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6419 : RowSum cellPiece66 13398 13431 0x20fffffffffffffffffffffd77b4b
    0x210000000000000000000007331da :=
  rowCheck_sound constants176_valid (E := rowFormat 288 618 994 51)
    (hints := (join 320
        [0x54000540005400054000540005400054000540005400054000540005400054000540005400054,
        0x5a000580005600055000550005500054000540005400054000540005400054000540005400054, 0x5f]))
        (by decide +kernel)

theorem fileBound294 : RowSum cellPiece66 13398 13431 0x20fffffffffffffffffffffd77b4b
    0x210000000000000000000007331da :=
  rowBound6419.round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
