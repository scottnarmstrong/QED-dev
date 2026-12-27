/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 43, part 115

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound2986 : RowSum cellPiece43 3834 3905 0x47000000000005bb30afe145e7b5b
    0x47000000000005bb30afe147841b2 :=
  rowCheck_sound constants112_valid (E := rowFormat 152 346 530 22)
    (hints := (join 320
        [0x2b000290002b000290002b000290002b000290002b000290002b000290002b000290002b00029,
        0x2a000290002a000290002a000290002b000290002b000290002b000290002b000290002b00029,
        0x2a000290002a000290002a000290002a000290002a000290002a000290002a000290002a00029,
        0x2a0002a0002a0002a0002a000290002a000290002a000290002a000290002a000290002a00029,
        0x2a0002a0002a0002a0002a0002a0002a])) (by decide +kernel)

theorem fileBound115 : RowSum cellPiece43 3834 3905 0x47000000000005bb30afe145e7b5b
    0x47000000000005bb30afe147841b2 :=
  rowBound2986.round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
