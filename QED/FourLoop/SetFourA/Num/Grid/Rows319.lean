/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 68, part 319

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6887 : RowSum cellPiece68 13664 13696 0x1ffffffffffffffffffffffb49dc9
    0x200000000000000000000004b9c64 :=
  rowCheck_sound constants192_valid (E := rowFormat 304 650 1051 54)
    (hints := (join 320
        [0x5a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a,
        0x65000600005e0005c0005b0005b0005b0005b0005a0005a0005a0005a0005a0005a0005a0005a]))
        (by decide +kernel)

theorem fileBound319 : RowSum cellPiece68 13664 13696 0x1ffffffffffffffffffffffb49dc9
    0x200000000000000000000004b9c64 :=
  rowBound6887.round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
