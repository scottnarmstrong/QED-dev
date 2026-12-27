/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 10, part 41

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound910 : RowSum cellPiece10 3024 3051 0x1b0000000000000000987c7e64b0d
    0x1b0000000000000000987c865b1e0 :=
  rowCheck_sound constants144_valid (E := rowFormat 176 394 640 27)
    (hints := (join 320
        [0x250001d000260001d000260001d000260001d000260001d000260001d000260041d000260081d,
        0x1e000240001e000240001e000250001e000250001e000250001d])) (by decide +kernel)

theorem rowBound911 : RowSum cellPiece10 3051 3078 0x1b0000000000000000cde5fad62c2
    0x1b0000000000000000cde602cc995 :=
  rowCheck_sound constants144_valid (E := rowFormat 176 394 640 27)
    (hints := (join 320 [0x0,
        0x230001e000230001e000240000000000000000000000000000000000000000000000000000000,
        0x210001f000210001f000210001f000220001f000220001f000220001f000230001e000230001e,
        0x200002000020000200002100020])) (by decide +kernel)

theorem fileBound41 : RowSum cellPiece10 3024 3078 0x3600000000000000016662793adcf
    0x36000000000000000166628927b75 :=
  (rowBound910.join rowBound911).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
