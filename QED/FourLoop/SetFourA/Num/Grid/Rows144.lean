/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 51, part 144

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound3646 : RowSum cellPiece51 2091 2132 0x29000000000025f8ecc11e65e8f94
    0x29000000000025f8ecc11e727769d :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 853 38)
    (hints := (join 320
        [0x43000430004300043000430004300043000430004300043000430004300043000430004300043,
        0x44000440004400044000440004400044000440004400044000440004400044000440004400044,
        0x500004b00049000470004600045000450004500044])) (by decide +kernel)

theorem rowBound3647 : RowSum cellPiece51 2132 2173 0x2900000000002a91fe881329bb1a4
    0x2900000000002a91fe881336498ad :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 853 38)
    (hints := (join 320
        [0x43000430004300043000430004300043000430004300043000430004300043000430004300043,
        0x44000440004400044000440004400044000440004400044000440004300043000430004300043,
        0x4f0004a00048000470004600045000450004400044])) (by decide +kernel)

theorem fileBound144 : RowSum cellPiece51 2091 2173 0x520000000000508aeb49318fa4138
    0x520000000000508aeb4931a8c0f4a :=
  (rowBound3646.join rowBound3647).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
