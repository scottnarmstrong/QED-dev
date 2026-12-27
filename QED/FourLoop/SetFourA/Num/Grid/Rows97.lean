/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 37, part 97

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound2444 : RowSum cellPiece37 950 969 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004c0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2445 : RowSum cellPiece37 969 988 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004e000550004d000570004d0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2446 : RowSum cellPiece37 988 1007 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004c0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2447 : RowSum cellPiece37 1007 1026 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004d0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2448 : RowSum cellPiece37 1026 1045 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004c0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2449 : RowSum cellPiece37 1045 1064 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004d0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem rowBound2450 : RowSum cellPiece37 1064 1083 0x12fffffffffffffffffffffe7dcc4
    0x1300000000000000000000018233d :=
  rowCheck_sound constants240_valid (E := rowFormat 272 586 1024 41)
    (hints := (join 320
        [0x520004e000530004d000550004d000570004c0005a0004c0005d0004c000620004c0006c0004c,
        0x50000510004f])) (by decide +kernel)

theorem fileBound97 : RowSum cellPiece37 950 1083 0x84fffffffffffffffffffff57095c
    0x85000000000000000000000a8f6ab :=
  ((rowBound2444.join (rowBound2445.join rowBound2446)).join ((rowBound2447.join rowBound2448).join
      (rowBound2449.join rowBound2450))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
