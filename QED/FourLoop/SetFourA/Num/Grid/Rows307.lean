/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 68, part 307

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6640 : RowSum cellPiece68 5760 5792 0x1ffffffffffffffffffffffb48973
    0x200000000000000000000004b880e :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1517 71)
    (hints := (join 320
        [0x98000980009800098000970009700097000970009700097000970009700097000970009700097,
        0xa20009e0009b0009a000990009900098000980009800098000980009800098000980009800098]))
        (by decide +kernel)

theorem rowBound6641 : RowSum cellPiece68 5792 5824 0x1ffffffffffffffffffffffb49590
    0x200000000000000000000004b942b :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 585 37)
    (hints := (join 320
        [0x1d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d,
        0x2800023000210001f0001f0001e0001e0001e0001d0001d0001d0001d0001d0001d0001d0001d]))
        (by decide +kernel)

theorem rowBound6642 : RowSum cellPiece68 5824 5856 0x1ffffffffffffffffffffffb48a0a
    0x200000000000000000000004b88a5 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1468 69)
    (hints := (join 320
        [0x97000970009700097000970009700097000970009700097000970009700097000970009700097,
        0xa20009d0009b0009a000990009800098000980009800098000980009800098000970009700097]))
        (by decide +kernel)

theorem rowBound6643 : RowSum cellPiece68 5856 5888 0x1ffffffffffffffffffffffb495c2
    0x200000000000000000000004b945d :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 586 37)
    (hints := (join 320
        [0x1d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d,
        0x280002400021000200001f0001f0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e]))
        (by decide +kernel)

theorem rowBound6644 : RowSum cellPiece68 5888 5920 0x1ffffffffffffffffffffffb48aa1
    0x200000000000000000000004b893c :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1468 69)
    (hints := (join 320
        [0x97000970009700097000970009700097000970009700097000970009700097000970009700097,
        0xa20009d0009b00099000980009800098000970009700097000970009700097000970009700097]))
        (by decide +kernel)

theorem rowBound6645 : RowSum cellPiece68 5920 5952 0x1ffffffffffffffffffffffb495f3
    0x200000000000000000000004b948e :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 586 37)
    (hints := (join 320
        [0x1e0001e0001e0001e0001e0001e0001e0001d0001d0001d0001d0001d0001d0001d0001d0001d,
        0x290002400022000200001f0001f0001f0001e0001e0001e0001e0001e0001e0001e0001e0001e]))
        (by decide +kernel)

theorem rowBound6646 : RowSum cellPiece68 5952 5984 0x1ffffffffffffffffffffffb48b35
    0x200000000000000000000004b89d0 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1467 69)
    (hints := (join 320
        [0x97000970009600096000960009600096000960009600096000960009600096000960009600096,
        0xa10009d0009a00099000980009800097000970009700097000970009700097000970009700097]))
        (by decide +kernel)

theorem rowBound6647 : RowSum cellPiece68 5984 6016 0x1ffffffffffffffffffffffb49624
    0x200000000000000000000004b94bf :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 611 38)
    (hints := (join 320
        [0x1e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e,
        0x29000240002200021000200001f0001f0001f0001e0001e0001e0001e0001e0001e0001e0001e]))
        (by decide +kernel)

theorem rowBound6648 : RowSum cellPiece68 6016 6048 0x1ffffffffffffffffffffffb48bc6
    0x200000000000000000000004b8a61 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1467 69)
    (hints := (join 320
        [0x96000960009600096000960009600096000960009600096000960009600096000960009600096,
        0xa10009c0009a00098000980009700097000970009600096000960009600096000960009600096]))
        (by decide +kernel)

theorem rowBound6649 : RowSum cellPiece68 6048 6080 0x1ffffffffffffffffffffffb49654
    0x200000000000000000000004b94ef :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 611 38)
    (hints := (join 320
        [0x1f0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e,
        0x2900025000220002100020000200001f0001f0001f0001f0001f0001f0001f0001f0001f0001f]))
        (by decide +kernel)

theorem rowBound6650 : RowSum cellPiece68 6080 6112 0x1ffffffffffffffffffffffb48c52
    0x200000000000000000000004b8aed :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1466 69)
    (hints := (join 320
        [0x96000960009600096000960009600096000960009600096000950009500095000950009500095,
        0xa10009c0009a00098000970009700097000960009600096000960009600096000960009600096]))
        (by decide +kernel)

theorem rowBound6651 : RowSum cellPiece68 6112 6144 0x1ffffffffffffffffffffffb49684
    0x200000000000000000000004b951f :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 612 38)
    (hints := (join 320
        [0x1f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f,
        0x2a0002500023000210002000020000200001f0001f0001f0001f0001f0001f0001f0001f0001f]))
        (by decide +kernel)

theorem rowBound6652 : RowSum cellPiece68 6144 6176 0x1ffffffffffffffffffffffb48cda
    0x200000000000000000000004b8b75 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1466 69)
    (hints := (join 320
        [0x96000950009500095000950009500095000950009500095000950009500095000950009500095,
        0xa00009c0009900098000970009700096000960009600096000960009600096000960009600096]))
        (by decide +kernel)

theorem rowBound6653 : RowSum cellPiece68 6176 6208 0x1ffffffffffffffffffffffb496b2
    0x200000000000000000000004b954d :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 612 38)
    (hints := (join 320
        [0x1f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f,
        0x2a0002500023000220002100020000200002000020000200002000020000200001f0001f0001f]))
        (by decide +kernel)

theorem rowBound6654 : RowSum cellPiece68 6208 6240 0x1ffffffffffffffffffffffb48d5d
    0x200000000000000000000004b8bf8 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1466 69)
    (hints := (join 320
        [0x95000950009500095000950009500095000950009500095000950009500095000950009500095,
        0xa00009b0009900097000970009600096000960009500095000950009500095000950009500095]))
        (by decide +kernel)

theorem rowBound6655 : RowSum cellPiece68 6240 6272 0x1ffffffffffffffffffffffb496e1
    0x200000000000000000000004b957c :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 613 38)
    (hints := (join 320
        [0x2000020000200001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f,
        0x2a000260002300022000210002100020000200002000020000200002000020000200002000020]))
        (by decide +kernel)

theorem rowBound6656 : RowSum cellPiece68 6272 6304 0x1ffffffffffffffffffffffb48dd9
    0x200000000000000000000004b8c74 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1441 68)
    (hints := (join 320
        [0x95000950009500095000950009400094000940009400094000940009400094000940009400094,
        0xa00009b0009900097000960009600095000950009500095000950009500095000950009500095]))
        (by decide +kernel)

theorem rowBound6657 : RowSum cellPiece68 6304 6336 0x1ffffffffffffffffffffffb4970e
    0x200000000000000000000004b95a9 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 613 38)
    (hints := (join 320
        [0x20000200002000020000200002000020000200002000020000200002000020000200002000020,
        0x2b000260002400022000210002100021000200002000020000200002000020000200002000020]))
        (by decide +kernel)

theorem rowBound6658 : RowSum cellPiece68 6336 6368 0x1ffffffffffffffffffffffb48e4f
    0x200000000000000000000004b8cea :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1440 68)
    (hints := (join 320
        [0x94000940009400094000940009400094000940009400094000940009400094000940009400094,
        0x9f0009a0009800097000960009500095000950009500095000950009500095000950009400094]))
        (by decide +kernel)

theorem rowBound6659 : RowSum cellPiece68 6368 6400 0x1ffffffffffffffffffffffb4973b
    0x200000000000000000000004b95d6 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 614 38)
    (hints := (join 320
        [0x20000200002000020000200002000020000200002000020000200002000020000200002000020,
        0x2b000260002400023000220002100021000210002100021000210002100021000210002100020]))
        (by decide +kernel)

theorem fileBound307 : RowSum cellPiece68 5760 6400 0x27fffffffffffffffffffffa1b57e7
    0x280000000000000000000005e73c03 :=
  ((((rowBound6640.join rowBound6641).join (rowBound6642.join (rowBound6643.join
      rowBound6644))).join ((rowBound6645.join rowBound6646).join (rowBound6647.join
      (rowBound6648.join rowBound6649)))).join (((rowBound6650.join rowBound6651).join
      (rowBound6652.join (rowBound6653.join rowBound6654))).join ((rowBound6655.join
      rowBound6656).join (rowBound6657.join (rowBound6658.join rowBound6659))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
