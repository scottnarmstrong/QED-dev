/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 63, part 249

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound5560 : RowSum cellPiece63 544 578 0x21fffffffffffffffffffffadb6e6
    0x22000000000000000000000545107 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1409 65)
    (hints := (join 320
        [0x8f0008f0008f0008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x93000910009000090000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f,
        0x9a00095])) (by decide +kernel)

theorem rowBound5561 : RowSum cellPiece63 578 612 0x21fffffffffffffffffffffacb6ab
    0x220000000000000000000005350cc :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1470 66)
    (hints := (join 320
        [0x98000980009800098000980009800098000980009800098000980009800098000980009800098,
        0x9c0009b0009a0009a000990009900099000990009900099000990009900099000990009900098,
        0xa30009f])) (by decide +kernel)

theorem rowBound5562 : RowSum cellPiece63 612 646 0x21fffffffffffffffffffffadc3db
    0x22000000000000000000000545dfc :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1409 65)
    (hints := (join 320
        [0x8f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008e0008e0008e0008e0008e0008e,
        0x93000910009000090000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f,
        0x9a00095])) (by decide +kernel)

theorem rowBound5563 : RowSum cellPiece63 646 680 0x21fffffffffffffffffffffacb91b
    0x2200000000000000000000053533c :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1468 66)
    (hints := (join 320
        [0x97000970009700097000970009700097000970009700097000970009700097000970009700097,
        0x9c0009a0009900099000980009800098000980009800098000980009800098000980009800098,
        0xa30009e])) (by decide +kernel)

theorem rowBound5564 : RowSum cellPiece63 680 714 0x21fffffffffffffffffffffadcc66
    0x22000000000000000000000546687 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1409 65)
    (hints := (join 320
        [0x8f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f,
        0x9300092000900009000090000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008f,
        0x9a00095])) (by decide +kernel)

theorem rowBound5565 : RowSum cellPiece63 714 748 0x21fffffffffffffffffffffacbc92
    0x220000000000000000000005356b3 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1444 65)
    (hints := (join 320
        [0x97000970009700097000960009600096000960009600096000960009600096000960009600096,
        0x9b000990009800098000980009700097000970009700097000970009700097000970009700097,
        0xa20009d])) (by decide +kernel)

theorem rowBound5566 : RowSum cellPiece63 748 782 0x21fffffffffffffffffffffadd08c
    0x22000000000000000000000546aad :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1409 65)
    (hints := (join 320
        [0x8f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f,
        0x9300092000910009000090000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008f,
        0x9a00095])) (by decide +kernel)

theorem rowBound5567 : RowSum cellPiece63 782 816 0x21fffffffffffffffffffffacc149
    0x22000000000000000000000535b6a :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1443 65)
    (hints := (join 320
        [0x96000960009600096000960009600096000960009600096000960009600096000960009600096,
        0x9a000990009700097000970009700096000960009600096000960009600096000960009600096,
        0xa10009c])) (by decide +kernel)

theorem rowBound5568 : RowSum cellPiece63 816 850 0x21fffffffffffffffffffffadd06b
    0x22000000000000000000000546a8c :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1410 65)
    (hints := (join 320
        [0x8f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f,
        0x930009200091000900009000090000900008f0009000090000900008f0008f0008f0008f0008f,
        0x9a00096])) (by decide +kernel)

theorem rowBound5569 : RowSum cellPiece63 850 884 0x21fffffffffffffffffffffacc774
    0x22000000000000000000000536195 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1442 65)
    (hints := (join 320
        [0x95000950009500095000950009500095000950009500095000950009500095000950009500095,
        0x99000980009700096000960009600096000960009600096000960009600096000950009500095,
        0xa00009c])) (by decide +kernel)

theorem rowBound5570 : RowSum cellPiece63 884 918 0x21fffffffffffffffffffffadcc3d
    0x2200000000000000000000054665e :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1410 65)
    (hints := (join 320
        [0x8f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f,
        0x9300092000910009100090000900009000090000900009000090000900009000090000900008f,
        0x9a00096])) (by decide +kernel)

theorem rowBound5571 : RowSum cellPiece63 918 952 0x21fffffffffffffffffffffaccf41
    0x22000000000000000000000536962 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1441 65)
    (hints := (join 320
        [0x95000950009500095000940009400094000940009400094000940009400094000940009400094,
        0x99000970009600096000960009500095000950009500095000950009500095000950009500095,
        0xa00009b])) (by decide +kernel)

theorem rowBound5572 : RowSum cellPiece63 952 986 0x21fffffffffffffffffffffadc450
    0x22000000000000000000000545e71 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1410 65)
    (hints := (join 320
        [0x90000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f,
        0x94000920009100091000900009000090000900009000090000900009000090000900009000090,
        0x9b00096])) (by decide +kernel)

theorem rowBound5573 : RowSum cellPiece63 986 1020 0x21fffffffffffffffffffffacd8d4
    0x220000000000000000000005372f5 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1440 65)
    (hints := (join 320
        [0x94000940009400094000940009400094000940009400094000940009400094000940009400094,
        0x98000970009600095000950009500094000940009400094000940009400094000940009400094,
        0x9f0009a])) (by decide +kernel)

theorem rowBound5574 : RowSum cellPiece63 1020 1054 0x21fffffffffffffffffffffadb90a
    0x2200000000000000000000054532b :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1410 65)
    (hints := (join 320
        [0x9000090000900009000090000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008f,
        0x94000920009100091000910009000090000900009000090000900009000090000900009000090,
        0x9b00096])) (by decide +kernel)

theorem rowBound5575 : RowSum cellPiece63 1054 1088 0x21ffffffffffffffffffffface444
    0x22000000000000000000000537e65 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1439 65)
    (hints := (join 320
        [0x94000940009400093000930009300093000930009300093000930009300093000930009300093,
        0x98000960009500095000950009400094000940009400094000940009400094000940009400094,
        0x9f0009a])) (by decide +kernel)

theorem fileBound249 : RowSum cellPiece63 544 1088 0x21fffffffffffffffffffffad47323
    0x2200000000000000000000053e1533 :=
  ((((rowBound5560.join rowBound5561).join (rowBound5562.join rowBound5563)).join
      ((rowBound5564.join rowBound5565).join (rowBound5566.join rowBound5567))).join
      (((rowBound5568.join rowBound5569).join (rowBound5570.join rowBound5571)).join
      ((rowBound5572.join rowBound5573).join (rowBound5574.join rowBound5575)))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
