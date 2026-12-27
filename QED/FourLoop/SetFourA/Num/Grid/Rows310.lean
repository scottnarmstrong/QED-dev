/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 68, part 310

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6700 : RowSum cellPiece68 7680 7712 0x1ffffffffffffffffffffffb493e1
    0x200000000000000000000004b927c :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1405 67)
    (hints := (join 320
        [0x8c0008c0008c0008c0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b,
        0x96000920008f0008e0008d0008d0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c]))
        (by decide +kernel)

theorem rowBound6701 : RowSum cellPiece68 7712 7744 0x1ffffffffffffffffffffffb49a61
    0x200000000000000000000004b98fc :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 697 41)
    (hints := (join 320
        [0x29000290002900029000290002900029000290002900029000290002900029000290002900029,
        0x340002f0002d0002b0002a0002a0002a000290002900029000290002900029000290002900029]))
        (by decide +kernel)

theorem rowBound6702 : RowSum cellPiece68 7744 7776 0x1ffffffffffffffffffffffb4940a
    0x200000000000000000000004b92a5 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1404 67)
    (hints := (join 320
        [0x8b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b,
        0x96000910008f0008e0008d0008c0008c0008c0008b0008b0008c0008b0008b0008b0008b0008b]))
        (by decide +kernel)

theorem rowBound6703 : RowSum cellPiece68 7776 7808 0x1ffffffffffffffffffffffb49a81
    0x200000000000000000000004b991c :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 698 41)
    (hints := (join 320
        [0x2a000290002900029000290002900029000290002900029000290002900029000290002900029,
        0x34000300002d0002c0002b0002b0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a]))
        (by decide +kernel)

theorem rowBound6704 : RowSum cellPiece68 7808 7840 0x1ffffffffffffffffffffffb49433
    0x200000000000000000000004b92ce :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1403 67)
    (hints := (join 320
        [0x8b0008b0008b0008b0008b0008b0008b0008a0008a0008a0008a0008a0008a0008a0008a0008a,
        0x96000910008f0008d0008c0008c0008c0008b0008b0008b0008b0008b0008b0008b0008b0008b]))
        (by decide +kernel)

theorem rowBound6705 : RowSum cellPiece68 7840 7872 0x1ffffffffffffffffffffffb49aa1
    0x200000000000000000000004b993c :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 698 41)
    (hints := (join 320
        [0x2a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a,
        0x35000300002e0002c0002b0002b0002b0002a0002a0002a0002a0002a0002a0002a0002a0002a]))
        (by decide +kernel)

theorem rowBound6706 : RowSum cellPiece68 7872 7904 0x1ffffffffffffffffffffffb4945b
    0x200000000000000000000004b92f6 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1403 67)
    (hints := (join 320
        [0x8a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a,
        0x95000900008e0008d0008c0008b0008b0008b0008b0008b0008b0008b0008b0008b0008a0008a]))
        (by decide +kernel)

theorem rowBound6707 : RowSum cellPiece68 7904 7936 0x1ffffffffffffffffffffffb49ac0
    0x200000000000000000000004b995b :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 699 41)
    (hints := (join 320
        [0x2a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a,
        0x35000300002e0002d0002c0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002a]))
        (by decide +kernel)

theorem rowBound6708 : RowSum cellPiece68 7936 7968 0x1ffffffffffffffffffffffb49482
    0x200000000000000000000004b931d :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1402 67)
    (hints := (join 320
        [0x8a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a,
        0x95000900008e0008c0008b0008b0008b0008a0008a0008a0008a0008a0008a0008a0008a0008a]))
        (by decide +kernel)

theorem rowBound6709 : RowSum cellPiece68 7968 8000 0x1ffffffffffffffffffffffb49adf
    0x200000000000000000000004b997a :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 700 41)
    (hints := (join 320
        [0x2b0002b0002b0002b0002b0002b0002b0002b0002b0002a0002a0002a0002a0002a0002a0002a,
        0x36000310002f0002d0002c0002c0002c0002b0002b0002b0002b0002b0002b0002b0002b0002b]))
        (by decide +kernel)

theorem rowBound6710 : RowSum cellPiece68 8000 8032 0x1ffffffffffffffffffffffb494a9
    0x200000000000000000000004b9344 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1402 67)
    (hints := (join 320
        [0x89000890008900089000890008900089000890008900089000890008900089000890008900089,
        0x940008f0008d0008c0008b0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a]))
        (by decide +kernel)

theorem rowBound6711 : RowSum cellPiece68 8032 8064 0x1ffffffffffffffffffffffb49afd
    0x200000000000000000000004b9998 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 700 41)
    (hints := (join 320
        [0x2b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b,
        0x36000310002f0002e0002d0002c0002c0002c0002c0002c0002c0002c0002c0002b0002b0002b]))
        (by decide +kernel)

theorem rowBound6712 : RowSum cellPiece68 8064 8096 0x1ffffffffffffffffffffffb494cf
    0x200000000000000000000004b936a :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1425 68)
    (hints := (join 320
        [0x89000890008900089000890008900089000890008900089000890008900089000890008900089,
        0x940008f0008d0008b0008a0008a0008a000890008900089000890008900089000890008900089]))
        (by decide +kernel)

theorem rowBound6713 : RowSum cellPiece68 8096 8128 0x1ffffffffffffffffffffffb49b1b
    0x200000000000000000000004b99b6 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 701 41)
    (hints := (join 320
        [0x2c0002c0002c0002c0002c0002c0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b,
        0x3700032000300002e0002d0002d0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c]))
        (by decide +kernel)

theorem rowBound6714 : RowSum cellPiece68 8128 8160 0x1ffffffffffffffffffffffb494f5
    0x200000000000000000000004b9390 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1425 68)
    (hints := (join 320
        [0x89000880008800088000880008800088000880008800088000880008800088000880008800088,
        0x930008f0008c0008b0008a0008a00089000890008900089000890008900089000890008900089]))
        (by decide +kernel)

theorem rowBound6715 : RowSum cellPiece68 8160 8192 0x1ffffffffffffffffffffffb49b38
    0x200000000000000000000004b99d3 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 702 41)
    (hints := (join 320
        [0x2c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c,
        0x3700032000300002e0002e0002d0002d0002d0002c0002c0002c0002c0002c0002c0002c0002c]))
        (by decide +kernel)

theorem rowBound6716 : RowSum cellPiece68 8192 8224 0x1ffffffffffffffffffffffb4951a
    0x200000000000000000000004b93b5 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1424 68)
    (hints := (join 320
        [0x88000880008800088000880008800088000880008800088000880008800088000880008800088,
        0x930008e0008c0008a000890008900089000890008800088000880008800088000880008800088]))
        (by decide +kernel)

theorem rowBound6717 : RowSum cellPiece68 8224 8256 0x1ffffffffffffffffffffffb49b55
    0x200000000000000000000004b99f0 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 702 41)
    (hints := (join 320
        [0x2d0002d0002d0002d0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c,
        0x3700033000300002f0002e0002e0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d]))
        (by decide +kernel)

theorem rowBound6718 : RowSum cellPiece68 8256 8288 0x1ffffffffffffffffffffffb4953f
    0x200000000000000000000004b93da :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1399 67)
    (hints := (join 320
        [0x88000880008800087000870008700087000870008700087000870008700087000870008700087,
        0x920008e0008b0008a000890008900088000880008800088000880008800088000880008800088]))
        (by decide +kernel)

theorem rowBound6719 : RowSum cellPiece68 8288 8320 0x1ffffffffffffffffffffffb49b71
    0x200000000000000000000004b9a0c :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 703 41)
    (hints := (join 320
        [0x2d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d,
        0x3800033000310002f0002f0002e0002e0002e0002d0002d0002d0002d0002d0002d0002d0002d]))
        (by decide +kernel)

theorem fileBound310 : RowSum cellPiece68 7680 8320 0x27fffffffffffffffffffffa1bdaf9
    0x280000000000000000000005e7bf15 :=
  ((((rowBound6700.join rowBound6701).join (rowBound6702.join (rowBound6703.join
      rowBound6704))).join ((rowBound6705.join rowBound6706).join (rowBound6707.join
      (rowBound6708.join rowBound6709)))).join (((rowBound6710.join rowBound6711).join
      (rowBound6712.join (rowBound6713.join rowBound6714))).join ((rowBound6715.join
      rowBound6716).join (rowBound6717.join (rowBound6718.join rowBound6719))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
