/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 66, part 276

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6053 : RowSum cellPiece66 1320 1353 0x20fffffffffffffffffffffb22615
    0x210000000000000000000004ddca4 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1472 68)
    (hints := (join 320
        [0x9a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a,
        0xa10009e0009d0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009a0009a, 0xa5]))
        (by decide +kernel)

theorem rowBound6054 : RowSum cellPiece66 1353 1386 0x20fffffffffffffffffffffb81dde
    0x2100000000000000000000053d46d :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x81000810008100081000c0f00c0f00c0f0100f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x1a00017000150001300412008110081100c100081000810008100081000810008100081000810, 0x20]))
        (by decide +kernel)

theorem rowBound6055 : RowSum cellPiece66 1386 1419 0x20fffffffffffffffffffffb2263a
    0x210000000000000000000004ddcc9 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1472 68)
    (hints := (join 320
        [0x9a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a,
        0xa00009e0009d0009c0009b0009b0009b0009b0009b0009b0009b0009b0009a0009a0009a0009a, 0xa5]))
        (by decide +kernel)

theorem rowBound6056 : RowSum cellPiece66 1419 1452 0x20fffffffffffffffffffffb86407
    0x21000000000000000000000541a96 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x8100081000810008100081000c0f00c0f00c0f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x1a00017000150001300412008110081100c100081000810008100081000810008100081000810, 0x20]))
        (by decide +kernel)

theorem rowBound6057 : RowSum cellPiece66 1452 1485 0x20fffffffffffffffffffffb22662
    0x210000000000000000000004ddcf1 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1472 68)
    (hints := (join 320
        [0x9a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a,
        0xa00009e0009d0009c0009b0009b0009b0009a0009a0009a0009a0009a0009a0009a0009a0009a, 0xa5]))
        (by decide +kernel)

theorem rowBound6058 : RowSum cellPiece66 1485 1518 0x20fffffffffffffffffffffb8a9fd
    0x2100000000000000000000054608c :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x810008100081000810008100081000c0f00c0f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x1a000170001500013004120081100811008100081000810008100081000810008100081000810, 0x20]))
        (by decide +kernel)

theorem rowBound6059 : RowSum cellPiece66 1518 1551 0x20fffffffffffffffffffffb22690
    0x210000000000000000000004ddd1f :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1472 68)
    (hints := (join 320
        [0x9a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a,
        0xa00009e0009d0009c0009b0009b0009b0009a0009a0009a0009a0009a0009a0009a0009a0009a, 0xa5]))
        (by decide +kernel)

theorem rowBound6060 : RowSum cellPiece66 1551 1584 0x20fffffffffffffffffffffb8efd1
    0x2100000000000000000000054a660 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x810008100081000810008100081000c0f00c0f0100f0100f0100f0100f0100f0140f0180f01c0f,
        0x1a000170001500013004120081100811004110081000810008100081000810008100081000810, 0x20]))
        (by decide +kernel)

theorem rowBound6061 : RowSum cellPiece66 1584 1617 0x20fffffffffffffffffffffb226c2
    0x210000000000000000000004ddd51 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1472 68)
    (hints := (join 320
        [0x9a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a,
        0xa00009e0009c0009b0009b0009b0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a, 0xa5]))
        (by decide +kernel)

theorem rowBound6062 : RowSum cellPiece66 1617 1650 0x20fffffffffffffffffffffb93594
    0x2100000000000000000000054ec23 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x810008100081000810008100081000810008100100f0100f0100f0100f0100f0140f0180f01c0f,
        0x1a000170001500013004120081100811004110081000810008100081000810008100081000810, 0x20]))
        (by decide +kernel)

theorem rowBound6063 : RowSum cellPiece66 1650 1683 0x20fffffffffffffffffffffb226fa
    0x210000000000000000000004ddd89 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1472 68)
    (hints := (join 320
        [0x9a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a,
        0xa00009e0009c0009b0009b0009b0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a, 0xa5]))
        (by decide +kernel)

theorem rowBound6064 : RowSum cellPiece66 1683 1716 0x20fffffffffffffffffffffb97b5a
    0x210000000000000000000005531e9 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x8100081000810008100081000810008100081000c100100f0100f0100f0100f0140f0180f01c0f,
        0x1a000170001500013004120081100811004110081000810008100081000810008100081000810, 0x20]))
        (by decide +kernel)

theorem rowBound6065 : RowSum cellPiece66 1716 1749 0x20fffffffffffffffffffffb22739
    0x210000000000000000000004dddc8 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1472 68)
    (hints := (join 320
        [0x9a0009a0009a0009a0009a0009a00099000990009900099000990009900099000990009900099,
        0xa00009e0009c0009b0009b0009b0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a, 0xa5]))
        (by decide +kernel)

theorem rowBound6066 : RowSum cellPiece66 1749 1782 0x20fffffffffffffffffffffb9c13a
    0x210000000000000000000005577c9 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x810008100081000810008100081000810008100081000c100100f0100f0100f0140f0180f01c0f,
        0x1a000170001500013004120081100811004110081000810008100081000810008100081000810, 0x20]))
        (by decide +kernel)

theorem rowBound6067 : RowSum cellPiece66 1782 1815 0x20fffffffffffffffffffffb2277f
    0x210000000000000000000004dde0e :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1471 68)
    (hints := (join 320
        [0x9a0009a0009a00099000990009900099000990009900099000990009900099000990009900099,
        0xa00009e0009c0009b0009b0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a, 0xa5]))
        (by decide +kernel)

theorem rowBound6068 : RowSum cellPiece66 1815 1848 0x20fffffffffffffffffffffba0749
    0x2100000000000000000000055bdd8 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x810008100081000810008100081000810008100081000c1000c1000c100100f0140f0140f01c0f,
        0x1a000170001500013004120081100811004110081000810008100081000810008100081000810, 0x20]))
        (by decide +kernel)

theorem rowBound6069 : RowSum cellPiece66 1848 1881 0x20fffffffffffffffffffffb227cd
    0x210000000000000000000004dde5c :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1471 68)
    (hints := (join 320
        [0x9a000990009900099000990009900099000990009900099000990009900099000990009900099,
        0xa00009d0009c0009b0009b0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a, 0xa4]))
        (by decide +kernel)

theorem rowBound6070 : RowSum cellPiece66 1881 1914 0x20fffffffffffffffffffffba4da1
    0x21000000000000000000000560430 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x810008100081000810008100081000810008100081000c1000c1000c1000c10010100101001c0f,
        0x1a000170001500013004120041200811004110041100810008100081000810008100081000810, 0x20]))
        (by decide +kernel)

theorem rowBound6071 : RowSum cellPiece66 1914 1947 0x20fffffffffffffffffffffb22824
    0x210000000000000000000004ddeb3 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1471 68)
    (hints := (join 320
        [0x99000990009900099000990009900099000990009900099000990009900099000990009900099,
        0xa00009d0009c0009b0009b0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a00099, 0xa4]))
        (by decide +kernel)

theorem rowBound6072 : RowSum cellPiece66 1947 1980 0x20fffffffffffffffffffffba9458
    0x21000000000000000000000564ae7 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x810008100081000810008100081000810008100081000c1000c1000c1000c10010100101001810,
        0x1a000170001500013004120041200411004110041100810008100081000810008100081000810, 0x20]))
        (by decide +kernel)

theorem fileBound276 : RowSum cellPiece66 1320 1980 0x293ffffffffffffffffffffa32fcc3
    0x2940000000000000000000065d3fef :=
  ((((rowBound6053.join rowBound6054).join (rowBound6055.join (rowBound6056.join
      rowBound6057))).join ((rowBound6058.join rowBound6059).join (rowBound6060.join
      (rowBound6061.join rowBound6062)))).join (((rowBound6063.join rowBound6064).join
      (rowBound6065.join (rowBound6066.join rowBound6067))).join ((rowBound6068.join
      rowBound6069).join (rowBound6070.join (rowBound6071.join rowBound6072))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
