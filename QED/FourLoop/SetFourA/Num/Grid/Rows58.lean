/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 16, part 58

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound1237 : RowSum cellPiece16 1320 1353 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002600030000260003000026,
        0x2a000290002a000290002b000280002b000280002b000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1238 : RowSum cellPiece16 1353 1386 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2e000280002e000270002f000270002f000270003000027000300002700030000270003000027,
        0x2a0002a0002b000290002b000290002c000290002c000280002c000280002d000280002d00028, 0x2a]))
        (by decide +kernel)

theorem rowBound1239 : RowSum cellPiece16 1386 1419 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002600030000260003000026,
        0x2a000290002a000290002b000280002b000280002b000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1240 : RowSum cellPiece16 1419 1452 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2e000270002e000270002f000270002f000270002f00027000300002700030000270003000027,
        0x2a000290002b000290002b000290002b000290002c000280002c000280002d000280002d00028, 0x2a]))
        (by decide +kernel)

theorem rowBound1241 : RowSum cellPiece16 1452 1485 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002600030000260003000026,
        0x2a000290002a000290002b000280002b000280002b000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1242 : RowSum cellPiece16 1485 1518 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2e000270002e000270002f000270002f000270002f00027000300002700030000270003000027,
        0x2a000290002a000290002b000290002b000280002c000280002c000280002d000280002d00028, 0x2a]))
        (by decide +kernel)

theorem rowBound1243 : RowSum cellPiece16 1518 1551 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002600030000260003000026,
        0x2a000290002a000290002b000280002b000280002b000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1244 : RowSum cellPiece16 1551 1584 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2e000270002e000270002f000270002f000270002f00027000300002700030000270003000027,
        0x2a000290002a000290002b000290002b000280002c000280002c000280002d000280002d00027, 0x2a]))
        (by decide +kernel)

theorem rowBound1245 : RowSum cellPiece16 1584 1617 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002600030000260003000026,
        0x2a000290002a000290002b000280002b000280002b000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1246 : RowSum cellPiece16 1617 1650 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2e000270002e000270002e000270002f000270002f00027000300002700030000270003000027,
        0x2a000290002a000290002b000290002b000280002c000280002c000280002d000280002d00027, 0x2a]))
        (by decide +kernel)

theorem rowBound1247 : RowSum cellPiece16 1650 1683 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002600030000260003000026,
        0x2a000290002a000290002b000280002b000280002b000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1248 : RowSum cellPiece16 1683 1716 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2e000270002e000270002e000270002f000270002f000270002f0002700030000270003000027,
        0x2a000290002a000290002b000290002b000280002c000280002c000280002d000280002d00027, 0x2a]))
        (by decide +kernel)

theorem rowBound1249 : RowSum cellPiece16 1716 1749 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002700030000260003000026,
        0x2a000290002a000290002b000280002b000280002b000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1250 : RowSum cellPiece16 1749 1782 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002700030000270003000027,
        0x2a000290002a000290002b000290002b000280002c000280002c000280002c000280002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1251 : RowSum cellPiece16 1782 1815 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002700030000260003000026,
        0x2a000290002a000290002b000280002b000280002b000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1252 : RowSum cellPiece16 1815 1848 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002700030000270003000027,
        0x2a000290002a000290002b000280002b000280002c000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1253 : RowSum cellPiece16 1848 1881 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002700030000260003000026,
        0x2a000290002a000290002b000280002b000280002b000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem fileBound58 : RowSum cellPiece16 1320 1881 0x230ffffffffffffffffffffaa18875
    0x2310000000000000000000055e779c :=
  ((((rowBound1237.join rowBound1238).join (rowBound1239.join rowBound1240)).join
      ((rowBound1241.join rowBound1242).join (rowBound1243.join rowBound1244))).join
      (((rowBound1245.join rowBound1246).join (rowBound1247.join rowBound1248)).join
      ((rowBound1249.join rowBound1250).join (rowBound1251.join (rowBound1252.join
      rowBound1253))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
