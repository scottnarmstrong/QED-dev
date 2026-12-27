/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 16, part 57

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound1217 : RowSum cellPiece16 660 693 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002700030000270003000026,
        0x2a000290002a000290002b000280002b000280002c000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1218 : RowSum cellPiece16 693 726 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x300002a000310002a000310002a000320002a0003200029000320002900032000290003300029,
        0x2d0002c0002d0002c0002d0002b0002e0002b0002e0002b0002f0002a0002f0002a000300002a, 0x2c]))
        (by decide +kernel)

theorem rowBound1219 : RowSum cellPiece16 726 759 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002700030000270003000026,
        0x2a000290002a000290002b000280002b000280002b000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1220 : RowSum cellPiece16 759 792 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x30000290003000029000310002900031000290003200029000320002900032000290003200029,
        0x2c0002b0002d0002b0002d0002b0002d0002b0002e0002a0002e0002a0002f0002a0002f0002a, 0x2c]))
        (by decide +kernel)

theorem rowBound1221 : RowSum cellPiece16 792 825 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002700030000260003000026,
        0x2a000290002a000290002b000280002b000280002b000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1222 : RowSum cellPiece16 825 858 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2f000290003000029000300002900031000290003100029000310002900032000290003200029,
        0x2c0002b0002c0002b0002d0002b0002d0002a0002e0002a0002e0002a0002f0002a0002f00029, 0x2b]))
        (by decide +kernel)

theorem rowBound1223 : RowSum cellPiece16 858 891 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002700030000260003000026,
        0x2a000290002a000290002b000280002b000280002b000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1224 : RowSum cellPiece16 891 924 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2f000290003000029000300002900030000280003100028000310002800031000280003100028,
        0x2c0002b0002c0002b0002c0002a0002d0002a0002d0002a0002e000290002e000290002f00029, 0x2b]))
        (by decide +kernel)

theorem rowBound1225 : RowSum cellPiece16 924 957 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002700030000260003000026,
        0x2a000290002a000290002b000280002b000280002b000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1226 : RowSum cellPiece16 957 990 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2f000290002f00028000300002800030000280003100028000310002800031000280003100028,
        0x2b0002b0002c0002a0002c0002a0002d0002a0002d000290002d000290002e000290002e00029, 0x2b]))
        (by decide +kernel)

theorem rowBound1227 : RowSum cellPiece16 990 1023 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002700030000260003000026,
        0x2a000290002a000290002b000280002b000280002b000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1228 : RowSum cellPiece16 1023 1056 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2f000280002f00028000300002800030000280003000028000310002800031000280003100028,
        0x2b0002a0002b0002a0002c0002a0002c000290002d000290002d000290002e000290002e00029, 0x2b]))
        (by decide +kernel)

theorem rowBound1229 : RowSum cellPiece16 1056 1089 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002700030000260003000026,
        0x2a000290002a000290002b000280002b000280002b000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1230 : RowSum cellPiece16 1089 1122 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2e000280002f000280002f0002800030000280003000028000300002800031000280003100028,
        0x2b0002a0002b0002a0002c0002a0002c000290002d000290002d000290002e000290002e00028, 0x2a]))
        (by decide +kernel)

theorem rowBound1231 : RowSum cellPiece16 1122 1155 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002600030000260003000026,
        0x2a000290002a000290002b000280002b000280002b000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1232 : RowSum cellPiece16 1155 1188 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2e000280002f000280002f0002800030000280003000028000300002700030000270003100027,
        0x2b0002a0002b0002a0002b000290002c000290002c000290002d000290002d000280002e00028, 0x2a]))
        (by decide +kernel)

theorem rowBound1233 : RowSum cellPiece16 1188 1221 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002600030000260003000026,
        0x2a000290002a000290002b000280002b000280002b000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1234 : RowSum cellPiece16 1221 1254 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2e000280002f000280002f000280002f000270003000027000300002700030000270003000027,
        0x2b0002a0002b000290002b000290002c000290002c000290002d000280002d000280002e00028, 0x2a]))
        (by decide +kernel)

theorem rowBound1235 : RowSum cellPiece16 1254 1287 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002600030000260003000026,
        0x2a000290002a000290002b000280002b000280002b000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1236 : RowSum cellPiece16 1287 1320 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2e000280002e000280002f000270002f000270003000027000300002700030000270003000027,
        0x2a0002a0002b000290002b000290002c000290002c000290002d000280002d000280002e00028, 0x2a]))
        (by decide +kernel)

theorem fileBound57 : RowSum cellPiece16 660 1320 0x293ffffffffffffffffffff9aefae4
    0x294000000000000000000006510530 :=
  ((((rowBound1217.join rowBound1218).join (rowBound1219.join (rowBound1220.join
      rowBound1221))).join ((rowBound1222.join rowBound1223).join (rowBound1224.join
      (rowBound1225.join rowBound1226)))).join (((rowBound1227.join rowBound1228).join
      (rowBound1229.join (rowBound1230.join rowBound1231))).join ((rowBound1232.join
      rowBound1233).join (rowBound1234.join (rowBound1235.join rowBound1236))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
