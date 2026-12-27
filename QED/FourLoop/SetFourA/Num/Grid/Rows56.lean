/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 16, part 56

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound1197 : RowSum cellPiece16 0 33 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002700030000270003000027,
        0x2a000290002a000290002b000290002b000280002c000280002c000280002d000280002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1198 : RowSum cellPiece16 33 66 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x430003e000430003e000430003e000440003e000440003e000440003e000440003e000450003e,
        0x4000040000400003f000410003f000410003f000410003f000420003e000420003e000420003e, 0x40]))
        (by decide +kernel)

theorem rowBound1199 : RowSum cellPiece16 66 99 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002700030000270003000027,
        0x2a000290002a000290002b000290002b000280002c000280002c000280002d000280002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1200 : RowSum cellPiece16 99 132 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x3c000370003c000370003c000370003d000370003d000360003d000360003d000360003d00036,
        0x3900038000390003800039000380003a000380003a000370003a000370003b000370003b00037, 0x39]))
        (by decide +kernel)

theorem rowBound1201 : RowSum cellPiece16 132 165 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002700030000270003000027,
        0x2a000290002a000290002b000290002b000280002c000280002c000280002d000280002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1202 : RowSum cellPiece16 165 198 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x3800033000380003300038000330003900033000390003300039000330003a000330003a00033,
        0x35000340003500034000360003400036000340003600034000370003300037000330003700033, 0x35]))
        (by decide +kernel)

theorem rowBound1203 : RowSum cellPiece16 198 231 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002700030000270003000027,
        0x2a000290002a000290002b000290002b000280002c000280002c000280002c000280002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1204 : RowSum cellPiece16 231 264 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x36000300003600030000370003000037000300003700030000380003000038000300003800030,
        0x32000320003300032000330003100033000310003400031000340003100035000310003500030, 0x32]))
        (by decide +kernel)

theorem rowBound1205 : RowSum cellPiece16 264 297 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002700030000270003000027,
        0x2a000290002a000290002b000280002b000280002c000280002c000280002c000280002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1206 : RowSum cellPiece16 297 330 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x340002e000350002e000350002e000360002e000360002e000360002e000370002e000370002e,
        0x31000300003100030000320002f000320002f000320002f000330002f000330002f000340002e, 0x30]))
        (by decide +kernel)

theorem rowBound1207 : RowSum cellPiece16 330 363 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002700030000270003000027,
        0x2a000290002a000290002b000280002b000280002c000280002c000280002c000280002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1208 : RowSum cellPiece16 363 396 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x330002d000340002d000340002d000350002d000350002d000350002c000360002c000360002c,
        0x300002f000300002f000310002e000310002e000310002e000320002e000320002d000330002d, 0x2f]))
        (by decide +kernel)

theorem rowBound1209 : RowSum cellPiece16 396 429 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002700030000270003000027,
        0x2a000290002a000290002b000280002b000280002c000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1210 : RowSum cellPiece16 429 462 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x320002c000330002c000330002c000340002c000340002c000340002c000350002c000350002c,
        0x2f0002e0002f0002e000300002e000300002d000310002d000310002d000320002d000320002c, 0x2f]))
        (by decide +kernel)

theorem rowBound1211 : RowSum cellPiece16 462 495 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002700030000270003000027,
        0x2a000290002a000290002b000280002b000280002c000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1212 : RowSum cellPiece16 495 528 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x320002b000320002b000330002b000330002b000330002b000340002b000340002b000340002b,
        0x2e0002d0002f0002d0002f0002d0002f0002d000300002c000300002c000310002c000310002c, 0x2e]))
        (by decide +kernel)

theorem rowBound1213 : RowSum cellPiece16 528 561 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002700030000270003000027,
        0x2a000290002a000290002b000280002b000280002c000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1214 : RowSum cellPiece16 561 594 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x310002b000320002b000320002b000330002a000330002a000330002a000330002a000340002a,
        0x2e0002d0002e0002d0002e0002c0002f0002c0002f0002c000300002b000300002b000310002b, 0x2d]))
        (by decide +kernel)

theorem rowBound1215 : RowSum cellPiece16 594 627 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000270002e000270002e000270002f000270002f000270002f0002700030000270003000027,
        0x2a000290002a000290002b000280002b000280002c000280002c000280002c000270002d00027, 0x29]))
        (by decide +kernel)

theorem rowBound1216 : RowSum cellPiece16 627 660 0x20fffffffffffffffffffffaf2625
    0x2100000000000000000000050d9dc :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x310002a000310002a000320002a000320002a000320002a000330002a000330002a000330002a,
        0x2d0002c0002d0002c0002e0002c0002e0002b0002f0002b0002f0002b000300002b000300002b, 0x2d]))
        (by decide +kernel)

theorem fileBound56 : RowSum cellPiece16 0 660 0x293ffffffffffffffffffff9aefae4
    0x294000000000000000000006510530 :=
  ((((rowBound1197.join rowBound1198).join (rowBound1199.join (rowBound1200.join
      rowBound1201))).join ((rowBound1202.join rowBound1203).join (rowBound1204.join
      (rowBound1205.join rowBound1206)))).join (((rowBound1207.join rowBound1208).join
      (rowBound1209.join (rowBound1210.join rowBound1211))).join ((rowBound1212.join
      rowBound1213).join (rowBound1214.join (rowBound1215.join rowBound1216))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
