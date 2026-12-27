/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 17, part 59

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound1254 : RowSum cellPiece17 0 25 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000270002e000270002e000270002f000270002f0002700030000270003000027,
        0x290002a000290002b000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1255 : RowSum cellPiece17 25 50 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x420003e000420003e000430003e000430003e000440003e000440003e000440003e000440003e,
        0x40000400003f000410003f000410003f000410003f])) (by decide +kernel)

theorem rowBound1256 : RowSum cellPiece17 50 75 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000270002e000270002e000270002f000270002f0002700030000270003000027,
        0x290002a000290002b000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1257 : RowSum cellPiece17 75 100 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x3b000370003b000370003c000370003c000370003d000370003d000360003d000360003d00036,
        0x39000390003800039000380003a000380003a00037])) (by decide +kernel)

theorem rowBound1258 : RowSum cellPiece17 100 125 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000270002e000270002e000270002f000270002f0002700030000270003000027,
        0x290002a000290002b000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1259 : RowSum cellPiece17 125 150 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants192_valid (E := rowFormat 224 490 832 36)
    (hints := (join 320
        [0x3700033000370003300038000330003800033000390003300039000330003a000330003a00033,
        0x350003500034000350003400036000340003600034])) (by decide +kernel)

theorem rowBound1260 : RowSum cellPiece17 150 175 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000270002e000270002e000270002f000270002f0002700030000270003000027,
        0x290002a000290002b000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1261 : RowSum cellPiece17 175 200 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x35000310003500030000360003000036000300003700030000370003000038000300003800030,
        0x320003200032000330003100033000310003400031])) (by decide +kernel)

theorem rowBound1262 : RowSum cellPiece17 200 225 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000270002e000270002e000270002f000270002f0002700030000270003000027,
        0x290002a000290002b000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1263 : RowSum cellPiece17 225 250 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x330002f000340002e000340002e000350002e000360002e000360002e000360002e000370002e,
        0x3000031000300003100030000320002f000330002f])) (by decide +kernel)

theorem rowBound1264 : RowSum cellPiece17 250 275 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000270002e000270002e000270002f000270002f0002700030000270003000027,
        0x290002a000290002a000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1265 : RowSum cellPiece17 275 300 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x320002d000330002d000330002d000340002d000350002d000350002d000350002c000360002c,
        0x2f000300002f000300002e000310002e000320002e])) (by decide +kernel)

theorem rowBound1266 : RowSum cellPiece17 300 325 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000270002e000270002e000270002f000270002f0002700030000270003000027,
        0x290002a000290002a000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1267 : RowSum cellPiece17 325 350 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x310002d000320002c000330002c000330002c000340002c000340002c000350002c000350002c,
        0x2f0002f0002e000300002e000300002d000310002d])) (by decide +kernel)

theorem rowBound1268 : RowSum cellPiece17 350 375 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000270002e000270002e000270002f000270002f0002700030000270003000027,
        0x290002a000290002a000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1269 : RowSum cellPiece17 375 400 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x310002c000310002c000320002b000320002b000330002b000340002b000340002b000340002b,
        0x2e0002e0002d0002f0002d0002f0002d000300002c])) (by decide +kernel)

theorem rowBound1270 : RowSum cellPiece17 400 425 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000270002e000270002e000270002f000270002f0002700030000270003000027,
        0x290002a000290002a000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1271 : RowSum cellPiece17 425 450 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x300002b000310002b000310002b000320002b000320002a000330002a000330002a000330002a,
        0x2d0002e0002d0002e0002c0002f0002c0002f0002c])) (by decide +kernel)

theorem rowBound1272 : RowSum cellPiece17 450 475 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000270002e000270002e000270002f000270002f0002700030000270003000027,
        0x290002a000290002a000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1273 : RowSum cellPiece17 475 500 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2f0002b000300002b000310002a000310002a000320002a000320002a000330002a000330002a,
        0x2d0002d0002c0002e0002c0002e0002b0002f0002b])) (by decide +kernel)

theorem rowBound1274 : RowSum cellPiece17 500 525 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000270002e000270002e000270002f000270002f0002700030000270003000026,
        0x290002a000290002a000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1275 : RowSum cellPiece17 525 550 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2f0002a000300002a000300002a000310002a000310002a000320002900032000290003300029,
        0x2c0002d0002c0002d0002b0002e0002b0002e0002b])) (by decide +kernel)

theorem rowBound1276 : RowSum cellPiece17 550 575 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000270002d000270002e000270002f000270002f0002700030000270003000026,
        0x290002a000290002a000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1277 : RowSum cellPiece17 575 600 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2f0002a0002f0002a000300002900031000290003100029000320002900032000290003200029,
        0x2c0002c0002b0002d0002b0002d0002b0002e0002a])) (by decide +kernel)

theorem rowBound1278 : RowSum cellPiece17 600 625 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000270002d000270002e000270002f000270002f000270002f000270003000026,
        0x290002a000290002a000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1279 : RowSum cellPiece17 625 650 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2e0002a0002f00029000300002900030000290003100029000310002900032000290003200029,
        0x2b0002c0002b0002d0002b0002d0002a0002e0002a])) (by decide +kernel)

theorem rowBound1280 : RowSum cellPiece17 650 675 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000270002d000270002e000270002f000270002f000270002f000270003000026,
        0x290002a000290002a000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1281 : RowSum cellPiece17 675 700 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2e000290002f000290002f0002900030000290003000028000310002800031000280003100028,
        0x2b0002c0002b0002c0002a0002d0002a0002d0002a])) (by decide +kernel)

theorem rowBound1282 : RowSum cellPiece17 700 725 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000270002d000270002e000270002f000270002f000270002f000270003000026,
        0x290002a000290002a000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1283 : RowSum cellPiece17 725 750 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2e000290002e000290002f0002900030000280003000028000310002800031000280003100028,
        0x2b0002b0002a0002c0002a0002d0002a0002d00029])) (by decide +kernel)

theorem rowBound1284 : RowSum cellPiece17 750 775 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000270002d000270002e000270002f000270002f000270002f000260003000026,
        0x290002a000290002a000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1285 : RowSum cellPiece17 775 800 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2e000290002e000290002f000280002f000280003000028000300002800031000280003100028,
        0x2b0002b0002a0002c0002a0002c000290002d00029])) (by decide +kernel)

theorem rowBound1286 : RowSum cellPiece17 800 825 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000270002d000270002d000270002e000270002f000270002f000270002f000260003000026,
        0x290002a000290002a000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1287 : RowSum cellPiece17 825 850 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000290002e000280002f000280002f000280003000028000300002800031000280003100028,
        0x2a0002b0002a0002c0002a0002c000290002d00029])) (by decide +kernel)

theorem rowBound1288 : RowSum cellPiece17 850 875 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000270002d000270002d000270002e000270002f000270002f000270002f000260003000026,
        0x290002a000290002a000280002b000280002c00028])) (by decide +kernel)

theorem rowBound1289 : RowSum cellPiece17 875 900 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000280002e000280002e000280002f000280003000028000300002700030000270003100027,
        0x2a0002b0002a0002b000290002c000290002d00029])) (by decide +kernel)

theorem rowBound1290 : RowSum cellPiece17 900 925 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000270002d000270002d000270002e000270002f000270002f000270002f000260003000026,
        0x290002a000290002a000280002b000280002c00028])) (by decide +kernel)

theorem rowBound1291 : RowSum cellPiece17 925 950 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000280002e000280002e000280002f000280002f00027000300002700030000270003000027,
        0x2a0002b0002a0002b000290002c000290002c00029])) (by decide +kernel)

theorem rowBound1292 : RowSum cellPiece17 950 975 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000270002d000270002d000270002e000270002f000270002f000270002f000260003000026,
        0x290002a000290002a000280002b000280002c00028])) (by decide +kernel)

theorem rowBound1293 : RowSum cellPiece17 975 1000 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000280002d000280002e000280002f000270002f00027000300002700030000270003000027,
        0x2a0002b0002a0002b000290002c000290002c00028])) (by decide +kernel)

theorem rowBound1294 : RowSum cellPiece17 1000 1025 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000270002d000270002d000270002e000270002f000270002f000270002f000260003000026,
        0x290002a000290002a000280002b000280002c00028])) (by decide +kernel)

theorem rowBound1295 : RowSum cellPiece17 1025 1050 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000280002d000280002e000280002f000270002f00027000300002700030000270003000027,
        0x2a0002a000290002b000290002b000290002c00028])) (by decide +kernel)

theorem rowBound1296 : RowSum cellPiece17 1050 1075 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000270002d000270002d000270002e000270002f000270002f000270002f000260003000026,
        0x290002a000290002a000280002b000280002c00028])) (by decide +kernel)

theorem rowBound1297 : RowSum cellPiece17 1075 1100 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000280002d000280002e000270002e000270002f00027000300002700030000270003000027,
        0x2a0002a000290002b000290002b000290002c00028])) (by decide +kernel)

theorem rowBound1298 : RowSum cellPiece17 1100 1125 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000270002d000270002d000270002e000270002f000270002f000270002f000260003000026,
        0x290002a000290002a000280002b000280002c00028])) (by decide +kernel)

theorem rowBound1299 : RowSum cellPiece17 1125 1150 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2d000280002d000280002e000270002e000270002f000270002f0002700030000270003000027,
        0x2a0002a000290002b000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1300 : RowSum cellPiece17 1150 1175 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000270002d000270002d000270002e000270002f000270002f000270002f000260003000026,
        0x290002a000290002a000280002b000280002c00028])) (by decide +kernel)

theorem rowBound1301 : RowSum cellPiece17 1175 1200 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000280002e000270002e000270002f000270002f0002700030000270003000027,
        0x2a0002a000290002b000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1302 : RowSum cellPiece17 1200 1225 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000270002d000270002d000270002e000270002f000270002f000270002f000260003000026,
        0x290002a000290002a000280002b000280002c00028])) (by decide +kernel)

theorem rowBound1303 : RowSum cellPiece17 1225 1250 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000270002e000270002e000270002f000270002f0002700030000270003000027,
        0x2a0002a000290002b000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1304 : RowSum cellPiece17 1250 1275 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000270002d000270002d000270002e000270002f000270002f000270002f000260003000026,
        0x290002a000290002a000280002b000280002c00028])) (by decide +kernel)

theorem rowBound1305 : RowSum cellPiece17 1275 1300 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000270002e000270002e000270002f000270002f0002700030000270003000027,
        0x2a0002a000290002b000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1306 : RowSum cellPiece17 1300 1325 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000270002d000270002d000270002e000270002f000270002f000270002f000260003000026,
        0x290002a000290002a000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1307 : RowSum cellPiece17 1325 1350 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000270002e000270002e000270002f000270002f0002700030000270003000027,
        0x290002a000290002b000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1308 : RowSum cellPiece17 1350 1375 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000270002d000270002e000270002f000270002f000270002f000260003000026,
        0x290002a000290002a000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1309 : RowSum cellPiece17 1375 1400 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000270002e000270002e000270002f000270002f0002700030000270003000027,
        0x290002a000290002a000290002b000280002c00028])) (by decide +kernel)

theorem rowBound1310 : RowSum cellPiece17 1400 1425 0x18ffffffffffffffffffffff2635b
    0x190000000000000000000000d9ca6 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002d000270002d000270002e000270002f000270002f000270002f000270003000026,
        0x290002a000290002a000290002b000280002c00028])) (by decide +kernel)

theorem fileBound59 : RowSum cellPiece17 0 1425 0x590ffffffffffffffffffffcf81f43
    0x59100000000000000000000307e0f6 :=
  (((((rowBound1254.join (rowBound1255.join rowBound1256)).join ((rowBound1257.join
      rowBound1258).join (rowBound1259.join rowBound1260))).join ((rowBound1261.join
      (rowBound1262.join rowBound1263)).join ((rowBound1264.join rowBound1265).join
      (rowBound1266.join rowBound1267)))).join (((rowBound1268.join (rowBound1269.join
      rowBound1270)).join ((rowBound1271.join rowBound1272).join (rowBound1273.join
      rowBound1274))).join ((rowBound1275.join (rowBound1276.join rowBound1277)).join
      ((rowBound1278.join rowBound1279).join (rowBound1280.join rowBound1281))))).join
      ((((rowBound1282.join (rowBound1283.join rowBound1284)).join ((rowBound1285.join
      rowBound1286).join (rowBound1287.join rowBound1288))).join ((rowBound1289.join
      (rowBound1290.join rowBound1291)).join ((rowBound1292.join rowBound1293).join
      (rowBound1294.join rowBound1295)))).join (((rowBound1296.join (rowBound1297.join
      rowBound1298)).join ((rowBound1299.join rowBound1300).join (rowBound1301.join
      rowBound1302))).join (((rowBound1303.join rowBound1304).join (rowBound1305.join
      rowBound1306)).join ((rowBound1307.join rowBound1308).join (rowBound1309.join
      rowBound1310)))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
