/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 15, part 55

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound1191 : RowSum cellPiece15 2142 2184 0x29fffffffffffffffffffff9ceb2e
    0x2a000000000000000000000631959 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 30)
    (hints := (join 320
        [0x2e000270002f000270002f000270002f000270002f00027000300002700030000270003000027,
        0x2b000280002c000280002c000280002c000280002d000270002d000270002e000270002e00027,
        0x2a000290002a000290002a000290002b000290002b00028])) (by decide +kernel)

theorem rowBound1192 : RowSum cellPiece15 2184 2226 0x29fffffffffffffffffffff9ced8e
    0x2a000000000000000000000631bb9 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 30)
    (hints := (join 320
        [0x2e000270002e000270002f000270002f000270002f000270002f0002600030000260003000026,
        0x2b000280002c000280002c000280002c000270002d000270002d000270002d000270002e00027,
        0x2a000290002a000290002a000290002a000280002b00028])) (by decide +kernel)

theorem rowBound1193 : RowSum cellPiece15 2226 2268 0x29fffffffffffffffffffff9ceb94
    0x2a0000000000000000000006319bf :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 30)
    (hints := (join 320
        [0x2e000270002f000270002f000270002f000270002f00027000300002700030000270003000027,
        0x2b000280002c000280002c000280002c000280002d000270002d000270002d000270002e00027,
        0x2a000290002a000290002a000290002b000290002b00028])) (by decide +kernel)

theorem rowBound1194 : RowSum cellPiece15 2268 2310 0x29fffffffffffffffffffff9ced02
    0x2a000000000000000000000631b2d :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 30)
    (hints := (join 320
        [0x2e000270002e000270002f000270002f000270002f000270002f0002600030000260003000026,
        0x2b000280002c000280002c000280002c000270002d000270002d000270002d000270002e00027,
        0x2a000290002a000290002a000290002a000280002b00028])) (by decide +kernel)

theorem rowBound1195 : RowSum cellPiece15 2310 2352 0x29fffffffffffffffffffff9cec04
    0x2a000000000000000000000631a2f :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 30)
    (hints := (join 320
        [0x2e000270002f000270002f000270002f000270002f00027000300002700030000270003000027,
        0x2b000280002c000280002c000280002c000280002d000270002d000270002d000270002e00027,
        0x2a000290002a000290002a000290002b000290002b00028])) (by decide +kernel)

theorem rowBound1196 : RowSum cellPiece15 2352 2394 0x29fffffffffffffffffffff9cec7f
    0x2a000000000000000000000631aaa :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 30)
    (hints := (join 320
        [0x2e000270002e000270002f000270002f000270002f00027000300002700030000260003000026,
        0x2b000280002c000280002c000280002c000280002d000270002d000270002d000270002e00027,
        0x2a000290002a000290002a000290002a000290002b00028])) (by decide +kernel)

theorem fileBound55 : RowSum cellPiece15 2142 2394 0xfbffffffffffffffffffffdad89d5
    0xfc000000000000000000002529ed7 :=
  ((rowBound1191.join (rowBound1192.join rowBound1193)).join (rowBound1194.join (rowBound1195.join
      rowBound1196))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
