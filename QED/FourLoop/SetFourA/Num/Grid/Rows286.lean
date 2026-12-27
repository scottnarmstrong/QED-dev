/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 66, part 286

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6253 : RowSum cellPiece66 7920 7953 0x20fffffffffffffffffffffcbe612
    0x21000000000000000000000679ca1 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1315 63)
    (hints := (join 320
        [0x7f0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e,
        0x85000820008100080000800007f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007f, 0x89]))
        (by decide +kernel)

theorem rowBound6254 : RowSum cellPiece66 7953 7986 0x20fffffffffffffffffffffd42229
    0x210000000000000000000006fd8b8 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 698 41)
    (hints := (join 320
        [0x29000290002900029000290002900029000290002900029000290002900029000290002900029,
        0x2f0002d0002c0002b0002a0002a0002a000290002900029000290002900029000290002900029, 0x34]))
        (by decide +kernel)

theorem rowBound6255 : RowSum cellPiece66 7986 8019 0x20fffffffffffffffffffffcc1c2d
    0x2100000000000000000000067d2bc :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1315 63)
    (hints := (join 320
        [0x7e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e,
        0x840008200080000800007f0007f0007f0007e0007e0007e0007e0007e0007e0007e0007e0007e, 0x89]))
        (by decide +kernel)

theorem rowBound6256 : RowSum cellPiece66 8019 8052 0x20fffffffffffffffffffffd44998
    0x21000000000000000000000700027 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 698 41)
    (hints := (join 320
        [0x2a0002a0002a0002a000290002900029000290002900029000290002900029000290002900029,
        0x300002e0002c0002b0002b0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a, 0x35]))
        (by decide +kernel)

theorem rowBound6257 : RowSum cellPiece66 8052 8085 0x20fffffffffffffffffffffcc5140
    0x210000000000000000000006807cf :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1314 63)
    (hints := (join 320
        [0x7e0007e0007e0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d,
        0x8400082000800007f0007f0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e, 0x89]))
        (by decide +kernel)

theorem rowBound6258 : RowSum cellPiece66 8085 8118 0x20fffffffffffffffffffffd47046
    0x210000000000000000000007026d5 :=
  rowCheck_sound constants144_valid (E := rowFormat 200 442 675 39)
    (hints := (join 320
        [0x2a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a,
        0x300002e0002d0002c0002b0002b0002b0002a0002a0002a0002a0002a0002a0002a0002a0002a, 0x35]))
        (by decide +kernel)

theorem rowBound6259 : RowSum cellPiece66 8118 8151 0x20fffffffffffffffffffffcc8569
    0x21000000000000000000000683bf8 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1313 63)
    (hints := (join 320
        [0x7d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d,
        0x8300081000800007f0007e0007e0007e0007d0007d0007d0007d0007d0007d0007d0007d0007d, 0x88]))
        (by decide +kernel)

theorem rowBound6260 : RowSum cellPiece66 8151 8184 0x20fffffffffffffffffffffd49633
    0x21000000000000000000000704cc2 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 700 41)
    (hints := (join 320
        [0x2b0002b0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a,
        0x310002e0002d0002c0002c0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b, 0x36]))
        (by decide +kernel)

theorem rowBound6261 : RowSum cellPiece66 8184 8217 0x20fffffffffffffffffffffccb8bf
    0x21000000000000000000000686f4e :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1313 63)
    (hints := (join 320
        [0x7d0007d0007d0007d0007d0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c,
        0x83000810007f0007e0007e0007e0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d, 0x88]))
        (by decide +kernel)

theorem rowBound6262 : RowSum cellPiece66 8217 8250 0x20fffffffffffffffffffffd4bb60
    0x210000000000000000000007071ef :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 700 41)
    (hints := (join 320
        [0x2b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b,
        0x310002f0002d0002c0002c0002c0002c0002b0002b0002b0002b0002b0002b0002b0002b0002b, 0x36]))
        (by decide +kernel)

theorem rowBound6263 : RowSum cellPiece66 8250 8283 0x20fffffffffffffffffffffcceb58
    0x2100000000000000000000068a1e7 :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1288 62)
    (hints := (join 320
        [0x7c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c,
        0x82000800007f0007e0007d0007d0007d0007d0007d0007d0007d0007d0007c0007c0007c0007c, 0x87]))
        (by decide +kernel)

theorem rowBound6264 : RowSum cellPiece66 8283 8316 0x20fffffffffffffffffffffd4dfce
    0x2100000000000000000000070965d :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 701 41)
    (hints := (join 320
        [0x2b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b,
        0x320002f0002e0002d0002d0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c, 0x36]))
        (by decide +kernel)

theorem rowBound6265 : RowSum cellPiece66 8316 8349 0x20fffffffffffffffffffffcd1d48
    0x2100000000000000000000068d3d7 :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1288 62)
    (hints := (join 320
        [0x7c0007c0007c0007c0007c0007c0007c0007c0007b0007b0007b0007b0007b0007b0007b0007b,
        0x82000800007e0007d0007d0007d0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c, 0x87]))
        (by decide +kernel)

theorem rowBound6266 : RowSum cellPiece66 8349 8382 0x20fffffffffffffffffffffd5037c
    0x2100000000000000000000070ba0b :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 701 41)
    (hints := (join 320
        [0x2c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c,
        0x32000300002e0002d0002d0002d0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c, 0x37]))
        (by decide +kernel)

theorem rowBound6267 : RowSum cellPiece66 8382 8415 0x20fffffffffffffffffffffcd4e9c
    0x2100000000000000000000069052b :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1287 62)
    (hints := (join 320
        [0x7b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b,
        0x820007f0007e0007d0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007b0007b, 0x86]))
        (by decide +kernel)

theorem rowBound6268 : RowSum cellPiece66 8415 8448 0x20fffffffffffffffffffffd5266c
    0x2100000000000000000000070dcfb :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 702 41)
    (hints := (join 320
        [0x2c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c,
        0x33000300002f0002e0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002c, 0x37]))
        (by decide +kernel)

theorem rowBound6269 : RowSum cellPiece66 8448 8481 0x20fffffffffffffffffffffcd7f64
    0x210000000000000000000006935f3 :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1287 62)
    (hints := (join 320
        [0x7b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b,
        0x810007f0007d0007c0007c0007c0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b, 0x86]))
        (by decide +kernel)

theorem rowBound6270 : RowSum cellPiece66 8481 8514 0x20fffffffffffffffffffffd5489e
    0x2100000000000000000000070ff2d :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 702 41)
    (hints := (join 320
        [0x2d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002c0002c0002c0002c0002c0002c,
        0x33000310002f0002e0002e0002e0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d, 0x38]))
        (by decide +kernel)

theorem rowBound6271 : RowSum cellPiece66 8514 8547 0x20fffffffffffffffffffffcdafaa
    0x21000000000000000000000696639 :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1286 62)
    (hints := (join 320
        [0x7a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a,
        0x810007e0007d0007c0007c0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007a, 0x85]))
        (by decide +kernel)

theorem rowBound6272 : RowSum cellPiece66 8547 8580 0x20fffffffffffffffffffffd56a12
    0x210000000000000000000007120a1 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 703 41)
    (hints := (join 320
        [0x2d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d,
        0x3300031000300002f0002e0002e0002e0002e0002e0002e0002e0002e0002e0002d0002d0002d, 0x38]))
        (by decide +kernel)

theorem fileBound286 : RowSum cellPiece66 7920 8580 0x293ffffffffffffffffffffc5001f1
    0x2940000000000000000000087a451d :=
  ((((rowBound6253.join rowBound6254).join (rowBound6255.join (rowBound6256.join
      rowBound6257))).join ((rowBound6258.join rowBound6259).join (rowBound6260.join
      (rowBound6261.join rowBound6262)))).join (((rowBound6263.join rowBound6264).join
      (rowBound6265.join (rowBound6266.join rowBound6267))).join ((rowBound6268.join
      rowBound6269).join (rowBound6270.join (rowBound6271.join rowBound6272))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
