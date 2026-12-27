/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 41, part 105

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound2722 : RowSum cellPiece41 2150 2171 0x15000000204e290352c82b767d99a
    0x15000000204e290352c82b8004bb5 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 622 28)
    (hints := (join 320
        [0x29000290002900029000290002900029000290002900029000290002900029000290002900029,
        0x2900029000290002900029])) (by decide +kernel)

theorem rowBound2723 : RowSum cellPiece41 2171 2193 0x160000001184bfcc96af189014281
    0x160000001184bfcc96af189a0f700 :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 649 28)
    (hints := (join 320 [0x0,
        0x29000290002900029000290002900029000290002900029000290000000000000000000000000,
        0x35000300002e0002d0002b0002b0002a0002a0002a0002a00029])) (by decide +kernel)

theorem rowBound2724 : RowSum cellPiece41 2193 2214 0x150000001524c63d19ea242741444
    0x150000001524c63d19ea2430c865f :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 623 28)
    (hints := (join 320
        [0x2a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a,
        0x2a0002a0002a0002a0002a])) (by decide +kernel)

theorem rowBound2725 : RowSum cellPiece41 2214 2236 0x160000000b88dc6f4940f9a6c8dba
    0x160000000b88dc6f4940f9b0c4239 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 627 28)
    (hints := (join 320 [0x0,
        0x2a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0000000000000000000000000,
        0x36000310002f0002e0002c0002c0002b0002b0002b0002b0002a])) (by decide +kernel)

theorem rowBound2726 : RowSum cellPiece41 2236 2257 0x150000001d7a9daa7aab99e44ad60
    0x150000001d7a9daa7aab99edd1f7b :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 622 28)
    (hints := (join 320
        [0x29000290002900029000290002900029000290002900029000290002900029000290002900029,
        0x2900029000290002900029])) (by decide +kernel)

theorem rowBound2727 : RowSum cellPiece41 2257 2279 0x16000000100243372de591fcfbafd
    0x16000000100243372de59206f6f7c :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 649 28)
    (hints := (join 320 [0x0,
        0x29000290002900029000290002900029000290002900029000290000000000000000000000000,
        0x35000310002e0002d0002c0002b0002a0002a0002a0002a0002a])) (by decide +kernel)

theorem rowBound2728 : RowSum cellPiece41 2279 2300 0x1500000017dbab24647c70d1418a5
    0x1500000017dbab24647c70dac8ac0 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 623 28)
    (hints := (join 320
        [0x29000290002900029000290002900029000290002900029000290002900029000290002900029,
        0x2a0002a0002a0002a0002a])) (by decide +kernel)

theorem rowBound2729 : RowSum cellPiece41 2300 2322 0x160000000cfec79e5d5c7c2f7d7a3
    0x160000000cfec79e5d5c7c3978c22 :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 650 28)
    (hints := (join 320 [0x0,
        0x2a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0000000000000000000000000,
        0x36000310002f0002d0002c0002b0002b0002b0002a0002a0002a])) (by decide +kernel)

theorem rowBound2730 : RowSum cellPiece41 2322 2343 0x150000001aa635e2ddbd3432f23fb
    0x150000001aa635e2ddbd343c79616 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 623 28)
    (hints := (join 320
        [0x29000290002900029000290002900029000290002900029000290002900029000290002900029,
        0x2900029000290002900029])) (by decide +kernel)

theorem rowBound2731 : RowSum cellPiece41 2343 2365 0x160000000e7e5901fbf7860a635e6
    0x160000000e7e5901fbf786145ea65 :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 650 28)
    (hints := (join 320 [0x0,
        0x2a0002a0002a0002a0002a0002a0002a0002a0002a0002a000290000000000000000000000000,
        0x36000310002f0002d0002c0002b0002b0002a0002a0002a0002a])) (by decide +kernel)

theorem fileBound105 : RowSum cellPiece41 2150 2365 0xd7000000cdfc6e0590c134f3f709f
    0xd7000000cdfc6e0590c13555831a1 :=
  (((rowBound2722.join rowBound2723).join (rowBound2724.join (rowBound2725.join rowBound2726))).join
      ((rowBound2727.join rowBound2728).join (rowBound2729.join (rowBound2730.join
      rowBound2731)))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
