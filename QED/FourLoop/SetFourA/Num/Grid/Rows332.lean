/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 332

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound7098 : RowSum cellPiece70 5332 5363 0x1efffffffffffffffffffffb40c93
    0x1f0000000000000000000004bf376 :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1584 74)
    (hints := (join 320
        [0xa6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6,
        0xb1000ac000aa000a8000a7000a7000a7000a6000a6000a6000a6000a6000a6000a6000a6]))
        (by decide +kernel)

theorem rowBound7099 : RowSum cellPiece70 5363 5394 0x1efffffffffffffffffffffb40c9d
    0x1f0000000000000000000004bf380 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 583 37)
    (hints := (join 320
        [0x1c0001c0001c0001c0001c0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b,
        0x2700022000200001e0001d0001d0001d0001c0001c0001c0001c0001c0001c0001c0001c]))
        (by decide +kernel)

theorem rowBound7100 : RowSum cellPiece70 5394 5425 0x1efffffffffffffffffffffb40c94
    0x1f0000000000000000000004bf377 :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1584 74)
    (hints := (join 320
        [0xa6000a6000a6000a6000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5,
        0xb0000ac000a9000a8000a7000a7000a6000a6000a6000a6000a6000a6000a6000a6000a6]))
        (by decide +kernel)

theorem rowBound7101 : RowSum cellPiece70 5425 5456 0x1efffffffffffffffffffffb40c9e
    0x1f0000000000000000000004bf381 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 584 37)
    (hints := (join 320
        [0x1c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c,
        0x2700022000200001e0001e0001d0001d0001d0001c0001c0001c0001c0001c0001c0001c]))
        (by decide +kernel)

theorem rowBound7102 : RowSum cellPiece70 5456 5487 0x1efffffffffffffffffffffb40c94
    0x1f0000000000000000000004bf377 :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1583 74)
    (hints := (join 320
        [0xa5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5,
        0xb0000ab000a9000a7000a7000a6000a6000a6000a6000a6000a6000a6000a6000a6000a5]))
        (by decide +kernel)

theorem rowBound7103 : RowSum cellPiece70 5487 5518 0x1efffffffffffffffffffffb40c9e
    0x1f0000000000000000000004bf381 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 584 37)
    (hints := (join 320
        [0x1c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c,
        0x2700022000200001f0001e0001e0001d0001d0001d0001d0001d0001d0001d0001d0001d]))
        (by decide +kernel)

theorem rowBound7104 : RowSum cellPiece70 5518 5549 0x1efffffffffffffffffffffb40c94
    0x1f0000000000000000000004bf377 :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1582 74)
    (hints := (join 320
        [0xa5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5,
        0xb0000ab000a9000a7000a6000a6000a6000a5000a5000a5000a5000a5000a5000a5000a5]))
        (by decide +kernel)

theorem rowBound7105 : RowSum cellPiece70 5549 5580 0x1efffffffffffffffffffffb40c9e
    0x1f0000000000000000000004bf381 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 584 37)
    (hints := (join 320
        [0x1d0001d0001d0001d0001d0001d0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c,
        0x2800023000210001f0001e0001e0001e0001d0001d0001d0001d0001d0001d0001d0001d]))
        (by decide +kernel)

theorem rowBound7106 : RowSum cellPiece70 5580 5611 0x1efffffffffffffffffffffb40c95
    0x1f0000000000000000000004bf378 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1558 73)
    (hints := (join 320
        [0xa5000a5000a5000a5000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4,
        0xaf000ab000a8000a7000a6000a6000a5000a5000a5000a5000a5000a5000a5000a5000a5]))
        (by decide +kernel)

theorem rowBound7107 : RowSum cellPiece70 5611 5642 0x1efffffffffffffffffffffb40c9e
    0x1f0000000000000000000004bf381 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 585 37)
    (hints := (join 320
        [0x1d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d,
        0x2800023000210001f0001f0001e0001e0001e0001d0001d0001d0001d0001d0001d0001d]))
        (by decide +kernel)

theorem rowBound7108 : RowSum cellPiece70 5642 5673 0x1efffffffffffffffffffffb40c95
    0x1f0000000000000000000004bf378 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1558 73)
    (hints := (join 320
        [0xa4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4,
        0xaf000aa000a8000a6000a6000a5000a5000a5000a5000a5000a5000a5000a4000a4000a4]))
        (by decide +kernel)

theorem rowBound7109 : RowSum cellPiece70 5673 5704 0x1efffffffffffffffffffffb40c9e
    0x1f0000000000000000000004bf381 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 586 37)
    (hints := (join 320
        [0x1e0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d,
        0x280002300021000200001f0001f0001e0001e0001e0001e0001e0001e0001e0001e0001e]))
        (by decide +kernel)

theorem rowBound7110 : RowSum cellPiece70 5704 5735 0x1efffffffffffffffffffffb40c96
    0x1f0000000000000000000004bf379 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1557 73)
    (hints := (join 320
        [0xa4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4000a4,
        0xaf000aa000a8000a6000a5000a5000a5000a4000a4000a4000a4000a4000a4000a4000a4]))
        (by decide +kernel)

theorem rowBound7111 : RowSum cellPiece70 5735 5766 0x1efffffffffffffffffffffb40c9e
    0x1f0000000000000000000004bf381 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 586 37)
    (hints := (join 320
        [0x1e0001e0001e0001e0001e0001e0001e0001e0001d0001d0001d0001d0001d0001d0001d0001d,
        0x290002400022000200001f0001f0001f0001e0001e0001e0001e0001e0001e0001e0001e]))
        (by decide +kernel)

theorem rowBound7112 : RowSum cellPiece70 5766 5797 0x1efffffffffffffffffffffb40c96
    0x1f0000000000000000000004bf379 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1557 73)
    (hints := (join 320
        [0xa4000a4000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3,
        0xae000a9000a7000a6000a5000a5000a4000a4000a4000a4000a4000a4000a4000a4000a4]))
        (by decide +kernel)

theorem rowBound7113 : RowSum cellPiece70 5797 5828 0x1efffffffffffffffffffffb40c9f
    0x1f0000000000000000000004bf382 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 611 39)
    (hints := (join 320
        [0x1e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e,
        0x29000240002200020000200001f0001f0001f0001e0001e0001e0001e0001e0001e0001e]))
        (by decide +kernel)

theorem rowBound7114 : RowSum cellPiece70 5828 5859 0x1efffffffffffffffffffffb40c97
    0x1f0000000000000000000004bf37a :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1556 73)
    (hints := (join 320
        [0xa3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3000a3,
        0xae000a9000a7000a5000a5000a4000a4000a4000a3000a3000a3000a3000a3000a3000a3]))
        (by decide +kernel)

theorem rowBound7115 : RowSum cellPiece70 5859 5890 0x1efffffffffffffffffffffb40c9f
    0x1f0000000000000000000004bf382 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 611 39)
    (hints := (join 320
        [0x1f0001f0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e,
        0x2900025000220002100020000200001f0001f0001f0001f0001f0001f0001f0001f0001f]))
        (by decide +kernel)

theorem rowBound7116 : RowSum cellPiece70 5890 5921 0x1efffffffffffffffffffffb40c97
    0x1f0000000000000000000004bf37a :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1556 73)
    (hints := (join 320
        [0xa3000a3000a3000a3000a3000a3000a3000a3000a2000a2000a2000a2000a2000a2000a2000a2,
        0xad000a9000a6000a5000a4000a4000a3000a3000a3000a3000a3000a3000a3000a3000a3]))
        (by decide +kernel)

theorem rowBound7117 : RowSum cellPiece70 5921 5952 0x1efffffffffffffffffffffb40c9f
    0x1f0000000000000000000004bf382 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 612 39)
    (hints := (join 320
        [0x1f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f,
        0x2a0002500023000210002000020000200001f0001f0001f0001f0001f0001f0001f0001f]))
        (by decide +kernel)

theorem fileBound332 : RowSum cellPiece70 5332 5952 0x26bffffffffffffffffffffa10fc01
    0x26c000000000000000000005ef05bd :=
  ((((rowBound7098.join rowBound7099).join (rowBound7100.join (rowBound7101.join
      rowBound7102))).join ((rowBound7103.join rowBound7104).join (rowBound7105.join
      (rowBound7106.join rowBound7107)))).join (((rowBound7108.join rowBound7109).join
      (rowBound7110.join (rowBound7111.join rowBound7112))).join ((rowBound7113.join
      rowBound7114).join (rowBound7115.join (rowBound7116.join rowBound7117))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
