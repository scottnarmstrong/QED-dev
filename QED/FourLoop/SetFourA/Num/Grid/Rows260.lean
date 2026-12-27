/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 64, part 260

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound5758 : RowSum cellPiece64 5814 5848 0x2200000000000000000002bf5cd2d
    0x2200000000000000000002c9c674e :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 584 35)
    (hints := (join 320
        [0x1c0001c0001c0001c0001c0001c0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b,
        0x200001e0001d0001d0001d0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c,
        0x2700022])) (by decide +kernel)

theorem rowBound5759 : RowSum cellPiece64 5848 5882 0x2200000000000000000000ef0ccb6
    0x2200000000000000000000f9766d7 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1315 62)
    (hints := (join 320
        [0x7f0007f0007f0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e,
        0x83000810008000080000800007f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007f,
        0x8a00085])) (by decide +kernel)

theorem rowBound5760 : RowSum cellPiece64 5882 5916 0x2200000000000000000002c655886
    0x2200000000000000000002d0bf2a7 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 584 35)
    (hints := (join 320
        [0x1c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c,
        0x200001f0001e0001d0001d0001d0001d0001c0001c0001c0001c0001c0001c0001c0001c0001c,
        0x2700023])) (by decide +kernel)

theorem rowBound5761 : RowSum cellPiece64 5916 5950 0x2200000000000000000001037bf1f
    0x22000000000000000000010de5940 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1315 62)
    (hints := (join 320
        [0x7e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e,
        0x8200081000800007f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007e0007e0007e,
        0x8900085])) (by decide +kernel)

theorem rowBound5762 : RowSum cellPiece64 5950 5984 0x2200000000000000000002cd31a37
    0x2200000000000000000002d79b458 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 584 35)
    (hints := (join 320
        [0x1c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c,
        0x210001f0001e0001e0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001c,
        0x2800023])) (by decide +kernel)

theorem rowBound5763 : RowSum cellPiece64 5984 6018 0x2200000000000000000001185d4a2
    0x220000000000000000000122c6ec3 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1315 62)
    (hints := (join 320
        [0x7e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e,
        0x82000810007f0007f0007f0007f0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e,
        0x8900084])) (by decide +kernel)

theorem rowBound5764 : RowSum cellPiece64 6018 6052 0x2200000000000000000002d3f1564
    0x2200000000000000000002de5af85 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 585 35)
    (hints := (join 320
        [0x1d0001d0001d0001d0001d0001d0001d0001c0001c0001c0001c0001c0001c0001c0001c0001c,
        0x210001f0001e0001e0001e0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d,
        0x2800023])) (by decide +kernel)

theorem rowBound5765 : RowSum cellPiece64 6052 6086 0x22000000000000000000012d83c9b
    0x220000000000000000000137ed6bc :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1314 62)
    (hints := (join 320
        [0x7e0007e0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d,
        0x82000800007f0007f0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e,
        0x8900084])) (by decide +kernel)

theorem rowBound5766 : RowSum cellPiece64 6086 6120 0x2200000000000000000002da94d82
    0x2200000000000000000002e4fe7a3 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 585 35)
    (hints := (join 320
        [0x1d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d,
        0x21000200001f0001e0001e0001e0001e0001d0001d0001d0001d0001d0001d0001d0001d0001d,
        0x2800024])) (by decide +kernel)

theorem rowBound5767 : RowSum cellPiece64 6120 6154 0x220000000000000000000142c0e70
    0x22000000000000000000014d2a891 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1314 62)
    (hints := (join 320
        [0x7d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d,
        0x81000800007f0007e0007e0007e0007e0007e0007e0007e0007e0007d0007d0007d0007d0007d,
        0x8800084])) (by decide +kernel)

theorem rowBound5768 : RowSum cellPiece64 6154 6188 0x2200000000000000000002e11c647
    0x2200000000000000000002eb86068 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 586 35)
    (hints := (join 320
        [0x1d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d,
        0x22000200001f0001f0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e,
        0x2900024])) (by decide +kernel)

theorem rowBound5769 : RowSum cellPiece64 6188 6222 0x220000000000000000000157e66ea
    0x2200000000000000000001625010b :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1289 61)
    (hints := (join 320
        [0x7d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d,
        0x810007f0007e0007e0007e0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d,
        0x8800083])) (by decide +kernel)

theorem rowBound5770 : RowSum cellPiece64 6222 6256 0x2200000000000000000002e7883a2
    0x2200000000000000000002f1f1dc3 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 586 35)
    (hints := (join 320
        [0x1e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001d0001d0001d,
        0x22000210001f0001f0001f0001f0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e,
        0x2900024])) (by decide +kernel)

theorem rowBound5771 : RowSum cellPiece64 6256 6290 0x22000000000000000000016cc84da
    0x22000000000000000000017731efb :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1288 61)
    (hints := (join 320
        [0x7d0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c,
        0x810007f0007e0007e0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d,
        0x8800083])) (by decide +kernel)

theorem rowBound5772 : RowSum cellPiece64 6290 6324 0x2200000000000000000002edd89aa
    0x2200000000000000000002f8423cb :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 587 35)
    (hints := (join 320
        [0x1e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e,
        0x2200021000200001f0001f0001f0001f0001f0001f0001f0001f0001e0001e0001e0001e0001e,
        0x2900025])) (by decide +kernel)

theorem rowBound5773 : RowSum cellPiece64 6324 6358 0x2200000000000000000001813e28c
    0x22000000000000000000018ba7cad :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1288 61)
    (hints := (join 320
        [0x7c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c,
        0x800007f0007e0007d0007d0007d0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c,
        0x8700082])) (by decide +kernel)

theorem rowBound5774 : RowSum cellPiece64 6358 6392 0x2200000000000000000002f40dc91
    0x2200000000000000000002fe776b2 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 611 37)
    (hints := (join 320
        [0x1f0001f0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e,
        0x23000210002000020000200001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f,
        0x2a00025])) (by decide +kernel)

theorem rowBound5775 : RowSum cellPiece64 6392 6426 0x22000000000000000000019524a27
    0x22000000000000000000019f8e448 :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1288 61)
    (hints := (join 320
        [0x7c0007c0007c0007c0007c0007c0007c0007b0007b0007b0007b0007b0007b0007b0007b0007b,
        0x800007e0007d0007d0007d0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c,
        0x8700082])) (by decide +kernel)

theorem rowBound5776 : RowSum cellPiece64 6426 6460 0x2200000000000000000002fa280a1
    0x22000000000000000000030491ac2 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 612 37)
    (hints := (join 320
        [0x1f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f,
        0x2300022000210002000020000200001f0001f0001f0001f0001f0001f0001f0001f0001f0001f,
        0x2a00025])) (by decide +kernel)

theorem fileBound260 : RowSum cellPiece64 5814 6460 0x28600000000000000000027fc5978e
    0x28600000000000000000028c230801 :=
  ((((rowBound5758.join rowBound5759).join (rowBound5760.join rowBound5761)).join
      ((rowBound5762.join rowBound5763).join (rowBound5764.join (rowBound5765.join
      rowBound5766)))).join (((rowBound5767.join rowBound5768).join (rowBound5769.join
      (rowBound5770.join rowBound5771))).join ((rowBound5772.join rowBound5773).join
      (rowBound5774.join (rowBound5775.join rowBound5776))))).round (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
