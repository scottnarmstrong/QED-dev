/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 337

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound7198 : RowSum cellPiece70 8432 8463 0x1efffffffffffffffffffffb40c9f
    0x1f0000000000000000000004bf382 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1436 69)
    (hints := (join 320
        [0x91000910009100091000910009100091000910009100091000910009100091000910009100091,
        0x9c0009700095000930009200092000920009100091000910009100091000910009100091]))
        (by decide +kernel)

theorem rowBound7199 : RowSum cellPiece70 8463 8494 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 732 43)
    (hints := (join 320
        [0x31000310003100030000300003000030000300003000030000300003000030000300003000030,
        0x3b0003600034000330003200032000310003100031000310003100031000310003100031]))
        (by decide +kernel)

theorem rowBound7200 : RowSum cellPiece70 8494 8525 0x1efffffffffffffffffffffb40c9f
    0x1f0000000000000000000004bf382 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1459 70)
    (hints := (join 320
        [0x91000910009100090000900009000090000900009000090000900009000090000900009000090,
        0x9b0009700094000930009200092000910009100091000910009100091000910009100091]))
        (by decide +kernel)

theorem rowBound7201 : RowSum cellPiece70 8525 8556 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 732 43)
    (hints := (join 320
        [0x31000310003100031000310003100031000310003100031000310003100031000310003100031,
        0x3c0003700035000330003200032000320003100031000310003100031000310003100031]))
        (by decide +kernel)

theorem rowBound7202 : RowSum cellPiece70 8556 8587 0x1efffffffffffffffffffffb40c9f
    0x1f0000000000000000000004bf382 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1459 70)
    (hints := (join 320
        [0x90000900009000090000900009000090000900009000090000900009000090000900009000090,
        0x9b0009600094000920009100091000910009100090000900009000090000900009000090]))
        (by decide +kernel)

theorem rowBound7203 : RowSum cellPiece70 8587 8618 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 733 43)
    (hints := (join 320
        [0x32000320003200031000310003100031000310003100031000310003100031000310003100031,
        0x3c0003700035000340003300033000320003200032000320003200032000320003200032]))
        (by decide +kernel)

theorem rowBound7204 : RowSum cellPiece70 8618 8649 0x1efffffffffffffffffffffb40c9f
    0x1f0000000000000000000004bf382 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1458 70)
    (hints := (join 320
        [0x900009000090000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f,
        0x9a0009600093000920009100091000900009000090000900009000090000900009000090]))
        (by decide +kernel)

theorem rowBound7205 : RowSum cellPiece70 8649 8680 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 733 43)
    (hints := (join 320
        [0x32000320003200032000320003200032000320003200032000320003200032000320003200032,
        0x3d0003800036000340003300033000330003200032000320003200032000320003200032]))
        (by decide +kernel)

theorem rowBound7206 : RowSum cellPiece70 8680 8711 0x1efffffffffffffffffffffb40c9f
    0x1f0000000000000000000004bf382 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1434 69)
    (hints := (join 320
        [0x8f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f,
        0x9a000950009300091000900009000090000900008f0008f0008f0008f0008f0008f0008f]))
        (by decide +kernel)

theorem rowBound7207 : RowSum cellPiece70 8711 8742 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants144_valid (E := rowFormat 224 490 758 44)
    (hints := (join 320
        [0x33000330003300032000320003200032000320003200032000320003200032000320003200032,
        0x3d0003800036000350003400034000330003300033000330003300033000330003300033]))
        (by decide +kernel)

theorem rowBound7208 : RowSum cellPiece70 8742 8773 0x1efffffffffffffffffffffb40c9f
    0x1f0000000000000000000004bf382 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1433 69)
    (hints := (join 320
        [0x8f0008f0008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9900095000920009100090000900008f0008f0008f0008f0008f0008f0008f0008f0008f]))
        (by decide +kernel)

theorem rowBound7209 : RowSum cellPiece70 8773 8804 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants144_valid (E := rowFormat 224 490 759 44)
    (hints := (join 320
        [0x33000330003300033000330003300033000330003300033000330003300033000330003300033,
        0x3e0003900037000350003400034000340003300033000330003300033000330003300033]))
        (by decide +kernel)

theorem rowBound7210 : RowSum cellPiece70 8804 8835 0x1efffffffffffffffffffffb40c9f
    0x1f0000000000000000000004bf382 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1432 69)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x99000940009200090000900008f0008f0008f0008e0008e0008e0008e0008e0008e0008e]))
        (by decide +kernel)

theorem rowBound7211 : RowSum cellPiece70 8835 8866 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants144_valid (E := rowFormat 224 490 759 44)
    (hints := (join 320
        [0x34000340003400033000330003300033000330003300033000330003300033000330003300033,
        0x3e0003900037000360003500035000340003400034000340003400034000340003400034]))
        (by decide +kernel)

theorem rowBound7212 : RowSum cellPiece70 8866 8897 0x1efffffffffffffffffffffb40c9f
    0x1f0000000000000000000004bf382 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1431 69)
    (hints := (join 320
        [0x8e0008e0008e0008e0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x980009400091000900008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e]))
        (by decide +kernel)

theorem rowBound7213 : RowSum cellPiece70 8897 8928 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants144_valid (E := rowFormat 224 490 760 44)
    (hints := (join 320
        [0x34000340003400034000340003400034000340003400034000340003400034000340003400034,
        0x3f0003a00038000360003500035000350003400034000340003400034000340003400034]))
        (by decide +kernel)

theorem rowBound7214 : RowSum cellPiece70 8928 8959 0x1efffffffffffffffffffffb40c9f
    0x1f0000000000000000000004bf382 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1431 69)
    (hints := (join 320
        [0x8d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x9800093000910008f0008e0008e0008e0008e0008d0008d0008d0008d0008d0008d0008d]))
        (by decide +kernel)

theorem rowBound7215 : RowSum cellPiece70 8959 8990 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants144_valid (E := rowFormat 224 490 761 44)
    (hints := (join 320
        [0x35000350003500034000340003400034000340003400034000340003400034000340003400034,
        0x3f0003a00038000370003600036000350003500035000350003500035000350003500035]))
        (by decide +kernel)

theorem rowBound7216 : RowSum cellPiece70 8990 9021 0x1efffffffffffffffffffffb40ca0
    0x1f0000000000000000000004bf383 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1430 69)
    (hints := (join 320
        [0x8d0008d0008d0008d0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c,
        0x9700093000900008f0008e0008e0008d0008d0008d0008d0008d0008d0008d0008d0008d]))
        (by decide +kernel)

theorem rowBound7217 : RowSum cellPiece70 9021 9052 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants144_valid (E := rowFormat 224 490 761 44)
    (hints := (join 320
        [0x35000350003500035000350003500035000350003500035000350003500035000350003500035,
        0x400003b00039000370003600036000360003500035000350003500035000350003500035]))
        (by decide +kernel)

theorem fileBound337 : RowSum cellPiece70 8432 9052 0x26bffffffffffffffffffffa10fc9c
    0x26c000000000000000000005ef0658 :=
  ((((rowBound7198.join rowBound7199).join (rowBound7200.join (rowBound7201.join
      rowBound7202))).join ((rowBound7203.join rowBound7204).join (rowBound7205.join
      (rowBound7206.join rowBound7207)))).join (((rowBound7208.join rowBound7209).join
      (rowBound7210.join (rowBound7211.join rowBound7212))).join ((rowBound7213.join
      rowBound7214).join (rowBound7215.join (rowBound7216.join rowBound7217))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
