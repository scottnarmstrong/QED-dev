/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 68, part 312

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6741 : RowSum cellPiece68 8992 9024 0x1ffffffffffffffffffffffb49c85
    0x200000000000000000000004b9b20 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 734 42)
    (hints := (join 320
        [0x32000320003200032000320003200032000320003200032000320003200032000320003200032,
        0x3d000380003600035000340003300033000330003300033000330003300033000330003300032]))
        (by decide +kernel)

theorem rowBound6742 : RowSum cellPiece68 9024 9056 0x1ffffffffffffffffffffffb496e4
    0x200000000000000000000004b957f :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1320 64)
    (hints := (join 320
        [0x82000820008200082000820008200082000820008200082000820008100081000810008100081,
        0x8d000880008600084000830008300083000820008200082000820008200082000820008200082]))
        (by decide +kernel)

theorem rowBound6743 : RowSum cellPiece68 9056 9088 0x1ffffffffffffffffffffffb49c9b
    0x200000000000000000000004b9b36 :=
  rowCheck_sound constants144_valid (E := rowFormat 224 490 758 43)
    (hints := (join 320
        [0x33000330003300033000330003300033000330003300033000330003300033000330003300033,
        0x3e000390003700035000340003400034000330003300033000330003300033000330003300033]))
        (by decide +kernel)

theorem rowBound6744 : RowSum cellPiece68 9088 9120 0x1ffffffffffffffffffffffb49706
    0x200000000000000000000004b95a1 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1319 64)
    (hints := (join 320
        [0x81000810008100081000810008100081000810008100081000810008100081000810008100081,
        0x8c000870008500084000830008200082000820008200082000820008200082000820008200081]))
        (by decide +kernel)

theorem rowBound6745 : RowSum cellPiece68 9120 9152 0x1ffffffffffffffffffffffb49cb0
    0x200000000000000000000004b9b4b :=
  rowCheck_sound constants144_valid (E := rowFormat 224 490 759 43)
    (hints := (join 320
        [0x33000330003300033000330003300033000330003300033000330003300033000330003300033,
        0x3e000390003700036000350003400034000340003400034000340003400034000340003400033]))
        (by decide +kernel)

theorem rowBound6746 : RowSum cellPiece68 9152 9184 0x1ffffffffffffffffffffffb49727
    0x200000000000000000000004b95c2 :=
  rowCheck_sound constants224_valid (E := rowFormat 384 810 1342 65)
    (hints := (join 320
        [0x81000810008100081000810008100081000810008100081000810008100081000800008000080,
        0x8c000870008500083000820008200082000810008100081000810008100081000810008100081]))
        (by decide +kernel)

theorem rowBound6747 : RowSum cellPiece68 9184 9216 0x1ffffffffffffffffffffffb49cc5
    0x200000000000000000000004b9b60 :=
  rowCheck_sound constants144_valid (E := rowFormat 224 490 760 43)
    (hints := (join 320
        [0x34000340003400034000340003400034000340003400034000340003400034000340003400034,
        0x3f0003a0003800036000350003500035000340003400034000340003400034000340003400034]))
        (by decide +kernel)

theorem rowBound6748 : RowSum cellPiece68 9216 9248 0x1ffffffffffffffffffffffb49748
    0x200000000000000000000004b95e3 :=
  rowCheck_sound constants224_valid (E := rowFormat 384 810 1342 65)
    (hints := (join 320
        [0x80000800008000080000800008000080000800008000080000800008000080000800008000080,
        0x8b000860008400083000820008100081000810008100081000810008100081000810008100080]))
        (by decide +kernel)

theorem rowBound6749 : RowSum cellPiece68 9248 9280 0x1ffffffffffffffffffffffb49cda
    0x200000000000000000000004b9b75 :=
  rowCheck_sound constants144_valid (E := rowFormat 224 490 760 43)
    (hints := (join 320
        [0x34000340003400034000340003400034000340003400034000340003400034000340003400034,
        0x3f0003a0003800037000360003500035000350003500035000350003500035000350003500034]))
        (by decide +kernel)

theorem rowBound6750 : RowSum cellPiece68 9280 9312 0x1ffffffffffffffffffffffb49769
    0x200000000000000000000004b9604 :=
  rowCheck_sound constants224_valid (E := rowFormat 384 810 1341 65)
    (hints := (join 320
        [0x80000800008000080000800008000080000800008000080000800008000080000800008000080,
        0x8b000860008400082000810008100081000800008000080000800008000080000800008000080]))
        (by decide +kernel)

theorem rowBound6751 : RowSum cellPiece68 9312 9344 0x1ffffffffffffffffffffffb49cee
    0x200000000000000000000004b9b89 :=
  rowCheck_sound constants144_valid (E := rowFormat 224 490 761 43)
    (hints := (join 320
        [0x35000350003500035000350003500035000350003500035000350003500035000340003400034,
        0x400003b0003900037000360003600036000350003500035000350003500035000350003500035]))
        (by decide +kernel)

theorem rowBound6752 : RowSum cellPiece68 9344 9376 0x1ffffffffffffffffffffffb4978a
    0x200000000000000000000004b9625 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1316 64)
    (hints := (join 320
        [0x7f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007f,
        0x8a00085000830008200081000800008000080000800008000080000800008000080000800007f]))
        (by decide +kernel)

theorem rowBound6753 : RowSum cellPiece68 9376 9408 0x1ffffffffffffffffffffffb49d01
    0x200000000000000000000004b9b9c :=
  rowCheck_sound constants160_valid (E := rowFormat 232 506 786 45)
    (hints := (join 320
        [0x35000350003500035000350003500035000350003500035000350003500035000350003500035,
        0x400003b0003900038000370003600036000360003600036000360003600036000360003600035]))
        (by decide +kernel)

theorem rowBound6754 : RowSum cellPiece68 9408 9440 0x1ffffffffffffffffffffffb497ab
    0x200000000000000000000004b9646 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1316 64)
    (hints := (join 320
        [0x7f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007e0007e0007e0007e,
        0x8a0008500083000810008000080000800007f0007f0007f0007f0007f0007f0007f0007f0007f]))
        (by decide +kernel)

theorem rowBound6755 : RowSum cellPiece68 9440 9472 0x1ffffffffffffffffffffffb49d14
    0x200000000000000000000004b9baf :=
  rowCheck_sound constants160_valid (E := rowFormat 232 506 786 45)
    (hints := (join 320
        [0x36000360003600036000360003600036000360003600036000360003600036000360003600036,
        0x410003c0003a00038000370003700037000360003600036000360003600036000360003600036]))
        (by decide +kernel)

theorem rowBound6756 : RowSum cellPiece68 9472 9504 0x1ffffffffffffffffffffffb497cb
    0x200000000000000000000004b9666 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1315 64)
    (hints := (join 320
        [0x7e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e,
        0x89000840008200081000800007f0007f0007f0007f0007f0007f0007f0007f0007f0007e0007e]))
        (by decide +kernel)

theorem rowBound6757 : RowSum cellPiece68 9504 9536 0x1ffffffffffffffffffffffb49d27
    0x200000000000000000000004b9bc2 :=
  rowCheck_sound constants144_valid (E := rowFormat 224 490 763 43)
    (hints := (join 320
        [0x36000360003600036000360003600036000360003600036000360003600036000360003600036,
        0x410003c0003a00039000380003700037000370003700037000370003700037000370003700036]))
        (by decide +kernel)

theorem rowBound6758 : RowSum cellPiece68 9536 9568 0x1ffffffffffffffffffffffb497eb
    0x200000000000000000000004b9686 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1314 64)
    (hints := (join 320
        [0x7e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007d0007d0007d0007d0007d0007d,
        0x890008400082000800007f0007f0007f0007e0007e0007e0007e0007e0007e0007e0007e0007e]))
        (by decide +kernel)

theorem rowBound6759 : RowSum cellPiece68 9568 9600 0x1ffffffffffffffffffffffb49d38
    0x200000000000000000000004b9bd3 :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 812 46)
    (hints := (join 320
        [0x37000370003700037000370003700037000370003700037000370003700037000370003700037,
        0x420003d0003b00039000380003800038000370003700037000370003700037000370003700037]))
        (by decide +kernel)

theorem rowBound6760 : RowSum cellPiece68 9600 9632 0x1ffffffffffffffffffffffb4980b
    0x200000000000000000000004b96a6 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1314 64)
    (hints := (join 320
        [0x7d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d,
        0x880008300081000800007f0007e0007e0007e0007e0007e0007e0007e0007e0007e0007d0007d]))
        (by decide +kernel)

theorem rowBound6761 : RowSum cellPiece68 9632 9664 0x1ffffffffffffffffffffffb49d4a
    0x200000000000000000000004b9be5 :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 813 46)
    (hints := (join 320
        [0x37000370003700037000370003700037000370003700037000370003700037000370003700037,
        0x420003d0003b0003a000390003800038000380003800038000380003800038000380003800037]))
        (by decide +kernel)

theorem fileBound312 : RowSum cellPiece68 8992 9664 0x29fffffffffffffffffffff9d0a8d3
    0x2a0000000000000000000006338b8a :=
  ((((rowBound6741.join rowBound6742).join (rowBound6743.join (rowBound6744.join
      rowBound6745))).join ((rowBound6746.join rowBound6747).join (rowBound6748.join
      (rowBound6749.join rowBound6750)))).join (((rowBound6751.join rowBound6752).join
      (rowBound6753.join (rowBound6754.join rowBound6755))).join ((rowBound6756.join
      (rowBound6757.join rowBound6758)).join (rowBound6759.join (rowBound6760.join
      rowBound6761))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
