/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 68, part 313

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6762 : RowSum cellPiece68 9664 9696 0x1ffffffffffffffffffffffb4982b
    0x200000000000000000000004b96c6 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1313 64)
    (hints := (join 320
        [0x7d0007d0007d0007d0007d0007d0007d0007d0007d0007c0007c0007c0007c0007c0007c0007c,
        0x8800083000810007f0007e0007e0007e0007d0007d0007d0007d0007d0007d0007d0007d0007d]))
        (by decide +kernel)

theorem rowBound6763 : RowSum cellPiece68 9696 9728 0x1ffffffffffffffffffffffb49d5b
    0x200000000000000000000004b9bf6 :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 813 46)
    (hints := (join 320
        [0x38000380003800038000380003800038000380003800038000380003800038000380003800038,
        0x430003e0003c0003a000390003900039000380003800038000380003800038000380003800038]))
        (by decide +kernel)

theorem rowBound6764 : RowSum cellPiece68 9728 9760 0x1ffffffffffffffffffffffb4984b
    0x200000000000000000000004b96e6 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1312 64)
    (hints := (join 320
        [0x7c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c,
        0x8700082000800007f0007e0007d0007d0007d0007d0007d0007d0007d0007d0007d0007c0007c]))
        (by decide +kernel)

theorem rowBound6765 : RowSum cellPiece68 9760 9792 0x1ffffffffffffffffffffffb49d6b
    0x200000000000000000000004b9c06 :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 814 46)
    (hints := (join 320
        [0x38000380003800038000380003800038000380003800038000380003800038000380003800038,
        0x430003e0003c0003b0003a0003900039000390003900039000390003900039000390003900039]))
        (by decide +kernel)

theorem rowBound6766 : RowSum cellPiece68 9792 9824 0x1ffffffffffffffffffffffb4986a
    0x200000000000000000000004b9705 :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1288 63)
    (hints := (join 320
        [0x7c0007c0007c0007c0007c0007c0007c0007b0007b0007b0007b0007b0007b0007b0007b0007b,
        0x8700082000800007e0007d0007d0007d0007c0007c0007c0007c0007c0007c0007c0007c0007c]))
        (by decide +kernel)

theorem rowBound6767 : RowSum cellPiece68 9824 9856 0x1ffffffffffffffffffffffb49d7b
    0x200000000000000000000004b9c16 :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 814 46)
    (hints := (join 320
        [0x39000390003900039000390003900039000390003900039000390003900039000390003900039,
        0x440003f0003d0003b0003a0003a0003a000390003900039000390003900039000390003900039]))
        (by decide +kernel)

theorem rowBound6768 : RowSum cellPiece68 9856 9888 0x1ffffffffffffffffffffffb49889
    0x200000000000000000000004b9724 :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1287 63)
    (hints := (join 320
        [0x7b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b,
        0x86000810007f0007e0007d0007c0007c0007c0007c0007c0007c0007c0007c0007b0007b0007b]))
        (by decide +kernel)

theorem rowBound6769 : RowSum cellPiece68 9888 9920 0x1ffffffffffffffffffffffb49d8b
    0x200000000000000000000004b9c26 :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 815 46)
    (hints := (join 320
        [0x39000390003900039000390003900039000390003900039000390003900039000390003900039,
        0x440003f0003d0003c0003b0003b0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a]))
        (by decide +kernel)

theorem rowBound6770 : RowSum cellPiece68 9920 9952 0x1ffffffffffffffffffffffb498a8
    0x200000000000000000000004b9743 :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1286 63)
    (hints := (join 320
        [0x7b0007b0007b0007b0007b0007b0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a,
        0x86000810007f0007d0007c0007c0007c0007b0007b0007b0007b0007b0007b0007b0007b0007b]))
        (by decide +kernel)

theorem rowBound6771 : RowSum cellPiece68 9952 9984 0x1ffffffffffffffffffffffb49d9a
    0x200000000000000000000004b9c35 :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 816 46)
    (hints := (join 320
        [0x3a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a,
        0x45000400003e0003c0003b0003b0003b0003a0003a0003a0003a0003a0003a0003a0003a0003a]))
        (by decide +kernel)

theorem rowBound6772 : RowSum cellPiece68 9984 10016 0x1ffffffffffffffffffffffb498c6
    0x200000000000000000000004b9761 :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1285 63)
    (hints := (join 320
        [0x7a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a,
        0x85000800007e0007d0007c0007b0007b0007b0007a0007a0007b0007a0007a0007a0007a0007a]))
        (by decide +kernel)

theorem rowBound6773 : RowSum cellPiece68 10016 10048 0x1ffffffffffffffffffffffb49da8
    0x200000000000000000000004b9c43 :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 817 46)
    (hints := (join 320
        [0x3b0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a,
        0x45000410003e0003d0003c0003c0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b]))
        (by decide +kernel)

theorem rowBound6774 : RowSum cellPiece68 10048 10080 0x1ffffffffffffffffffffffb498e5
    0x200000000000000000000004b9780 :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1285 63)
    (hints := (join 320
        [0x7a0007a0007a0007a0007a0007900079000790007900079000790007900079000790007900079,
        0x85000800007e0007c0007b0007b0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a]))
        (by decide +kernel)

theorem rowBound6775 : RowSum cellPiece68 10080 10112 0x1ffffffffffffffffffffffb49db6
    0x200000000000000000000004b9c51 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 841 47)
    (hints := (join 320
        [0x3b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b,
        0x46000410003f0003d0003c0003c0003c0003b0003b0003b0003b0003b0003b0003b0003b0003b]))
        (by decide +kernel)

theorem rowBound6776 : RowSum cellPiece68 10112 10144 0x1ffffffffffffffffffffffb49903
    0x200000000000000000000004b979e :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1284 63)
    (hints := (join 320
        [0x79000790007900079000790007900079000790007900079000790007900079000790007900079,
        0x840007f0007d0007b0007b0007a0007a0007a0007900079000790007900079000790007900079]))
        (by decide +kernel)

theorem rowBound6777 : RowSum cellPiece68 10144 10176 0x1ffffffffffffffffffffffb49dc3
    0x200000000000000000000004b9c5e :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 842 47)
    (hints := (join 320
        [0x3c0003c0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b,
        0x46000420003f0003e0003d0003d0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c]))
        (by decide +kernel)

theorem rowBound6778 : RowSum cellPiece68 10176 10208 0x1ffffffffffffffffffffffb49921
    0x200000000000000000000004b97bc :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1308 64)
    (hints := (join 320
        [0x79000790007900079000780007800078000780007800078000780007800078000780007800078,
        0x830007f0007c0007b0007a0007a00079000790007900079000790007900079000790007900079]))
        (by decide +kernel)

theorem rowBound6779 : RowSum cellPiece68 10208 10240 0x1ffffffffffffffffffffffb49dd0
    0x200000000000000000000004b9c6b :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 843 47)
    (hints := (join 320
        [0x3c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c,
        0x4700042000400003e0003d0003d0003d0003d0003c0003c0003c0003c0003c0003c0003c0003c]))
        (by decide +kernel)

theorem rowBound6780 : RowSum cellPiece68 10240 10272 0x1ffffffffffffffffffffffb4993e
    0x200000000000000000000004b97d9 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1307 64)
    (hints := (join 320
        [0x78000780007800078000780007800078000780007800078000780007800078000780007800078,
        0x830007e0007c0007a0007a0007900079000790007800078000780007800078000780007800078]))
        (by decide +kernel)

theorem rowBound6781 : RowSum cellPiece68 10272 10304 0x1ffffffffffffffffffffffb49ddd
    0x200000000000000000000004b9c78 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 843 47)
    (hints := (join 320
        [0x3d0003d0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c,
        0x4700043000400003f0003e0003e0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d]))
        (by decide +kernel)

theorem fileBound313 : RowSum cellPiece68 9664 10304 0x27fffffffffffffffffffffa1c1f52
    0x280000000000000000000005e8036e :=
  ((((rowBound6762.join rowBound6763).join (rowBound6764.join (rowBound6765.join
      rowBound6766))).join ((rowBound6767.join rowBound6768).join (rowBound6769.join
      (rowBound6770.join rowBound6771)))).join (((rowBound6772.join rowBound6773).join
      (rowBound6774.join (rowBound6775.join rowBound6776))).join ((rowBound6777.join
      rowBound6778).join (rowBound6779.join (rowBound6780.join rowBound6781))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
