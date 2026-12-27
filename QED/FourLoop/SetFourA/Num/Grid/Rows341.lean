/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 341

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound7278 : RowSum cellPiece70 10912 10943 0x1efffffffffffffffffffffb40ca2
    0x1f0000000000000000000004bf385 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1312 65)
    (hints := (join 320
        [0x7c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c,
        0x8700082000800007e0007d0007d0007d0007c0007c0007c0007c0007c0007c0007c0007c]))
        (by decide +kernel)

theorem rowBound7279 : RowSum cellPiece70 10943 10974 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants160_valid (E := rowFormat 256 554 880 49)
    (hints := (join 320
        [0x46000460004600046000460004600045000450004500045000450004500045000450004500045,
        0x500004c00049000480004700047000460004600046000460004600046000460004600046]))
        (by decide +kernel)

theorem rowBound7280 : RowSum cellPiece70 10974 11005 0x1efffffffffffffffffffffb40ca2
    0x1f0000000000000000000004bf385 :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1287 63)
    (hints := (join 320
        [0x7b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b,
        0x86000810007f0007e0007d0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c]))
        (by decide +kernel)

theorem rowBound7281 : RowSum cellPiece70 11005 11036 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants176_valid (E := rowFormat 272 586 929 51)
    (hints := (join 320
        [0x46000460004600046000460004600046000460004600046000460004600046000460004600046,
        0x510004c0004a000480004800047000470004700047000470004700047000470004600046]))
        (by decide +kernel)

theorem rowBound7282 : RowSum cellPiece70 11036 11067 0x1efffffffffffffffffffffb40ca2
    0x1f0000000000000000000004bf385 :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1287 63)
    (hints := (join 320
        [0x7b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007b0007a0007a0007a0007a0007a,
        0x86000810007e0007d0007c0007c0007c0007b0007b0007b0007b0007b0007b0007b0007b]))
        (by decide +kernel)

theorem rowBound7283 : RowSum cellPiece70 11067 11098 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 953 52)
    (hints := (join 320
        [0x47000470004700047000470004700047000470004700047000470004700046000460004600046,
        0x520004d0004b000490004800048000480004700047000470004700047000470004700047]))
        (by decide +kernel)

theorem rowBound7284 : RowSum cellPiece70 11098 11129 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1286 63)
    (hints := (join 320
        [0x7a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a0007a,
        0x85000800007e0007c0007c0007b0007b0007b0007b0007b0007b0007b0007b0007a0007a]))
        (by decide +kernel)

theorem rowBound7285 : RowSum cellPiece70 11129 11160 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 954 52)
    (hints := (join 320
        [0x47000470004700047000470004700047000470004700047000470004700047000470004700047,
        0x520004d0004b0004a0004900048000480004800048000480004800048000480004800048]))
        (by decide +kernel)

theorem rowBound7286 : RowSum cellPiece70 11160 11191 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1285 63)
    (hints := (join 320
        [0x7a0007a0007a0007a0007a0007900079000790007900079000790007900079000790007900079,
        0x84000800007d0007c0007b0007b0007a0007a0007a0007a0007a0007a0007a0007a0007a]))
        (by decide +kernel)

theorem rowBound7287 : RowSum cellPiece70 11191 11222 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 954 52)
    (hints := (join 320
        [0x48000480004800048000480004800048000480004800048000480004800048000480004800048,
        0x530004e0004c0004a0004900049000490004800048000480004800048000480004800048]))
        (by decide +kernel)

theorem rowBound7288 : RowSum cellPiece70 11222 11253 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1284 63)
    (hints := (join 320
        [0x79000790007900079000790007900079000790007900079000790007900079000790007900079,
        0x840007f0007d0007b0007b0007a0007a0007a00079000790007900079000790007900079]))
        (by decide +kernel)

theorem rowBound7289 : RowSum cellPiece70 11253 11284 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants176_valid (E := rowFormat 272 586 931 51)
    (hints := (join 320
        [0x49000490004800048000480004800048000480004800048000480004800048000480004800048,
        0x530004e0004c0004b0004a0004a000490004900049000490004900049000490004900049]))
        (by decide +kernel)

theorem rowBound7290 : RowSum cellPiece70 11284 11315 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1283 63)
    (hints := (join 320
        [0x79000790007900078000780007800078000780007800078000780007800078000780007800078,
        0x830007e0007c0007b0007a0007a000790007900079000790007900079000790007900079]))
        (by decide +kernel)

theorem rowBound7291 : RowSum cellPiece70 11315 11346 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants176_valid (E := rowFormat 272 586 932 51)
    (hints := (join 320
        [0x49000490004900049000490004900049000490004900049000490004900049000490004900049,
        0x540004f0004d0004b0004a0004a0004a0004a00049000490004900049000490004900049]))
        (by decide +kernel)

theorem rowBound7292 : RowSum cellPiece70 11346 11377 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1307 65)
    (hints := (join 320
        [0x78000780007800078000780007800078000780007800078000780007800078000780007800078,
        0x830007e0007c0007a0007900079000790007800078000780007800078000780007800078]))
        (by decide +kernel)

theorem rowBound7293 : RowSum cellPiece70 11377 11408 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants176_valid (E := rowFormat 272 586 933 51)
    (hints := (join 320
        [0x4a0004a0004a0004a0004a0004900049000490004900049000490004900049000490004900049,
        0x54000500004d0004c0004b0004b0004a0004a0004a0004a0004a0004a0004a0004a0004a]))
        (by decide +kernel)

theorem rowBound7294 : RowSum cellPiece70 11408 11439 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1306 65)
    (hints := (join 320
        [0x78000770007700077000770007700077000770007700077000770007700077000770007700077,
        0x820007d0007b0007a0007900078000780007800078000780007800078000780007800078]))
        (by decide +kernel)

theorem rowBound7295 : RowSum cellPiece70 11439 11470 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants176_valid (E := rowFormat 272 586 934 51)
    (hints := (join 320
        [0x4a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a,
        0x55000500004e0004c0004c0004b0004b0004b0004b0004b0004b0004b0004a0004a0004a]))
        (by decide +kernel)

theorem rowBound7296 : RowSum cellPiece70 11470 11501 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1281 63)
    (hints := (join 320
        [0x77000770007700077000770007700077000770007700077000770007700077000770007700077,
        0x820007d0007b000790007800078000780007700077000770007700077000770007700077]))
        (by decide +kernel)

theorem rowBound7297 : RowSum cellPiece70 11501 11532 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants176_valid (E := rowFormat 272 586 935 51)
    (hints := (join 320
        [0x4b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004a0004a0004a0004a0004a0004a,
        0x56000510004e0004d0004c0004c0004c0004b0004b0004b0004b0004b0004b0004b0004b]))
        (by decide +kernel)

theorem fileBound341 : RowSum cellPiece70 10912 11532 0x26bffffffffffffffffffffa10fccd
    0x26c000000000000000000005ef0689 :=
  ((((rowBound7278.join rowBound7279).join (rowBound7280.join (rowBound7281.join
      rowBound7282))).join ((rowBound7283.join rowBound7284).join (rowBound7285.join
      (rowBound7286.join rowBound7287)))).join (((rowBound7288.join rowBound7289).join
      (rowBound7290.join (rowBound7291.join rowBound7292))).join ((rowBound7293.join
      rowBound7294).join (rowBound7295.join (rowBound7296.join rowBound7297))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
