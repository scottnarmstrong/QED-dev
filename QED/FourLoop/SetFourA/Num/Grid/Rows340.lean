/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 340

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound7258 : RowSum cellPiece70 10292 10323 0x1efffffffffffffffffffffb40ca1
    0x1f0000000000000000000004bf384 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1319 65)
    (hints := (join 320
        [0x82000820008100081000810008100081000810008100081000810008100081000810008100081,
        0x8c0008700085000840008300083000820008200082000820008200082000820008200082]))
        (by decide +kernel)

theorem rowBound7259 : RowSum cellPiece70 10323 10354 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 848 48)
    (hints := (join 320
        [0x40000400004000040000400004000040000400004000040000400004000040000400004000040,
        0x4b0004600044000420004200041000410004100040000400004000040000400004000040]))
        (by decide +kernel)

theorem rowBound7260 : RowSum cellPiece70 10354 10385 0x1efffffffffffffffffffffb40ca2
    0x1f0000000000000000000004bf385 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1318 65)
    (hints := (join 320
        [0x81000810008100081000810008100081000810008100081000810008100081000810008100081,
        0x8c0008700085000830008200082000820008100081000810008100081000810008100081]))
        (by decide +kernel)

theorem rowBound7261 : RowSum cellPiece70 10385 10416 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 849 48)
    (hints := (join 320
        [0x41000410004100041000410004100040000400004000040000400004000040000400004000040,
        0x4b0004700044000430004200042000410004100041000410004100041000410004100041]))
        (by decide +kernel)

theorem rowBound7262 : RowSum cellPiece70 10416 10447 0x1efffffffffffffffffffffb40ca2
    0x1f0000000000000000000004bf385 :=
  rowCheck_sound constants224_valid (E := rowFormat 384 810 1342 66)
    (hints := (join 320
        [0x80000800008000080000800008000080000800008000080000800008000080000800008000080,
        0x8b0008600084000830008200081000810008100081000810008100081000810008100081]))
        (by decide +kernel)

theorem rowBound7263 : RowSum cellPiece70 10447 10478 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 850 48)
    (hints := (join 320
        [0x41000410004100041000410004100041000410004100041000410004100041000410004100041,
        0x4c0004700045000430004300042000420004200042000420004200042000410004100041]))
        (by decide +kernel)

theorem rowBound7264 : RowSum cellPiece70 10478 10509 0x1efffffffffffffffffffffb40ca2
    0x1f0000000000000000000004bf385 :=
  rowCheck_sound constants224_valid (E := rowFormat 384 810 1341 66)
    (hints := (join 320
        [0x80000800008000080000800008000080000800008000080000800008000080000800008000080,
        0x8b0008600084000820008100081000810008000080000800008000080000800008000080]))
        (by decide +kernel)

theorem rowBound7265 : RowSum cellPiece70 10509 10540 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 851 48)
    (hints := (join 320
        [0x42000420004200042000420004200042000420004200041000410004100041000410004100041,
        0x4c0004800045000440004300043000430004200042000420004200042000420004200042]))
        (by decide +kernel)

theorem rowBound7266 : RowSum cellPiece70 10540 10571 0x1efffffffffffffffffffffb40ca2
    0x1f0000000000000000000004bf385 :=
  rowCheck_sound constants224_valid (E := rowFormat 384 810 1341 66)
    (hints := (join 320
        [0x7f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007f0007f,
        0x8a000850008300081000810008000080000800008000080000800008000080000800007f]))
        (by decide +kernel)

theorem rowBound7267 : RowSum cellPiece70 10571 10602 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 851 48)
    (hints := (join 320
        [0x42000420004200042000420004200042000420004200042000420004200042000420004200042,
        0x4d0004800046000450004400043000430004300043000430004300043000430004300043]))
        (by decide +kernel)

theorem rowBound7268 : RowSum cellPiece70 10602 10633 0x1efffffffffffffffffffffb40ca2
    0x1f0000000000000000000004bf385 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1316 65)
    (hints := (join 320
        [0x7f0007f0007f0007f0007f0007f0007f0007e0007e0007e0007e0007e0007e0007e0007e0007e,
        0x8900085000820008100080000800007f0007f0007f0007f0007f0007f0007f0007f0007f]))
        (by decide +kernel)

theorem rowBound7269 : RowSum cellPiece70 10633 10664 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants160_valid (E := rowFormat 256 554 876 49)
    (hints := (join 320
        [0x43000430004300043000430004300043000430004300043000430004300043000430004300043,
        0x4e0004900047000450004400044000440004300043000430004300043000430004300043]))
        (by decide +kernel)

theorem rowBound7270 : RowSum cellPiece70 10664 10695 0x1efffffffffffffffffffffb40ca2
    0x1f0000000000000000000004bf385 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1315 65)
    (hints := (join 320
        [0x7e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e0007e,
        0x89000840008200080000800007f0007f0007f0007e0007e0007e0007e0007e0007e0007e]))
        (by decide +kernel)

theorem rowBound7271 : RowSum cellPiece70 10695 10726 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants160_valid (E := rowFormat 256 554 877 49)
    (hints := (join 320
        [0x44000430004300043000430004300043000430004300043000430004300043000430004300043,
        0x4e0004900047000460004500044000440004400044000440004400044000440004400044]))
        (by decide +kernel)

theorem rowBound7272 : RowSum cellPiece70 10726 10757 0x1efffffffffffffffffffffb40ca2
    0x1f0000000000000000000004bf385 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1314 65)
    (hints := (join 320
        [0x7e0007e0007e0007e0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d,
        0x880008400081000800007f0007f0007e0007e0007e0007e0007e0007e0007e0007e0007e]))
        (by decide +kernel)

theorem rowBound7273 : RowSum cellPiece70 10757 10788 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants160_valid (E := rowFormat 256 554 877 49)
    (hints := (join 320
        [0x44000440004400044000440004400044000440004400044000440004400044000440004400044,
        0x4f0004a00048000460004500045000450004400044000440004400044000440004400044]))
        (by decide +kernel)

theorem rowBound7274 : RowSum cellPiece70 10788 10819 0x1efffffffffffffffffffffb40ca2
    0x1f0000000000000000000004bf385 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1313 65)
    (hints := (join 320
        [0x7d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d0007d,
        0x8800083000810007f0007e0007e0007e0007d0007d0007d0007d0007d0007d0007d0007d]))
        (by decide +kernel)

theorem rowBound7275 : RowSum cellPiece70 10819 10850 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants160_valid (E := rowFormat 256 554 878 49)
    (hints := (join 320
        [0x45000450004500044000440004400044000440004400044000440004400044000440004400044,
        0x4f0004b00048000470004600046000450004500045000450004500045000450004500045]))
        (by decide +kernel)

theorem rowBound7276 : RowSum cellPiece70 10850 10881 0x1efffffffffffffffffffffb40ca2
    0x1f0000000000000000000004bf385 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1313 65)
    (hints := (join 320
        [0x7d0007d0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c0007c,
        0x8700082000800007f0007e0007e0007d0007d0007d0007d0007d0007d0007d0007d0007d]))
        (by decide +kernel)

theorem rowBound7277 : RowSum cellPiece70 10881 10912 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants160_valid (E := rowFormat 256 554 879 49)
    (hints := (join 320
        [0x45000450004500045000450004500045000450004500045000450004500045000450004500045,
        0x500004b00049000470004700046000460004600045000450004500045000450004500045]))
        (by decide +kernel)

theorem fileBound340 : RowSum cellPiece70 10292 10912 0x26bffffffffffffffffffffa10fcc5
    0x26c000000000000000000005ef0681 :=
  ((((rowBound7258.join rowBound7259).join (rowBound7260.join (rowBound7261.join
      rowBound7262))).join ((rowBound7263.join rowBound7264).join (rowBound7265.join
      (rowBound7266.join rowBound7267)))).join (((rowBound7268.join rowBound7269).join
      (rowBound7270.join (rowBound7271.join rowBound7272))).join ((rowBound7273.join
      rowBound7274).join (rowBound7275.join (rowBound7276.join rowBound7277))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
