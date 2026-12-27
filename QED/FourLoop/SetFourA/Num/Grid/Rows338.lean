/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 338

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound7218 : RowSum cellPiece70 9052 9083 0x1efffffffffffffffffffffb40ca0
    0x1f0000000000000000000004bf383 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1429 69)
    (hints := (join 320
        [0x8c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c0008c,
        0x9700092000900008e0008d0008d0008d0008d0008c0008c0008c0008c0008c0008c0008c]))
        (by decide +kernel)

theorem rowBound7219 : RowSum cellPiece70 9083 9114 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants160_valid (E := rowFormat 232 506 786 45)
    (hints := (join 320
        [0x36000360003600035000350003500035000350003500035000350003500035000350003500035,
        0x400003b00039000380003700037000360003600036000360003600036000360003600036]))
        (by decide +kernel)

theorem rowBound7220 : RowSum cellPiece70 9114 9145 0x1efffffffffffffffffffffb40ca0
    0x1f0000000000000000000004bf383 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1405 68)
    (hints := (join 320
        [0x8c0008c0008c0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b,
        0x96000920008f0008e0008d0008d0008c0008c0008c0008c0008c0008c0008c0008c0008c]))
        (by decide +kernel)

theorem rowBound7221 : RowSum cellPiece70 9145 9176 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants144_valid (E := rowFormat 224 490 763 44)
    (hints := (join 320
        [0x36000360003600036000360003600036000360003600036000360003600036000360003600036,
        0x410003c0003a000380003700037000370003600036000360003600036000360003600036]))
        (by decide +kernel)

theorem rowBound7222 : RowSum cellPiece70 9176 9207 0x1efffffffffffffffffffffb40ca0
    0x1f0000000000000000000004bf383 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1404 68)
    (hints := (join 320
        [0x8b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b0008b,
        0x96000910008f0008d0008c0008c0008c0008b0008b0008b0008b0008b0008b0008b0008b]))
        (by decide +kernel)

theorem rowBound7223 : RowSum cellPiece70 9207 9238 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 811 46)
    (hints := (join 320
        [0x37000370003700036000360003600036000360003600036000360003600036000360003600036,
        0x410003d0003a000390003800038000370003700037000370003700037000370003700037]))
        (by decide +kernel)

theorem rowBound7224 : RowSum cellPiece70 9238 9269 0x1efffffffffffffffffffffb40ca0
    0x1f0000000000000000000004bf383 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1403 68)
    (hints := (join 320
        [0x8b0008b0008b0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a,
        0x95000900008e0008d0008c0008c0008b0008b0008b0008b0008b0008b0008b0008b0008b]))
        (by decide +kernel)

theorem rowBound7225 : RowSum cellPiece70 9269 9300 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 812 46)
    (hints := (join 320
        [0x37000370003700037000370003700037000370003700037000370003700037000370003700037,
        0x420003d0003b000390003800038000380003800037000370003700037000370003700037]))
        (by decide +kernel)

theorem rowBound7226 : RowSum cellPiece70 9300 9331 0x1efffffffffffffffffffffb40ca0
    0x1f0000000000000000000004bf383 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1403 68)
    (hints := (join 320
        [0x8a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a0008a,
        0x95000900008e0008c0008b0008b0008b0008a0008a0008a0008a0008a0008a0008a0008a]))
        (by decide +kernel)

theorem rowBound7227 : RowSum cellPiece70 9331 9362 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 813 46)
    (hints := (join 320
        [0x38000380003800038000370003700037000370003700037000370003700037000370003700037,
        0x420003e0003b0003a0003900039000380003800038000380003800038000380003800038]))
        (by decide +kernel)

theorem rowBound7228 : RowSum cellPiece70 9362 9393 0x1efffffffffffffffffffffb40ca0
    0x1f0000000000000000000004bf383 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1402 68)
    (hints := (join 320
        [0x8a0008a0008900089000890008900089000890008900089000890008900089000890008900089,
        0x940008f0008d0008c0008b0008b0008a0008a0008a0008a0008a0008a0008a0008a0008a]))
        (by decide +kernel)

theorem rowBound7229 : RowSum cellPiece70 9393 9424 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 814 46)
    (hints := (join 320
        [0x38000380003800038000380003800038000380003800038000380003800038000380003800038,
        0x430003e0003c0003a0003a00039000390003900038000380003800038000380003800038]))
        (by decide +kernel)

theorem rowBound7230 : RowSum cellPiece70 9424 9455 0x1efffffffffffffffffffffb40ca0
    0x1f0000000000000000000004bf383 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1401 68)
    (hints := (join 320
        [0x89000890008900089000890008900089000890008900089000890008900089000890008900089,
        0x940008f0008d0008b0008a0008a0008a0008900089000890008900089000890008900089]))
        (by decide +kernel)

theorem rowBound7231 : RowSum cellPiece70 9455 9486 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 814 46)
    (hints := (join 320
        [0x39000390003900039000390003800038000380003800038000380003800038000380003800038,
        0x430003f0003c0003b0003a0003a000390003900039000390003900039000390003900039]))
        (by decide +kernel)

theorem rowBound7232 : RowSum cellPiece70 9486 9517 0x1efffffffffffffffffffffb40ca0
    0x1f0000000000000000000004bf383 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1425 69)
    (hints := (join 320
        [0x89000890008800088000880008800088000880008800088000880008800088000880008800088,
        0x930008e0008c0008b0008a0008a000890008900089000890008900089000890008900089]))
        (by decide +kernel)

theorem rowBound7233 : RowSum cellPiece70 9517 9548 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 815 46)
    (hints := (join 320
        [0x39000390003900039000390003900039000390003900039000390003900039000390003900039,
        0x440003f0003d0003b0003b0003a0003a0003a00039000390003900039000390003900039]))
        (by decide +kernel)

theorem rowBound7234 : RowSum cellPiece70 9548 9579 0x1efffffffffffffffffffffb40ca0
    0x1f0000000000000000000004bf383 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1424 69)
    (hints := (join 320
        [0x88000880008800088000880008800088000880008800088000880008800088000880008800088,
        0x930008e0008c0008a0008900089000890008800088000880008800088000880008800088]))
        (by decide +kernel)

theorem rowBound7235 : RowSum cellPiece70 9579 9610 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 816 46)
    (hints := (join 320
        [0x3a0003a0003a0003a0003a0003a00039000390003900039000390003900039000390003900039,
        0x44000400003d0003c0003b0003b0003a0003a0003a0003a0003a0003a0003a0003a0003a]))
        (by decide +kernel)

theorem rowBound7236 : RowSum cellPiece70 9610 9641 0x1efffffffffffffffffffffb40ca0
    0x1f0000000000000000000004bf383 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1423 69)
    (hints := (join 320
        [0x88000870008700087000870008700087000870008700087000870008700087000870008700087,
        0x920008d0008b0008a0008900088000880008800088000880008800088000880008800088]))
        (by decide +kernel)

theorem rowBound7237 : RowSum cellPiece70 9641 9672 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 816 46)
    (hints := (join 320
        [0x3a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a,
        0x45000400003e0003c0003c0003b0003b0003b0003b0003b0003b0003b0003a0003a0003a]))
        (by decide +kernel)

theorem fileBound338 : RowSum cellPiece70 9052 9672 0x26bffffffffffffffffffffa10fca9
    0x26c000000000000000000005ef0665 :=
  ((((rowBound7218.join rowBound7219).join (rowBound7220.join (rowBound7221.join
      rowBound7222))).join ((rowBound7223.join rowBound7224).join (rowBound7225.join
      (rowBound7226.join rowBound7227)))).join (((rowBound7228.join rowBound7229).join
      (rowBound7230.join (rowBound7231.join rowBound7232))).join ((rowBound7233.join
      rowBound7234).join (rowBound7235.join (rowBound7236.join rowBound7237))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
