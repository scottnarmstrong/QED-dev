/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 342

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound7298 : RowSum cellPiece70 11532 11563 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1281 63)
    (hints := (join 320
        [0x76000760007600076000760007600076000760007600076000760007600076000760007600076,
        0x810007c0007a000780007800077000770007700077000770007700077000770007600076]))
        (by decide +kernel)

theorem rowBound7299 : RowSum cellPiece70 11563 11594 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 959 52)
    (hints := (join 320
        [0x4b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b,
        0x56000510004f0004e0004d0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c]))
        (by decide +kernel)

theorem rowBound7300 : RowSum cellPiece70 11594 11625 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants208_valid (E := rowFormat 352 746 1232 61)
    (hints := (join 320
        [0x76000760007600076000760007500075000750007500075000750007500075000750007500075,
        0x800007c00079000780007700077000760007600076000760007600076000760007600076]))
        (by decide +kernel)

theorem rowBound7301 : RowSum cellPiece70 11625 11656 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 960 52)
    (hints := (join 320
        [0x4c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c,
        0x5700052000500004e0004d0004d0004d0004c0004c0004c0004c0004c0004c0004c0004c]))
        (by decide +kernel)

theorem rowBound7302 : RowSum cellPiece70 11656 11687 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants208_valid (E := rowFormat 352 746 1231 61)
    (hints := (join 320
        [0x75000750007500075000750007500075000750007500075000750007500075000750007500075,
        0x800007b00079000770007700076000760007600075000750007500075000750007500075]))
        (by decide +kernel)

theorem rowBound7303 : RowSum cellPiece70 11687 11718 0x1efffffffffffffffffffffb40ca6
    0x1f0000000000000000000004bf389 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 961 52)
    (hints := (join 320
        [0x4d0004d0004d0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c,
        0x5700052000500004f0004e0004e0004d0004d0004d0004d0004d0004d0004d0004d0004d]))
        (by decide +kernel)

theorem rowBound7304 : RowSum cellPiece70 11718 11749 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants208_valid (E := rowFormat 352 746 1230 61)
    (hints := (join 320
        [0x75000750007500074000740007400074000740007400074000740007400074000740007400074,
        0x7f0007a00078000770007600076000750007500075000750007500075000750007500075]))
        (by decide +kernel)

theorem rowBound7305 : RowSum cellPiece70 11749 11780 0x1efffffffffffffffffffffb40ca6
    0x1f0000000000000000000004bf389 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 962 52)
    (hints := (join 320
        [0x4d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d,
        0x5800053000510004f0004f0004e0004e0004e0004d0004d0004d0004d0004d0004d0004d]))
        (by decide +kernel)

theorem rowBound7306 : RowSum cellPiece70 11780 11811 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants208_valid (E := rowFormat 352 746 1229 61)
    (hints := (join 320
        [0x74000740007400074000740007400074000740007400074000740007400074000740007400074,
        0x7f0007a00078000760007500075000750007400074000740007400074000740007400074]))
        (by decide +kernel)

theorem rowBound7307 : RowSum cellPiece70 11811 11842 0x1efffffffffffffffffffffb40ca6
    0x1f0000000000000000000004bf389 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 962 52)
    (hints := (join 320
        [0x4e0004e0004e0004e0004e0004e0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d,
        0x580005400051000500004f0004f0004e0004e0004e0004e0004e0004e0004e0004e0004e]))
        (by decide +kernel)

theorem rowBound7308 : RowSum cellPiece70 11842 11873 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants208_valid (E := rowFormat 352 746 1228 61)
    (hints := (join 320
        [0x73000730007300073000730007300073000730007300073000730007300073000730007300073,
        0x7e0007900077000760007500074000740007400074000740007400074000740007400074]))
        (by decide +kernel)

theorem rowBound7309 : RowSum cellPiece70 11873 11904 0x1efffffffffffffffffffffb40ca6
    0x1f0000000000000000000004bf389 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 963 52)
    (hints := (join 320
        [0x4e0004e0004e0004e0004e0004e0004e0004e0004e0004e0004e0004e0004e0004e0004e0004e,
        0x59000540005200050000500004f0004f0004f0004f0004f0004f0004f0004f0004e0004e]))
        (by decide +kernel)

theorem rowBound7310 : RowSum cellPiece70 11904 11935 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1204 60)
    (hints := (join 320
        [0x73000730007300073000730007300073000730007300072000720007200072000720007200072,
        0x7d0007900076000750007400074000740007300073000730007300073000730007300073]))
        (by decide +kernel)

theorem rowBound7311 : RowSum cellPiece70 11935 11966 0x1efffffffffffffffffffffb40ca6
    0x1f0000000000000000000004bf389 :=
  rowCheck_sound constants176_valid (E := rowFormat 288 618 988 53)
    (hints := (join 320
        [0x4f0004f0004f0004f0004f0004f0004f0004f0004f0004f0004f0004f0004f0004f0004f0004f,
        0x5a0005500053000510005000050000500004f0004f0004f0004f0004f0004f0004f0004f]))
        (by decide +kernel)

theorem rowBound7312 : RowSum cellPiece70 11966 11997 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1203 60)
    (hints := (join 320
        [0x72000720007200072000720007200072000720007200072000720007200072000720007200072,
        0x7d0007800076000740007400073000730007300072000730007300072000720007200072]))
        (by decide +kernel)

theorem rowBound7313 : RowSum cellPiece70 11997 12028 0x1efffffffffffffffffffffb40ca6
    0x1f0000000000000000000004bf389 :=
  rowCheck_sound constants176_valid (E := rowFormat 288 618 989 53)
    (hints := (join 320
        [0x500004f0004f0004f0004f0004f0004f0004f0004f0004f0004f0004f0004f0004f0004f0004f,
        0x5a0005500053000520005100050000500005000050000500005000050000500005000050]))
        (by decide +kernel)

theorem rowBound7314 : RowSum cellPiece70 12028 12059 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1202 60)
    (hints := (join 320
        [0x72000720007200072000710007100071000710007100071000710007100071000710007100071,
        0x7c0007800075000740007300073000720007200072000720007200072000720007200072]))
        (by decide +kernel)

theorem rowBound7315 : RowSum cellPiece70 12059 12090 0x1efffffffffffffffffffffb40ca6
    0x1f0000000000000000000004bf389 :=
  rowCheck_sound constants176_valid (E := rowFormat 288 618 989 53)
    (hints := (join 320
        [0x50000500005000050000500005000050000500005000050000500005000050000500005000050,
        0x5b0005600054000520005100051000510005000050000500005000050000500005000050]))
        (by decide +kernel)

theorem rowBound7316 : RowSum cellPiece70 12090 12121 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1201 60)
    (hints := (join 320
        [0x71000710007100071000710007100071000710007100071000710007100071000710007100071,
        0x7c0007700075000730007200072000720007100071000710007100071000710007100071]))
        (by decide +kernel)

theorem rowBound7317 : RowSum cellPiece70 12121 12152 0x1efffffffffffffffffffffb40ca6
    0x1f0000000000000000000004bf389 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 966 52)
    (hints := (join 320
        [0x51000510005100051000500005000050000500005000050000500005000050000500005000050,
        0x5b0005700054000530005200052000510005100051000510005100051000510005100051]))
        (by decide +kernel)

theorem rowBound7318 : RowSum cellPiece70 12152 12183 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1201 60)
    (hints := (join 320
        [0x71000710007000070000700007000070000700007000070000700007000070000700007000070,
        0x7b0007600074000730007200072000710007100071000710007100071000710007100071]))
        (by decide +kernel)

theorem fileBound342 : RowSum cellPiece70 11532 12183 0x28affffffffffffffffffff9c5097e
    0x28b0000000000000000000063afa1d :=
  ((((rowBound7298.join rowBound7299).join (rowBound7300.join (rowBound7301.join
      rowBound7302))).join ((rowBound7303.join rowBound7304).join (rowBound7305.join
      (rowBound7306.join rowBound7307)))).join (((rowBound7308.join rowBound7309).join
      (rowBound7310.join (rowBound7311.join rowBound7312))).join ((rowBound7313.join
      (rowBound7314.join rowBound7315)).join (rowBound7316.join (rowBound7317.join
      rowBound7318))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
