/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 325

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6964 : RowSum cellPiece70 1178 1209 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1675 77)
    (hints := (join 320
        [0xb5000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4,
        0xbf000ba000b8000b7000b6000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5]))
        (by decide +kernel)

theorem rowBound6965 : RowSum cellPiece70 1209 1240 0x1efffffffffffffffffffffb40c92
    0x1f0000000000000000000004bf375 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x81000810008100081000c0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0140f0180f01c0f,
        0x200001900016000140001300412008110081100810008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6966 : RowSum cellPiece70 1240 1271 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1675 77)
    (hints := (join 320
        [0xb4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4,
        0xbf000ba000b8000b6000b6000b5000b5000b5000b5000b5000b5000b5000b5000b5000b4]))
        (by decide +kernel)

theorem rowBound6967 : RowSum cellPiece70 1271 1302 0x1efffffffffffffffffffffb40c92
    0x1f0000000000000000000004bf375 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x81000810008100081000c0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0140f0180f01c0f,
        0x200001900016000140001300412008110081100810008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6968 : RowSum cellPiece70 1302 1333 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1675 77)
    (hints := (join 320
        [0xb4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4,
        0xbf000ba000b8000b6000b6000b5000b5000b5000b5000b5000b5000b5000b4000b4000b4]))
        (by decide +kernel)

theorem rowBound6969 : RowSum cellPiece70 1333 1364 0x1efffffffffffffffffffffb40c92
    0x1f0000000000000000000004bf375 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x8100081000810008100081000c0f00c0f00c0f00c0f0100f0100f0100f0100f0140f0140f01c0f,
        0x200001900016000140001300412008110081100810008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6970 : RowSum cellPiece70 1364 1395 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1675 77)
    (hints := (join 320
        [0xb4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4,
        0xbf000ba000b8000b6000b6000b5000b5000b5000b4000b4000b4000b4000b4000b4000b4]))
        (by decide +kernel)

theorem rowBound6971 : RowSum cellPiece70 1395 1426 0x1efffffffffffffffffffffb40c92
    0x1f0000000000000000000004bf375 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x810008100081000810008100081000c0f00c0f00c0f0100f0100f0100f0100f0140f0140f01c0f,
        0x200001900016000140001300412008110041100810008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6972 : RowSum cellPiece70 1426 1457 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1675 77)
    (hints := (join 320
        [0xb4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4,
        0xbf000ba000b8000b6000b5000b5000b5000b4000b4000b4000b4000b4000b4000b4000b4]))
        (by decide +kernel)

theorem rowBound6973 : RowSum cellPiece70 1457 1488 0x1efffffffffffffffffffffb40c92
    0x1f0000000000000000000004bf375 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x81000810008100081000810008100081000c0f00c0f0100f0100f0100f0100f0140f0140f01c0f,
        0x200001900016000140001300412008110041100810008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6974 : RowSum cellPiece70 1488 1519 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1674 77)
    (hints := (join 320
        [0xb4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4,
        0xbf000ba000b8000b6000b5000b5000b5000b4000b4000b4000b4000b4000b4000b4000b4]))
        (by decide +kernel)

theorem rowBound6975 : RowSum cellPiece70 1519 1550 0x1efffffffffffffffffffffb40c92
    0x1f0000000000000000000004bf375 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x8100081000810008100081000810008100081000c0f0100f0100f0100f0100f0140f0140f01c0f,
        0x200001900016000140001300412008110041100810008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6976 : RowSum cellPiece70 1550 1581 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1674 77)
    (hints := (join 320
        [0xb4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4,
        0xbf000ba000b8000b6000b5000b5000b5000b4000b4000b4000b4000b4000b4000b4000b4]))
        (by decide +kernel)

theorem rowBound6977 : RowSum cellPiece70 1581 1612 0x1efffffffffffffffffffffb40c93
    0x1f0000000000000000000004bf376 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x81000810008100081000810008100081000810008100100f0100f0100f0100f0140f0140f01c0f,
        0x200001900016000140001300412008110041100810008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6978 : RowSum cellPiece70 1612 1643 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1674 77)
    (hints := (join 320
        [0xb4000b4000b4000b4000b4000b4000b4000b3000b3000b3000b3000b3000b3000b3000b3000b3,
        0xbe000ba000b7000b6000b5000b5000b4000b4000b4000b4000b4000b4000b4000b4000b4]))
        (by decide +kernel)

theorem rowBound6979 : RowSum cellPiece70 1643 1674 0x1efffffffffffffffffffffb40c93
    0x1f0000000000000000000004bf376 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x810008100081000810008100081000810008100081000c100100f0100f0100f0140f0140f01c0f,
        0x200001900016000140001300412008110041100411008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6980 : RowSum cellPiece70 1674 1705 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1674 77)
    (hints := (join 320
        [0xb4000b4000b4000b4000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3,
        0xbe000ba000b7000b6000b5000b5000b4000b4000b4000b4000b4000b4000b4000b4000b4]))
        (by decide +kernel)

theorem rowBound6981 : RowSum cellPiece70 1705 1736 0x1efffffffffffffffffffffb40c93
    0x1f0000000000000000000004bf376 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x81000810008100081000810008100081000810008100081000c1000c100100f0140f0140f01c0f,
        0x200001900016000140001300412008110041100411008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6982 : RowSum cellPiece70 1736 1767 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1674 77)
    (hints := (join 320
        [0xb4000b4000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3,
        0xbe000b9000b7000b6000b5000b5000b4000b4000b4000b4000b4000b4000b4000b4000b4]))
        (by decide +kernel)

theorem fileBound325 : RowSum cellPiece70 1178 1767 0x24cffffffffffffffffffffa5ceebb
    0x24d000000000000000000005a31194 :=
  ((((rowBound6964.join rowBound6965).join (rowBound6966.join rowBound6967)).join
      ((rowBound6968.join rowBound6969).join (rowBound6970.join (rowBound6971.join
      rowBound6972)))).join (((rowBound6973.join rowBound6974).join (rowBound6975.join
      (rowBound6976.join rowBound6977))).join ((rowBound6978.join rowBound6979).join
      (rowBound6980.join (rowBound6981.join rowBound6982))))).round (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
