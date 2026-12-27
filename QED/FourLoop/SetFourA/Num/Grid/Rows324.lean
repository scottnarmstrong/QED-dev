/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 324

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6945 : RowSum cellPiece70 589 620 0x1efffffffffffffffffffffb40c90
    0x1f0000000000000000000004bf373 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0100f0100f0140f0180e0180e0180e01c0e01c0e0240e,
        0x200001a0001600014004130081200c1100c1000c1000c1000c1000c100100f0100f0100f]))
        (by decide +kernel)

theorem rowBound6946 : RowSum cellPiece70 620 651 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1700 78)
    (hints := (join 320
        [0xb5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bb000b9000b7000b6000b6000b6000b5000b5000b5000b5000b5000b5000b5000b5]))
        (by decide +kernel)

theorem rowBound6947 : RowSum cellPiece70 651 682 0x1efffffffffffffffffffffb40c90
    0x1f0000000000000000000004bf373 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0100f0100f0100f0180e0180e0180e01c0e01c0e0200e,
        0x200001a000160001400413008120081100c1000c1000c1000c1000c100100f0100f0100f]))
        (by decide +kernel)

theorem rowBound6948 : RowSum cellPiece70 682 713 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1676 77)
    (hints := (join 320
        [0xb5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bb000b9000b7000b6000b6000b6000b5000b5000b5000b5000b5000b5000b5000b5]))
        (by decide +kernel)

theorem rowBound6949 : RowSum cellPiece70 713 744 0x1efffffffffffffffffffffb40c90
    0x1f0000000000000000000004bf373 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0100f0100f0100f0100f0180e0180e0180e01c0e0200e,
        0x200001a000160001400413008120081100c1000c1000c1000c1000c100100f0100f0100f]))
        (by decide +kernel)

theorem rowBound6950 : RowSum cellPiece70 744 775 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1676 77)
    (hints := (join 320
        [0xb5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bb000b9000b7000b6000b6000b6000b5000b5000b5000b5000b5000b5000b5000b5]))
        (by decide +kernel)

theorem rowBound6951 : RowSum cellPiece70 775 806 0x1efffffffffffffffffffffb40c91
    0x1f0000000000000000000004bf374 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0100f0100f0100f0100f0180e0180e0180e01c0e0200e,
        0x200001a000160001400413004120081100c1000c1000c1000c1000c100100f0100f0100f]))
        (by decide +kernel)

theorem rowBound6952 : RowSum cellPiece70 806 837 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1676 77)
    (hints := (join 320
        [0xb5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b4000b4000b4000b4,
        0xc0000bb000b9000b7000b6000b6000b6000b5000b5000b5000b5000b5000b5000b5000b5]))
        (by decide +kernel)

theorem rowBound6953 : RowSum cellPiece70 837 868 0x1efffffffffffffffffffffb40c91
    0x1f0000000000000000000004bf374 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0xc0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0100f0100f0140f0180e0180e01c0e0200e,
        0x2000019000160001400413004120081100c1000c1000c1000c1000c1000c0f00c0f00c0f]))
        (by decide +kernel)

theorem rowBound6954 : RowSum cellPiece70 868 899 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1676 77)
    (hints := (join 320
        [0xb5000b5000b5000b5000b5000b5000b5000b5000b4000b4000b4000b4000b4000b4000b4000b4,
        0xbf000bb000b8000b7000b6000b6000b5000b5000b5000b5000b5000b5000b5000b5000b5]))
        (by decide +kernel)

theorem rowBound6955 : RowSum cellPiece70 899 930 0x1efffffffffffffffffffffb40c91
    0x1f0000000000000000000004bf374 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0xc0f00c0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0100f0100f0140f0180e01c0e0200e,
        0x2000019000160001400413004120081100c1000c1000c1000c100081000c0f00c0f00c0f]))
        (by decide +kernel)

theorem rowBound6956 : RowSum cellPiece70 930 961 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1676 77)
    (hints := (join 320
        [0xb5000b5000b5000b5000b5000b5000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4,
        0xbf000bb000b8000b7000b6000b6000b5000b5000b5000b5000b5000b5000b5000b5000b5]))
        (by decide +kernel)

theorem rowBound6957 : RowSum cellPiece70 961 992 0x1efffffffffffffffffffffb40c91
    0x1f0000000000000000000004bf374 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0xc0f00c0f00c0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0100f0140f0140f01c0e0200e,
        0x2000019000160001400013004120081100c1000c1000c10008100081000c0f0081000810]))
        (by decide +kernel)

theorem rowBound6958 : RowSum cellPiece70 992 1023 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1675 77)
    (hints := (join 320
        [0xb5000b5000b5000b5000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4,
        0xbf000bb000b8000b7000b6000b6000b5000b5000b5000b5000b5000b5000b5000b5000b5]))
        (by decide +kernel)

theorem rowBound6959 : RowSum cellPiece70 1023 1054 0x1efffffffffffffffffffffb40c91
    0x1f0000000000000000000004bf374 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x81000c0f00c0f00c0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x2000019000160001400013004120081100c1000c10008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6960 : RowSum cellPiece70 1054 1085 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1676 77)
    (hints := (join 320
        [0xb5000b5000b5000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4,
        0xbf000ba000b8000b7000b6000b6000b5000b5000b5000b5000b5000b5000b5000b5000b5]))
        (by decide +kernel)

theorem rowBound6961 : RowSum cellPiece70 1085 1116 0x1efffffffffffffffffffffb40c91
    0x1f0000000000000000000004bf374 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x8100081000c0f00c0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x2000019000160001400013004120081100c1000c10008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6962 : RowSum cellPiece70 1116 1147 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1675 77)
    (hints := (join 320
        [0xb5000b5000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4,
        0xbf000ba000b8000b7000b6000b6000b5000b5000b5000b5000b5000b5000b5000b5000b5]))
        (by decide +kernel)

theorem rowBound6963 : RowSum cellPiece70 1147 1178 0x1efffffffffffffffffffffb40c91
    0x1f0000000000000000000004bf374 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x810008100081000c0f00c0f00c0f00c0f00c0f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x2000019000160001400013004120081100c1000810008100081000810008100081000810]))
        (by decide +kernel)

theorem fileBound324 : RowSum cellPiece70 589 1178 0x24cffffffffffffffffffffa5ceeae
    0x24d000000000000000000005a31187 :=
  ((((rowBound6945.join rowBound6946).join (rowBound6947.join rowBound6948)).join
      ((rowBound6949.join rowBound6950).join (rowBound6951.join (rowBound6952.join
      rowBound6953)))).join (((rowBound6954.join rowBound6955).join (rowBound6956.join
      (rowBound6957.join rowBound6958))).join ((rowBound6959.join rowBound6960).join
      (rowBound6961.join (rowBound6962.join rowBound6963))))).round (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
