/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 69, part 321

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6904 : RowSum cellPiece69 496 527 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1677 77)
    (hints := (join 320
        [0xb6000b6000b6000b6000b6000b6000b6000b6000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bc000b9000b8000b7000b7000b6000b6000b6000b6000b6000b6000b6000b6000b6]))
        (by decide +kernel)

theorem rowBound6905 : RowSum cellPiece69 527 558 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1713 78)
    (hints := (join 320
        [0xbe000be000be000be000be000be000be000be000be000be000be000be000be000be000be000be,
        0xc9000c4000c2000c0000c0000bf000bf000bf000bf000bf000bf000bf000bf000bf000be]))
        (by decide +kernel)

theorem rowBound6906 : RowSum cellPiece69 558 589 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1677 77)
    (hints := (join 320
        [0xb6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6,
        0xc1000bc000ba000b8000b7000b7000b7000b6000b6000b6000b6000b6000b6000b6000b6]))
        (by decide +kernel)

theorem rowBound6907 : RowSum cellPiece69 589 620 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1711 78)
    (hints := (join 320
        [0xbe000bd000bd000bd000bd000bd000bd000bd000bd000bd000bd000bd000bd000bd000bd000bd,
        0xc8000c3000c1000c0000bf000be000be000be000be000be000be000be000be000be000be]))
        (by decide +kernel)

theorem rowBound6908 : RowSum cellPiece69 620 651 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1677 77)
    (hints := (join 320
        [0xb6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6,
        0xc1000bc000ba000b8000b7000b7000b7000b6000b6000b6000b6000b6000b6000b6000b6]))
        (by decide +kernel)

theorem rowBound6909 : RowSum cellPiece69 651 682 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1710 78)
    (hints := (join 320
        [0xbd000bd000bd000bd000bc000bc000bc000bc000bc000bc000bc000bc000bc000bc000bc000bc,
        0xc7000c3000c0000bf000be000be000bd000bd000bd000bd000bd000bd000bd000bd000bd]))
        (by decide +kernel)

theorem rowBound6910 : RowSum cellPiece69 682 713 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1678 77)
    (hints := (join 320
        [0xb6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6,
        0xc1000bc000ba000b8000b8000b7000b7000b7000b7000b7000b7000b7000b7000b6000b6]))
        (by decide +kernel)

theorem rowBound6911 : RowSum cellPiece69 713 744 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1709 78)
    (hints := (join 320
        [0xbc000bc000bc000bc000bc000bc000bc000bc000bc000bc000bc000bc000bc000bc000bc000bc,
        0xc7000c2000c0000be000bd000bd000bd000bc000bc000bc000bc000bc000bc000bc000bc]))
        (by decide +kernel)

theorem rowBound6912 : RowSum cellPiece69 744 775 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1678 77)
    (hints := (join 320
        [0xb7000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6,
        0xc1000bc000ba000b9000b8000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7]))
        (by decide +kernel)

theorem rowBound6913 : RowSum cellPiece69 775 806 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1709 78)
    (hints := (join 320
        [0xbb000bb000bb000bb000bb000bb000bb000bb000bb000bb000bb000bb000bb000bb000bb000bb,
        0xc6000c1000bf000bd000bd000bc000bc000bc000bc000bc000bc000bc000bc000bb000bb]))
        (by decide +kernel)

theorem rowBound6914 : RowSum cellPiece69 806 837 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1678 77)
    (hints := (join 320
        [0xb7000b7000b7000b7000b7000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6,
        0xc1000bd000ba000b9000b8000b8000b7000b7000b7000b7000b7000b7000b7000b7000b7]))
        (by decide +kernel)

theorem rowBound6915 : RowSum cellPiece69 837 868 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1708 78)
    (hints := (join 320
        [0xbb000bb000bb000bb000bb000ba000ba000ba000ba000ba000ba000ba000ba000ba000ba000ba,
        0xc5000c1000be000bd000bc000bc000bb000bb000bb000bb000bb000bb000bb000bb000bb]))
        (by decide +kernel)

theorem rowBound6916 : RowSum cellPiece69 868 899 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1678 77)
    (hints := (join 320
        [0xb7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7,
        0xc2000bd000bb000b9000b8000b8000b8000b7000b7000b7000b7000b7000b7000b7000b7]))
        (by decide +kernel)

theorem rowBound6917 : RowSum cellPiece69 899 930 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1707 78)
    (hints := (join 320
        [0xba000ba000ba000ba000ba000ba000ba000ba000ba000ba000ba000ba000ba000ba000ba000ba,
        0xc5000c0000be000bc000bc000bb000bb000bb000ba000ba000ba000ba000ba000ba000ba]))
        (by decide +kernel)

theorem rowBound6918 : RowSum cellPiece69 930 961 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1679 77)
    (hints := (join 320
        [0xb7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7000b7,
        0xc2000bd000bb000b9000b9000b8000b8000b8000b7000b7000b7000b7000b7000b7000b7]))
        (by decide +kernel)

theorem rowBound6919 : RowSum cellPiece69 961 992 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1706 78)
    (hints := (join 320
        [0xba000ba000ba000ba000ba000b9000b9000b9000b9000b9000b9000b9000b9000b9000b9000b9,
        0xc4000c0000bd000bc000bb000bb000ba000ba000ba000ba000ba000ba000ba000ba000ba]))
        (by decide +kernel)

theorem fileBound321 : RowSum cellPiece69 496 992 0x1efffffffffffffffffffffb40c8f0
    0x1f0000000000000000000004bf3720 :=
  ((((rowBound6904.join rowBound6905).join (rowBound6906.join rowBound6907)).join
      ((rowBound6908.join rowBound6909).join (rowBound6910.join rowBound6911))).join
      (((rowBound6912.join rowBound6913).join (rowBound6914.join rowBound6915)).join
      ((rowBound6916.join rowBound6917).join (rowBound6918.join rowBound6919)))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
