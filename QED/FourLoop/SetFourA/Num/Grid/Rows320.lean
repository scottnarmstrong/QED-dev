/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 69, part 320

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6888 : RowSum cellPiece69 0 31 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1676 77)
    (hints := (join 320
        [0xb5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bb000b9000b7000b7000b6000b6000b6000b5000b6000b6000b6000b5000b5000b5]))
        (by decide +kernel)

theorem rowBound6889 : RowSum cellPiece69 31 62 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants288_valid (E := rowFormat 520 1082 1860 83)
    (hints := (join 320
        [0xd3000d3000d3000d3000d3000d3000d3000d3000d3000d3000d3000d3000d3000d3000d3000d3,
        0xde000d9000d7000d5000d5000d4000d4000d4000d4000d4000d4000d4000d3000d3000d3]))
        (by decide +kernel)

theorem rowBound6890 : RowSum cellPiece69 62 93 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1700 78)
    (hints := (join 320
        [0xb5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bb000b9000b7000b7000b6000b6000b6000b6000b6000b6000b6000b5000b5000b5]))
        (by decide +kernel)

theorem rowBound6891 : RowSum cellPiece69 93 124 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants288_valid (E := rowFormat 520 1082 1851 83)
    (hints := (join 320
        [0xcc000cc000cc000cc000cc000cc000cc000cc000cc000cc000cc000cc000cc000cc000cc000cc,
        0xd7000d2000d0000ce000cd000cd000cd000cc000cc000cc000cc000cc000cc000cc000cc]))
        (by decide +kernel)

theorem rowBound6892 : RowSum cellPiece69 124 155 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1701 78)
    (hints := (join 320
        [0xb5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bb000b9000b7000b7000b6000b6000b6000b6000b6000b6000b6000b6000b5000b5]))
        (by decide +kernel)

theorem rowBound6893 : RowSum cellPiece69 155 186 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants288_valid (E := rowFormat 512 1066 1822 82)
    (hints := (join 320
        [0xc8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8000c8,
        0xd3000ce000cc000ca000ca000c9000c9000c9000c8000c8000c8000c8000c8000c8000c8]))
        (by decide +kernel)

theorem rowBound6894 : RowSum cellPiece69 186 217 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1677 77)
    (hints := (join 320
        [0xb5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bb000b9000b7000b7000b6000b6000b6000b6000b6000b6000b6000b6000b6000b5]))
        (by decide +kernel)

theorem rowBound6895 : RowSum cellPiece69 217 248 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants288_valid (E := rowFormat 512 1066 1818 82)
    (hints := (join 320
        [0xc6000c6000c5000c5000c5000c5000c5000c5000c5000c5000c5000c5000c5000c5000c5000c5,
        0xd0000cb000c9000c8000c7000c7000c6000c6000c6000c6000c6000c6000c6000c6000c6]))
        (by decide +kernel)

theorem rowBound6896 : RowSum cellPiece69 248 279 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1676 77)
    (hints := (join 320
        [0xb5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bb000b9000b8000b7000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6]))
        (by decide +kernel)

theorem rowBound6897 : RowSum cellPiece69 279 310 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 488 1018 1743 79)
    (hints := (join 320
        [0xc4000c4000c3000c3000c3000c3000c3000c3000c3000c3000c3000c3000c3000c3000c3000c3,
        0xce000c9000c7000c6000c5000c5000c4000c4000c4000c4000c4000c4000c4000c4000c4]))
        (by decide +kernel)

theorem rowBound6898 : RowSum cellPiece69 310 341 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1677 77)
    (hints := (join 320
        [0xb6000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bb000b9000b8000b7000b6000b6000b6000b6000b6000b6000b6000b6000b6000b6]))
        (by decide +kernel)

theorem rowBound6899 : RowSum cellPiece69 341 372 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 488 1018 1741 79)
    (hints := (join 320
        [0xc2000c2000c2000c2000c2000c2000c2000c2000c2000c2000c2000c2000c2000c2000c2000c2,
        0xcd000c8000c6000c4000c3000c3000c3000c2000c2000c2000c2000c2000c2000c2000c2]))
        (by decide +kernel)

theorem rowBound6900 : RowSum cellPiece69 372 403 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1677 77)
    (hints := (join 320
        [0xb6000b6000b6000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bb000b9000b8000b7000b7000b6000b6000b6000b6000b6000b6000b6000b6000b6]))
        (by decide +kernel)

theorem rowBound6901 : RowSum cellPiece69 403 434 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 488 1018 1739 79)
    (hints := (join 320
        [0xc1000c1000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0,
        0xcb000c6000c4000c3000c2000c2000c1000c1000c1000c1000c1000c1000c1000c1000c1]))
        (by decide +kernel)

theorem rowBound6902 : RowSum cellPiece69 434 465 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1677 77)
    (hints := (join 320
        [0xb6000b6000b6000b6000b6000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bc000b9000b8000b7000b7000b6000b6000b6000b6000b6000b6000b6000b6000b6]))
        (by decide +kernel)

theorem rowBound6903 : RowSum cellPiece69 465 496 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 488 1018 1738 79)
    (hints := (join 320
        [0xbf000bf000bf000bf000bf000bf000bf000bf000bf000bf000bf000bf000bf000bf000bf000bf,
        0xca000c5000c3000c2000c1000c0000c0000c0000c0000c0000c0000c0000c0000c0000bf]))
        (by decide +kernel)

theorem fileBound320 : RowSum cellPiece69 0 496 0x1efffffffffffffffffffffb40c8f0
    0x1f0000000000000000000004bf3720 :=
  ((((rowBound6888.join rowBound6889).join (rowBound6890.join rowBound6891)).join
      ((rowBound6892.join rowBound6893).join (rowBound6894.join rowBound6895))).join
      (((rowBound6896.join rowBound6897).join (rowBound6898.join rowBound6899)).join
      ((rowBound6900.join rowBound6901).join (rowBound6902.join rowBound6903)))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
