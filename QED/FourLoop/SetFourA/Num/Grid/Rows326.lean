/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 326

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6983 : RowSum cellPiece70 1767 1798 0x1efffffffffffffffffffffb40c93
    0x1f0000000000000000000004bf376 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x81000810008100081000810008100081000810008100081000c1000c1000c10010100140f01c0f,
        0x200001900016000140001300412008110041100411008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6984 : RowSum cellPiece70 1798 1829 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1674 77)
    (hints := (join 320
        [0xb3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3,
        0xbe000b9000b7000b6000b5000b4000b4000b4000b4000b4000b4000b4000b4000b4000b4]))
        (by decide +kernel)

theorem rowBound6985 : RowSum cellPiece70 1829 1860 0x1efffffffffffffffffffffb40c93
    0x1f0000000000000000000004bf376 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x81000810008100081000810008100081000810008100081000c1000c1000c10010100101001810,
        0x200001900016000140001300412008110041100411008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6986 : RowSum cellPiece70 1860 1891 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1674 77)
    (hints := (join 320
        [0xb3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3,
        0xbe000b9000b7000b5000b5000b4000b4000b4000b4000b4000b4000b4000b4000b3000b3]))
        (by decide +kernel)

theorem rowBound6987 : RowSum cellPiece70 1891 1922 0x1efffffffffffffffffffffb40c93
    0x1f0000000000000000000004bf376 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x81000810008100081000810008100081000810008100081000c1000c1000c10010100101001810,
        0x200001900016000140001300412008110041100411008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6988 : RowSum cellPiece70 1922 1953 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1674 77)
    (hints := (join 320
        [0xb3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3,
        0xbe000b9000b7000b5000b5000b4000b4000b4000b3000b3000b3000b3000b3000b3000b3]))
        (by decide +kernel)

theorem rowBound6989 : RowSum cellPiece70 1953 1984 0x1efffffffffffffffffffffb40c93
    0x1f0000000000000000000004bf376 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x81000810008100081000810008100081000810008100081000c1000c1000c10010100101001810,
        0x200001900016000140001300412004120041100411004110081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6990 : RowSum cellPiece70 1984 2015 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1697 78)
    (hints := (join 320
        [0xb3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3,
        0xbe000b9000b7000b5000b4000b4000b4000b3000b3000b3000b3000b3000b3000b3000b3]))
        (by decide +kernel)

theorem rowBound6991 : RowSum cellPiece70 2015 2046 0x1efffffffffffffffffffffb40c94
    0x1f0000000000000000000004bf377 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x81000810008100081000810008100081000810008100081000c1000c1000c10010100101001810,
        0x200001900016000140001300412004120041100411004110081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6992 : RowSum cellPiece70 2046 2077 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1697 78)
    (hints := (join 320
        [0xb3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3,
        0xbe000b9000b7000b5000b4000b4000b4000b3000b3000b3000b3000b3000b3000b3000b3]))
        (by decide +kernel)

theorem rowBound6993 : RowSum cellPiece70 2077 2108 0x1efffffffffffffffffffffb40c94
    0x1f0000000000000000000004bf377 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x41100411008100081000810008100081000810008100081000c1000c1000c10010100101001810,
        0x200001900016000140001300412004120041100411004110041100810008100081000810]))
        (by decide +kernel)

theorem rowBound6994 : RowSum cellPiece70 2108 2139 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1697 78)
    (hints := (join 320
        [0xb3000b3000b3000b3000b3000b3000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2,
        0xbd000b9000b6000b5000b4000b4000b3000b3000b3000b3000b3000b3000b3000b3000b3]))
        (by decide +kernel)

theorem rowBound6995 : RowSum cellPiece70 2139 2170 0x1efffffffffffffffffffffb40c94
    0x1f0000000000000000000004bf377 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x41100411004110041100411008100081000810008100081000c1000c1000c10010100101001810,
        0x200001900016000140001300412004120041100411004110041100411008100041100411]))
        (by decide +kernel)

theorem rowBound6996 : RowSum cellPiece70 2170 2201 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1697 78)
    (hints := (join 320
        [0xb3000b3000b3000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2,
        0xbd000b8000b6000b5000b4000b4000b3000b3000b3000b3000b3000b3000b3000b3000b3]))
        (by decide +kernel)

theorem rowBound6997 : RowSum cellPiece70 2201 2232 0x1efffffffffffffffffffffb40c94
    0x1f0000000000000000000004bf377 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x41100411004110041100411004110041100810008100081000c1000c1000c10010100101001810,
        0x200001900016000140001300412004120001200411004110041100411004110041100411]))
        (by decide +kernel)

theorem rowBound6998 : RowSum cellPiece70 2232 2263 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1697 78)
    (hints := (join 320
        [0xb3000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2,
        0xbd000b8000b6000b5000b4000b3000b3000b3000b3000b3000b3000b3000b3000b3000b3]))
        (by decide +kernel)

theorem rowBound6999 : RowSum cellPiece70 2263 2294 0x1efffffffffffffffffffffb40c94
    0x1f0000000000000000000004bf377 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x41100411004110041100411004110041100411004110081000c1000c1000c10010100101001810,
        0x200001900016000140001300412004120001200411004110041100411004110041100411]))
        (by decide +kernel)

theorem rowBound7000 : RowSum cellPiece70 2294 2325 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1697 78)
    (hints := (join 320
        [0xb2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2,
        0xbd000b8000b6000b4000b4000b3000b3000b3000b3000b3000b3000b3000b3000b2000b2]))
        (by decide +kernel)

theorem rowBound7001 : RowSum cellPiece70 2325 2356 0x1efffffffffffffffffffffb40c94
    0x1f0000000000000000000004bf377 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x411004110041100411004110041100411004110041100811008110081100c10010100101001810,
        0x200001900016000140001300412004120001200411004110041100411004110041100411]))
        (by decide +kernel)

theorem fileBound326 : RowSum cellPiece70 1767 2356 0x24cffffffffffffffffffffa5ceecb
    0x24d000000000000000000005a311a4 :=
  ((((rowBound6983.join rowBound6984).join (rowBound6985.join rowBound6986)).join
      ((rowBound6987.join rowBound6988).join (rowBound6989.join (rowBound6990.join
      rowBound6991)))).join (((rowBound6992.join rowBound6993).join (rowBound6994.join
      (rowBound6995.join rowBound6996))).join ((rowBound6997.join rowBound6998).join
      (rowBound6999.join (rowBound7000.join rowBound7001))))).round (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
