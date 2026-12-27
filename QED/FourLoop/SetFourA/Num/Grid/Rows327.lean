/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 327

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound7002 : RowSum cellPiece70 2356 2387 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1672 77)
    (hints := (join 320
        [0xb2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2,
        0xbd000b8000b6000b4000b3000b3000b3000b3000b2000b2000b2000b2000b2000b2000b2]))
        (by decide +kernel)

theorem rowBound7003 : RowSum cellPiece70 2387 2418 0x1efffffffffffffffffffffb40c95
    0x1f0000000000000000000004bf378 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x41100411004110041100411004110041100411004110081100811008110081100c1100c1101411,
        0x200001a00016000140001300013004120001200411004110041100411004110041100411]))
        (by decide +kernel)

theorem rowBound7004 : RowSum cellPiece70 2418 2449 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1672 77)
    (hints := (join 320
        [0xb2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2,
        0xbd000b8000b6000b4000b3000b3000b3000b2000b2000b2000b2000b2000b2000b2000b2]))
        (by decide +kernel)

theorem rowBound7005 : RowSum cellPiece70 2449 2480 0x1efffffffffffffffffffffb40c95
    0x1f0000000000000000000004bf378 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x41100411004110041100411004110041100411004110081100811008110081100c1100c1101411,
        0x200001a00017000140001300013004120001200012004110041100411004110041100411]))
        (by decide +kernel)

theorem rowBound7006 : RowSum cellPiece70 2480 2511 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1672 77)
    (hints := (join 320
        [0xb2000b2000b2000b2000b2000b2000b2000b2000b1000b1000b1000b1000b1000b1000b1000b1,
        0xbc000b8000b5000b4000b3000b3000b2000b2000b2000b2000b2000b2000b2000b2000b2]))
        (by decide +kernel)

theorem rowBound7007 : RowSum cellPiece70 2511 2542 0x1efffffffffffffffffffffb40c95
    0x1f0000000000000000000004bf378 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x41100411004110041100411004110041100411004110081100811008110081100c1100c1101411,
        0x200001a00017000150001300013004120001200012004110041100411004110041100411]))
        (by decide +kernel)

theorem rowBound7008 : RowSum cellPiece70 2542 2573 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1671 77)
    (hints := (join 320
        [0xb2000b2000b2000b2000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1,
        0xbc000b8000b5000b4000b3000b3000b2000b2000b2000b2000b2000b2000b2000b2000b2]))
        (by decide +kernel)

theorem rowBound7009 : RowSum cellPiece70 2573 2604 0x1efffffffffffffffffffffb40c95
    0x1f0000000000000000000004bf378 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x41100411004110041100411004110041100411004110081100811008110081100c1100c1101411,
        0x200001a00017000150001300013004120001200012000120041100411004110041100411]))
        (by decide +kernel)

theorem rowBound7010 : RowSum cellPiece70 2604 2635 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1671 77)
    (hints := (join 320
        [0xb2000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1,
        0xbc000b7000b5000b4000b3000b2000b2000b2000b2000b2000b2000b2000b2000b2000b2]))
        (by decide +kernel)

theorem rowBound7011 : RowSum cellPiece70 2635 2666 0x1efffffffffffffffffffffb40c95
    0x1f0000000000000000000004bf378 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x41100411004110041100411004110041100411004110081100811008110081100c1100c1101411,
        0x200001a00017000150001300013000130001200012000120001200012004110041100411]))
        (by decide +kernel)

theorem rowBound7012 : RowSum cellPiece70 2666 2697 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1671 77)
    (hints := (join 320
        [0xb1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1,
        0xbc000b7000b5000b3000b3000b2000b2000b2000b2000b2000b2000b2000b2000b1000b1]))
        (by decide +kernel)

theorem rowBound7013 : RowSum cellPiece70 2697 2728 0x1efffffffffffffffffffffb40c95
    0x1f0000000000000000000004bf378 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x41100411004110041100411004110041100411004110081100811008110081100c1100c1101411,
        0x200001a00017000150001400013000130041200012000120001200012000120041100411]))
        (by decide +kernel)

theorem rowBound7014 : RowSum cellPiece70 2728 2759 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1671 77)
    (hints := (join 320
        [0xb1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1,
        0xbc000b7000b5000b3000b2000b2000b2000b1000b1000b1000b1000b1000b1000b1000b1]))
        (by decide +kernel)

theorem rowBound7015 : RowSum cellPiece70 2759 2790 0x1efffffffffffffffffffffb40c96
    0x1f0000000000000000000004bf379 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x1200012000120001200012000120041100411004110081100811008110081100c110101101411,
        0x200001a00017000150001400013000130001300012000120001200012000120001200411]))
        (by decide +kernel)

theorem rowBound7016 : RowSum cellPiece70 2790 2821 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1670 77)
    (hints := (join 320
        [0xb1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1000b1,
        0xbc000b7000b5000b3000b2000b2000b2000b1000b1000b1000b1000b1000b1000b1000b1]))
        (by decide +kernel)

theorem rowBound7017 : RowSum cellPiece70 2821 2852 0x1efffffffffffffffffffffb40c96
    0x1f0000000000000000000004bf379 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x1200012000120001200012000120001200012004120041200811008110081100c110101101411,
        0x200001a00017000150001400013000130001300012000120001200012000120001200012]))
        (by decide +kernel)

theorem rowBound7018 : RowSum cellPiece70 2852 2883 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1670 77)
    (hints := (join 320
        [0xb1000b1000b1000b1000b1000b1000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0,
        0xbb000b7000b4000b3000b2000b2000b1000b1000b1000b1000b1000b1000b1000b1000b1]))
        (by decide +kernel)

theorem rowBound7019 : RowSum cellPiece70 2883 2914 0x1efffffffffffffffffffffb40c96
    0x1f0000000000000000000004bf379 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x120001200012000120001200012000120001200412004120041200412004120081200c1201012,
        0x200001a00017000150001400013000130001300012000120001200012000120001200012]))
        (by decide +kernel)

theorem rowBound7020 : RowSum cellPiece70 2914 2945 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1670 77)
    (hints := (join 320
        [0xb1000b1000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0,
        0xbb000b6000b4000b3000b2000b2000b1000b1000b1000b1000b1000b1000b1000b1000b1]))
        (by decide +kernel)

theorem fileBound327 : RowSum cellPiece70 2356 2945 0x24cffffffffffffffffffffa5ceed6
    0x24d000000000000000000005a311af :=
  ((((rowBound7002.join rowBound7003).join (rowBound7004.join rowBound7005)).join
      ((rowBound7006.join rowBound7007).join (rowBound7008.join (rowBound7009.join
      rowBound7010)))).join (((rowBound7011.join rowBound7012).join (rowBound7013.join
      (rowBound7014.join rowBound7015))).join ((rowBound7016.join rowBound7017).join
      (rowBound7018.join (rowBound7019.join rowBound7020))))).round (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
