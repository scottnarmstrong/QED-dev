/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 328

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound7021 : RowSum cellPiece70 2945 2976 0x1efffffffffffffffffffffb40c96
    0x1f0000000000000000000004bf379 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x120001200012000120001200012000120001200412004120041200412008120081200c1201012,
        0x200001a00017000150001400014000130001300013000120001200012000120001200012]))
        (by decide +kernel)

theorem rowBound7022 : RowSum cellPiece70 2976 3007 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1670 77)
    (hints := (join 320
        [0xb0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0,
        0xbb000b6000b4000b2000b2000b1000b1000b1000b1000b1000b1000b1000b1000b1000b0]))
        (by decide +kernel)

theorem rowBound7023 : RowSum cellPiece70 3007 3038 0x1efffffffffffffffffffffb40c96
    0x1f0000000000000000000004bf379 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x120001200012000120001200012000120041200412004120041200412008120081200c1201012,
        0x200001a00017000150001400014000130001300013000130001300012000120001200012]))
        (by decide +kernel)

theorem rowBound7024 : RowSum cellPiece70 3038 3069 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1669 77)
    (hints := (join 320
        [0xb0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0,
        0xbb000b6000b4000b2000b1000b1000b1000b1000b0000b0000b0000b0000b0000b0000b0]))
        (by decide +kernel)

theorem rowBound7025 : RowSum cellPiece70 3069 3100 0x1efffffffffffffffffffffb40c97
    0x1f0000000000000000000004bf37a :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x120001200012000120001200012000120041200412004120041200412008120081200c1201012,
        0x200001a00017000150001400014000140001300013000130001300013000130001200012]))
        (by decide +kernel)

theorem rowBound7026 : RowSum cellPiece70 3100 3131 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1669 77)
    (hints := (join 320
        [0xb0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0000b0,
        0xbb000b6000b4000b2000b1000b1000b1000b0000b0000b0000b0000b0000b0000b0000b0]))
        (by decide +kernel)

theorem rowBound7027 : RowSum cellPiece70 3131 3162 0x1efffffffffffffffffffffb40c97
    0x1f0000000000000000000004bf37a :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x120001200012000120001200012000120041200412004120041200412008120081200c1201012,
        0x200001a00017000160001400014000140001300013000130001300013000130001300012]))
        (by decide +kernel)

theorem rowBound7028 : RowSum cellPiece70 3162 3193 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1669 77)
    (hints := (join 320
        [0xb0000b0000b0000b0000b0000af000af000af000af000af000af000af000af000af000af000af,
        0xba000b6000b3000b2000b1000b1000b0000b0000b0000b0000b0000b0000b0000b0000b0]))
        (by decide +kernel)

theorem rowBound7029 : RowSum cellPiece70 3193 3224 0x1efffffffffffffffffffffb40c97
    0x1f0000000000000000000004bf37a :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x130001200012000120001200012004120041200412004120041200412008120081200c1201012,
        0x200001a00017000160001500014000140001400013000130001300013000130001300013]))
        (by decide +kernel)

theorem rowBound7030 : RowSum cellPiece70 3224 3255 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1669 77)
    (hints := (join 320
        [0xb0000b0000af000af000af000af000af000af000af000af000af000af000af000af000af000af,
        0xba000b5000b3000b2000b1000b1000b0000b0000b0000b0000b0000b0000b0000b0000b0]))
        (by decide +kernel)

theorem rowBound7031 : RowSum cellPiece70 3255 3286 0x1efffffffffffffffffffffb40c97
    0x1f0000000000000000000004bf37a :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x130001300013000130001300013000130001300412004120041200412008120081200c1201012,
        0x200001a00017000160001500014000140001400013000130001300013000130001300013]))
        (by decide +kernel)

theorem rowBound7032 : RowSum cellPiece70 3286 3317 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1669 77)
    (hints := (join 320
        [0xaf000af000af000af000af000af000af000af000af000af000af000af000af000af000af000af,
        0xba000b5000b3000b1000b1000b0000b0000b0000b0000b0000b0000b0000b0000af000af]))
        (by decide +kernel)

theorem rowBound7033 : RowSum cellPiece70 3317 3348 0x1efffffffffffffffffffffb40c97
    0x1f0000000000000000000004bf37a :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x13000130001300013000130001300013000130001300013000130001300413004130081300c13,
        0x210001a00018000160001500015000140001400014000130001300013000130001300013]))
        (by decide +kernel)

theorem rowBound7034 : RowSum cellPiece70 3348 3379 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1668 77)
    (hints := (join 320
        [0xaf000af000af000af000af000af000af000af000af000af000af000af000af000af000af000af,
        0xba000b5000b3000b1000b0000b0000b0000af000af000af000af000af000af000af000af]))
        (by decide +kernel)

theorem rowBound7035 : RowSum cellPiece70 3379 3410 0x1efffffffffffffffffffffb40c98
    0x1f0000000000000000000004bf37b :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x13000130001300013000130001300013000130001300013000130041300413004130081300c13,
        0x210001a00018000160001500015000140001400014000140001400014000130001300013]))
        (by decide +kernel)

theorem rowBound7036 : RowSum cellPiece70 3410 3441 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1668 77)
    (hints := (join 320
        [0xaf000af000af000af000af000af000af000af000af000af000ae000ae000ae000ae000ae000ae,
        0xba000b5000b2000b1000b0000b0000b0000af000af000af000af000af000af000af000af]))
        (by decide +kernel)

theorem rowBound7037 : RowSum cellPiece70 3441 3472 0x1efffffffffffffffffffffb40c98
    0x1f0000000000000000000004bf37b :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x13000130001300013000130001300013000130001300013000130041300413004130081300c13,
        0x210001a00018000160001500015000150001400014000140001400014000140001400013]))
        (by decide +kernel)

theorem rowBound7038 : RowSum cellPiece70 3472 3503 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1667 77)
    (hints := (join 320
        [0xaf000af000af000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae000ae,
        0xb9000b5000b2000b1000b0000b0000af000af000af000af000af000af000af000af000af]))
        (by decide +kernel)

theorem rowBound7039 : RowSum cellPiece70 3503 3534 0x1efffffffffffffffffffffb40c98
    0x1f0000000000000000000004bf37b :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 36)
    (hints := (join 320
        [0x13000130001300013000130001300013000130001300013000130041300413004130081300c13,
        0x210001a00018000160001500015000150001400014000140001400014000140001400014]))
        (by decide +kernel)

theorem fileBound328 : RowSum cellPiece70 2945 3534 0x24cffffffffffffffffffffa5ceeee
    0x24d000000000000000000005a311c7 :=
  ((((rowBound7021.join rowBound7022).join (rowBound7023.join rowBound7024)).join
      ((rowBound7025.join rowBound7026).join (rowBound7027.join (rowBound7028.join
      rowBound7029)))).join (((rowBound7030.join rowBound7031).join (rowBound7032.join
      (rowBound7033.join rowBound7034))).join ((rowBound7035.join rowBound7036).join
      (rowBound7037.join (rowBound7038.join rowBound7039))))).round (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
