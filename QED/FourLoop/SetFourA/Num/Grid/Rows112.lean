/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 42, part 112

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound2882 : RowSum cellPiece42 3225 3246 0x15000a64b50aba722f6ec523fa3f0
    0x15000a64b50aba722f6ec52d8160b :=
  rowCheck_sound constants112_valid (E := rowFormat 152 346 512 24)
    (hints := (join 320
        [0x14000140001400014000140001400014000140001400014000140001400414004140081400c14,
        0x1500015000150001400014])) (by decide +kernel)

theorem rowBound2883 : RowSum cellPiece42 3246 3268 0x160004c961920941240462db38942
    0x160004c961920941240462e533dc1 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 26)
    (hints := (join 320 [0x0,
        0x15000150001500015000150001500015000150001500015000150000000000000000000000000,
        0x230001d0001b0001900018000170001600016000160001600016])) (by decide +kernel)

theorem rowBound2884 : RowSum cellPiece42 3268 3289 0x15000055aeded0bc6c269ea38f31c
    0x15000055aeded0bc6c269ead16537 :=
  rowCheck_sound constants112_valid (E := rowFormat 160 362 535 25)
    (hints := (join 320
        [0x1e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e,
        0x1e0001e0001e0001e0001e])) (by decide +kernel)

theorem rowBound2885 : RowSum cellPiece42 3289 3311 0x1600002b5304adbdfecb7724026f0
    0x1600002b5304adbdfecb772dfdb6f :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 586 27)
    (hints := (join 320 [0x0,
        0x1e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0000000000000000000000000,
        0x2a00025000230002200021000200001f0001f0001f0001f0001e])) (by decide +kernel)

theorem rowBound2886 : RowSum cellPiece42 3311 3332 0x150009659e28f6a51e35d7c20cc97
    0x150009659e28f6a51e35d7cb93eb2 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x15000150001500015000150001500015000150001500015000150001400414004140081400c14,
        0x1500015000150001500015])) (by decide +kernel)

theorem rowBound2887 : RowSum cellPiece42 3332 3354 0x1600045b92da168e3448ac4bc4ce7
    0x1600045b92da168e3448ac55c0166 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 25)
    (hints := (join 320 [0x0,
        0x16000160001600016000160001500015000150001500015000150000000000000000000000000,
        0x230001d0001b0001900018000170001700017000160001600016])) (by decide +kernel)

theorem rowBound2888 : RowSum cellPiece42 3354 3375 0x15000065a8d93f0f09b4f03571319
    0x15000065a8d93f0f09b4f03ef8534 :=
  rowCheck_sound constants112_valid (E := rowFormat 160 362 535 25)
    (hints := (join 320
        [0x1d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d,
        0x1e0001e0001e0001e0001d])) (by decide +kernel)

theorem rowBound2889 : RowSum cellPiece42 3375 3397 0x160000334e9641320c6668ba619d8
    0x160000334e9641320c6668c45ce57 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 586 27)
    (hints := (join 320 [0x0,
        0x1e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0000000000000000000000000,
        0x2a000250002300021000200001f0001f0001f0001f0001e0001e])) (by decide +kernel)

theorem rowBound2890 : RowSum cellPiece42 3397 3418 0x15000873ed9eaa7dcadfcf918c4c8
    0x15000873ed9eaa7dcadfcf9b136e3 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x15000150001500015000150001500015000150001500015000150001500015000150041500815,
        0x1500015000150001500015])) (by decide +kernel)

theorem rowBound2891 : RowSum cellPiece42 3418 3440 0x160003f222f99d304894f7be0dde9
    0x160003f222f99d304894f7c809268 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 26)
    (hints := (join 320 [0x0,
        0x16000160001600016000160001600016000160001600016000150000000000000000000000000,
        0x240001d0001b0001a00019000180001700017000170001600016])) (by decide +kernel)

theorem rowBound2892 : RowSum cellPiece42 3440 3461 0x15000078703cd385716981aad30c3
    0x15000078703cd385716981b45a2de :=
  rowCheck_sound constants112_valid (E := rowFormat 160 362 534 25)
    (hints := (join 320
        [0x1d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d,
        0x1d0001d0001d0001d0001d])) (by decide +kernel)

theorem rowBound2893 : RowSum cellPiece42 3461 3483 0x1600003caad1db16481af14132adb
    0x1600003caad1db16481af14b2df5a :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 585 27)
    (hints := (join 320 [0x0,
        0x1e0001e0001e0001e0001e0001e0001d0001d0001d0001d0001d0000000000000000000000000,
        0x29000250002200021000200001f0001f0001e0001e0001e0001e])) (by decide +kernel)

theorem rowBound2894 : RowSum cellPiece42 3483 3504 0x15000790f9903241528b00c1a48c6
    0x15000790f9903241528b00cb2bae1 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x16000150001500015000150001500015000150001500015000150001500015000150041500815,
        0x1600016000160001600016])) (by decide +kernel)

theorem rowBound2895 : RowSum cellPiece42 3504 3526 0x1600038de654a6d76ef9f895ad464
    0x1600038de654a6d76ef9f89fa88e3 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 26)
    (hints := (join 320 [0x0,
        0x16000160001600016000160001600016000160001600016000160000000000000000000000000,
        0x240001e0001b0001a00019000180001700017000170001700017])) (by decide +kernel)

theorem rowBound2896 : RowSum cellPiece42 3526 3547 0x1500008e77584412928ca891ae45f
    0x1500008e77584412928ca89b3567a :=
  rowCheck_sound constants112_valid (E := rowFormat 160 362 534 25)
    (hints := (join 320
        [0x1d0001d0001d0001d0001d0001d0001d0001d0001d0001c0001c0001c0001c0001c0001c0001c,
        0x1d0001d0001d0001d0001d])) (by decide +kernel)

theorem rowBound2897 : RowSum cellPiece42 3547 3569 0x160000479e55abb1db3386c81575f
    0x160000479e55abb1db3386d210bde :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 585 27)
    (hints := (join 320 [0x0,
        0x1d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0000000000000000000000000,
        0x290002400022000210001f0001f0001e0001e0001e0001e0001d])) (by decide +kernel)

theorem rowBound2898 : RowSum cellPiece42 3569 3590 0x150006bda67e4a9ee6600f2e67994
    0x150006bda67e4a9ee6600f37eebaf :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x16000160001600016000160001600016000160001600016000160001600016000160001600416,
        0x1600016000160001600016])) (by decide +kernel)

theorem rowBound2899 : RowSum cellPiece42 3590 3612 0x1600032f7e7369f8b029ff97fe183
    0x1600032f7e7369f8b029ffa1f9602 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 26)
    (hints := (join 320 [0x0,
        0x17000170001700017000170001700016000160001600016000160000000000000000000000000,
        0x240001e0001c0001a00019000180001800018000170001700017])) (by decide +kernel)

theorem rowBound2900 : RowSum cellPiece42 3612 3633 0x150000a83f974618c746500c7cda2
    0x150000a83f974618c746501603fbd :=
  rowCheck_sound constants112_valid (E := rowFormat 160 362 533 25)
    (hints := (join 320
        [0x1c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c,
        0x1c0001c0001c0001c0001c])) (by decide +kernel)

theorem rowBound2901 : RowSum cellPiece42 3633 3655 0x160000546683d4b1a949e64fd2681
    0x160000546683d4b1a949e659cdb00 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 584 27)
    (hints := (join 320 [0x0,
        0x1d0001d0001d0001d0001d0001d0001d0001d0001d0001d0001d0000000000000000000000000,
        0x290002400022000200001f0001e0001e0001e0001d0001d0001d])) (by decide +kernel)

theorem rowBound2902 : RowSum cellPiece42 3655 3676 0x150005fa6feb8342542577eda4dbd
    0x150005fa6feb8342542577f72bfd8 :=
  rowCheck_sound constants112_valid (E := rowFormat 152 346 512 24)
    (hints := (join 320
        [0x16000160001600016000160001600016000160001600016000160001600016000160001600416,
        0x1700016000160001600016])) (by decide +kernel)

theorem rowBound2903 : RowSum cellPiece42 3676 3698 0x160002d75bb5e09cd84c6eb30abeb
    0x160002d75bb5e09cd84c6ebd0606a :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 26)
    (hints := (join 320 [0x0,
        0x17000170001700017000170001700017000170001700017000170000000000000000000000000,
        0x240001e0001c0001b0001a000190001800018000180001700017])) (by decide +kernel)

theorem rowBound2904 : RowSum cellPiece42 3698 3719 0x150000c65a9595856f4a6be4cbee4
    0x150000c65a9595856f4a6bee530ff :=
  rowCheck_sound constants112_valid (E := rowFormat 160 362 532 25)
    (hints := (join 320
        [0x1c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c,
        0x1c0001c0001c0001c0001c])) (by decide +kernel)

theorem rowBound2905 : RowSum cellPiece42 3719 3741 0x1600006347d8afa0f9485b0f0a4a6
    0x1600006347d8afa0f9485b1905925 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 584 27)
    (hints := (join 320 [0x0,
        0x1c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0000000000000000000000000,
        0x280002400021000200001f0001e0001d0001d0001d0001d0001d])) (by decide +kernel)

theorem rowBound2906 : RowSum cellPiece42 3741 3762 0x1500054773c21032dc0605abdadf3
    0x1500054773c21032dc0605b56200e :=
  rowCheck_sound constants112_valid (E := rowFormat 152 346 512 24)
    (hints := (join 320
        [0x17000170001700017000170001700017000160001600016000160001600016000160001600816,
        0x1700017000170001700017])) (by decide +kernel)

theorem fileBound112 : RowSum cellPiece42 3225 3762 0x2190051460f0b17639b62761433f43
    0x2190051460f0b17639b627707d8096 :=
  ((((rowBound2882.join (rowBound2883.join rowBound2884)).join (rowBound2885.join (rowBound2886.join
      rowBound2887))).join ((rowBound2888.join (rowBound2889.join rowBound2890)).join
      (rowBound2891.join (rowBound2892.join rowBound2893)))).join (((rowBound2894.join
      (rowBound2895.join rowBound2896)).join (rowBound2897.join (rowBound2898.join
      rowBound2899))).join ((rowBound2900.join (rowBound2901.join rowBound2902)).join
      ((rowBound2903.join rowBound2904).join (rowBound2905.join rowBound2906))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
