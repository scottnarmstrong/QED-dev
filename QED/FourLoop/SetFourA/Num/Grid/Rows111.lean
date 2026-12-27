/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 42, part 111

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound2857 : RowSum cellPiece42 2687 2709 0x1600000ccb036639e6c0d915d0e9a
    0x1600000ccb036639e6c0d91fcc319 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 614 28)
    (hints := (join 320 [0x0,
        0x21000210002100021000210002100021000210002100021000210000000000000000000000000,
        0x2d00028000260002400023000220002200022000210002100021])) (by decide +kernel)

theorem rowBound2858 : RowSum cellPiece42 2709 2730 0x150010f556fdb9d1f083c6ee67232
    0x150010f556fdb9d1f083c6f7ee44d :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x130001300013000130001300013000130001300013000130001300413008120081200c1201012,
        0x1300013000130001300013])) (by decide +kernel)

theorem rowBound2859 : RowSum cellPiece42 2730 2752 0x1600077301eb89bd63a68557240fe
    0x1600077301eb89bd63a685611f57d :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0x14000130001300013000130001300013000130001300013000130000000000000000000000000,
        0x220001c000190001700016000150001500014000140001400014])) (by decide +kernel)

theorem rowBound2860 : RowSum cellPiece42 2752 2773 0x1500001de707ff55431f49c9e13c6
    0x1500001de707ff55431f49d3685e1 :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 562 26)
    (hints := (join 320
        [0x20000200002000020000200002000020000200002000020000200002000020000200002000020,
        0x2000020000200002000020])) (by decide +kernel)

theorem rowBound2861 : RowSum cellPiece42 2773 2795 0x1600000f4729438596c2119cb7082
    0x1600000f4729438596c211a6b2501 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 613 28)
    (hints := (join 320 [0x0,
        0x20000200002000020000200002000020000200002000020000200000000000000000000000000,
        0x2c00028000250002400023000220002200021000210002100021])) (by decide +kernel)

theorem rowBound2862 : RowSum cellPiece42 2795 2816 0x15000fda9790ee1ba4d1167ea2580
    0x15000fda9790ee1ba4d116882979b :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x13000130001300013000130001300013000130001300013004130041300413008130081300c13,
        0x1300013000130001300013])) (by decide +kernel)

theorem rowBound2863 : RowSum cellPiece42 2816 2838 0x1600070611bd3dc57b0d62985e064
    0x1600070611bd3dc57b0d62a2594e3 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0x14000140001400014000140001400013000130001300013000130000000000000000000000000,
        0x220001c000190001800017000160001500015000140001400014])) (by decide +kernel)

theorem rowBound2864 : RowSum cellPiece42 2838 2859 0x15000023bd174f0655047b3ae7259
    0x15000023bd174f0655047b446e474 :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 562 26)
    (hints := (join 320
        [0x20000200002000020000200002000020000200001f0001f0001f0001f0001f0001f0001f0001f,
        0x2000020000200002000020])) (by decide +kernel)

theorem rowBound2865 : RowSum cellPiece42 2859 2881 0x160000123a8fb338c9d85db484aee
    0x160000123a8fb338c9d85dbe7ff6d :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 613 28)
    (hints := (join 320 [0x0,
        0x20000200002000020000200002000020000200002000020000200000000000000000000000000,
        0x2c00027000250002400022000210002100021000210002000020])) (by decide +kernel)

theorem rowBound2866 : RowSum cellPiece42 2881 2902 0x15000ebc494bbe7d73c3ef4c35e9b
    0x15000ebc494bbe7d73c3ef55bd0b6 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x13000130001300013000130001300013000130001300013004130041300413008130081301013,
        0x1300013000130001300013])) (by decide +kernel)

theorem rowBound2867 : RowSum cellPiece42 2902 2924 0x160006952333ba32ec05b7f73dfe0
    0x160006952333ba32ec05b8013945f :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 25)
    (hints := (join 320 [0x0,
        0x14000140001400014000140001400014000140001400014000130000000000000000000000000,
        0x230001c000190001800017000160001500015000150001500014])) (by decide +kernel)

theorem rowBound2868 : RowSum cellPiece42 2924 2945 0x1500002aab7d5334db35632345789
    0x1500002aab7d5334db35632ccc9a4 :=
  rowCheck_sound constants112_valid (E := rowFormat 160 362 537 25)
    (hints := (join 320
        [0x1f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f,
        0x200001f0001f0001f0001f])) (by decide +kernel)

theorem rowBound2869 : RowSum cellPiece42 2945 2967 0x16000015ba20698f2988705210b7f
    0x16000015ba20698f2988705c0bffe :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 588 27)
    (hints := (join 320 [0x0,
        0x20000200002000020000200002000020000200002000020000200000000000000000000000000,
        0x2c00027000250002300022000210002100021000200002000020])) (by decide +kernel)

theorem rowBound2870 : RowSum cellPiece42 2967 2988 0x15000d9e16968e7f01d868729916e
    0x15000d9e16968e7f01d8687c20389 :=
  rowCheck_sound constants112_valid (E := rowFormat 152 346 512 24)
    (hints := (join 320
        [0x13000130001300013000130001300013000130001300413004130041300413008130081301013,
        0x1400014000130001300013])) (by decide +kernel)

theorem rowBound2871 : RowSum cellPiece42 2988 3010 0x16000621da64f3d87b8836cc20150
    0x16000621da64f3d87b8836d61b5cf :=
  rowCheck_sound constants112_valid (E := rowFormat 152 346 512 24)
    (hints := (join 320 [0x0,
        0x14000140001400014000140001400014000140001400014000140000000000000000000000000,
        0x230001c0001a0001800017000160001600015000150001500015])) (by decide +kernel)

theorem rowBound2872 : RowSum cellPiece42 3010 3031 0x15000032e37a33174ed830eb0a82e
    0x15000032e37a33174ed830f491a49 :=
  rowCheck_sound constants112_valid (E := rowFormat 160 362 537 25)
    (hints := (join 320
        [0x1f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f,
        0x1f0001f0001f0001f0001f])) (by decide +kernel)

theorem rowBound2873 : RowSum cellPiece42 3031 3053 0x16000019de1ca956e25ad4d71660c
    0x16000019de1ca956e25ad4e111a8b :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 588 27)
    (hints := (join 320 [0x0,
        0x1f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0000000000000000000000000,
        0x2b00027000240002300022000210002000020000200002000020])) (by decide +kernel)

theorem rowBound2874 : RowSum cellPiece42 3053 3074 0x15000c836cdd9ad78f0cd3b294ab8
    0x15000c836cdd9ad78f0cd3bc1bcd3 :=
  rowCheck_sound constants112_valid (E := rowFormat 152 346 512 24)
    (hints := (join 320
        [0x140001400014000140001400014000130001300013004130041300413004130081300c1301013,
        0x1400014000140001400014])) (by decide +kernel)

theorem rowBound2875 : RowSum cellPiece42 3074 3096 0x160005add0b476e63f30dc94e12cc
    0x160005add0b476e63f30dc9edc74b :=
  rowCheck_sound constants112_valid (E := rowFormat 152 346 512 24)
    (hints := (join 320 [0x0,
        0x15000150001500015000150001400014000140001400014000140000000000000000000000000,
        0x230001d0001a0001800017000160001600016000150001500015])) (by decide +kernel)

theorem rowBound2876 : RowSum cellPiece42 3096 3117 0x1500003c9e39b24a41892b575c8b0
    0x1500003c9e39b24a41892b60e3acb :=
  rowCheck_sound constants112_valid (E := rowFormat 160 362 536 25)
    (hints := (join 320
        [0x1f0001f0001f0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e,
        0x1f0001f0001f0001f0001f])) (by decide +kernel)

theorem rowBound2877 : RowSum cellPiece42 3117 3139 0x1600001ec291634fff79060f6e6e1
    0x1600001ec291634fff79061969b60 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 588 27)
    (hints := (join 320 [0x0,
        0x1f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001f0000000000000000000000000,
        0x2b00026000240002200021000200002000020000200001f0001f])) (by decide +kernel)

theorem rowBound2878 : RowSum cellPiece42 3139 3160 0x15000b6f65a6c7a916049d4c6830c
    0x15000b6f65a6c7a916049d55ef527 :=
  rowCheck_sound constants112_valid (E := rowFormat 152 346 512 24)
    (hints := (join 320
        [0x14000140001400014000140001400014000140001400014000140001400414004140081400c14,
        0x1400014000140001400014])) (by decide +kernel)

theorem rowBound2879 : RowSum cellPiece42 3160 3182 0x1600053a884f238dee4f194abfd72
    0x1600053a884f238dee4f1954bb1f1 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 26)
    (hints := (join 320 [0x0,
        0x15000150001500015000150001500015000150001500014000140000000000000000000000000,
        0x230001d0001a0001900018000170001600016000160001500015])) (by decide +kernel)

theorem rowBound2880 : RowSum cellPiece42 3182 3203 0x150000481de89ccae7bd37aa340cc
    0x150000481de89ccae7bd37b3bb2e7 :=
  rowCheck_sound constants112_valid (E := rowFormat 160 362 536 25)
    (hints := (join 320
        [0x1e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e,
        0x1e0001e0001e0001e0001e])) (by decide +kernel)

theorem rowBound2881 : RowSum cellPiece42 3203 3225 0x1600002487d3d8e495063655df2c4
    0x1600002487d3d8e49506365fda743 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 587 27)
    (hints := (join 320 [0x0,
        0x1f0001f0001f0001f0001f0001f0001f0001f0001f0001f0001e0000000000000000000000000,
        0x2b0002600024000220002100020000200001f0001f0001f0001f])) (by decide +kernel)

theorem fileBound111 : RowSum cellPiece42 2687 3225 0x21a007cfaa9d2373cf6f9f8c780cdb
    0x21a007cfaa9d2373cf6f9f9bb99092 :=
  ((((rowBound2857.join (rowBound2858.join rowBound2859)).join (rowBound2860.join (rowBound2861.join
      rowBound2862))).join ((rowBound2863.join (rowBound2864.join rowBound2865)).join
      (rowBound2866.join (rowBound2867.join rowBound2868)))).join (((rowBound2869.join
      (rowBound2870.join rowBound2871)).join (rowBound2872.join (rowBound2873.join
      rowBound2874))).join ((rowBound2875.join (rowBound2876.join rowBound2877)).join
      ((rowBound2878.join rowBound2879).join (rowBound2880.join rowBound2881))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
