/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 42, part 113

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound2907 : RowSum cellPiece42 3762 3784 0x16000285c0bd4d568fe749c656741
    0x16000285c0bd4d568fe749d051bc0 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 26)
    (hints := (join 320 [0x0,
        0x17000170001700017000170001700017000170001700017000170000000000000000000000000,
        0x240001f0001c0001b0001a000190001900018000180001800018])) (by decide +kernel)

theorem rowBound2908 : RowSum cellPiece42 3784 3805 0x150000e96afba33005d6c3d22c3c0
    0x150000e96afba33005d6c3dbb35db :=
  rowCheck_sound constants112_valid (E := rowFormat 160 362 532 25)
    (hints := (join 320
        [0x1b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b,
        0x1c0001c0001c0001c0001c])) (by decide +kernel)

theorem rowBound2909 : RowSum cellPiece42 3805 3827 0x160000748e1c5c4fc5b9867c66025
    0x160000748e1c5c4fc5b98686614a4 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 583 27)
    (hints := (join 320 [0x0,
        0x1c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0000000000000000000000000,
        0x2800023000210001f0001e0001d0001d0001d0001d0001c0001c])) (by decide +kernel)

theorem rowBound2910 : RowSum cellPiece42 3827 3848 0x150004a47f6feeea0fb17c944868b
    0x150004a47f6feeea0fb17c9dcf8a6 :=
  rowCheck_sound constants112_valid (E := rowFormat 152 346 512 24)
    (hints := (join 320
        [0x17000170001700017000170001700017000170001700017000170001700017000170001700417,
        0x1700017000170001700017])) (by decide +kernel)

theorem rowBound2911 : RowSum cellPiece42 3848 3870 0x1600023ac7174f778c33774958437
    0x1600023ac7174f778c337753538b6 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 26)
    (hints := (join 320 [0x0,
        0x18000180001800018000180001800018000180001700017000170000000000000000000000000,
        0x250001f0001d0001b0001a000190001900019000180001800018])) (by decide +kernel)

theorem rowBound2912 : RowSum cellPiece42 3870 3891 0x150001122509c4a5005d4681ff97e
    0x150001122509c4a5005d468b86b99 :=
  rowCheck_sound constants112_valid (E := rowFormat 152 346 512 24)
    (hints := (join 320
        [0x1b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b,
        0x1b0001b0001b0001b0001b])) (by decide +kernel)

theorem rowBound2913 : RowSum cellPiece42 3891 3913 0x160000888c61686c8694cd55196ce
    0x160000888c61686c8694cd5f14b4d :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 26)
    (hints := (join 320 [0x0,
        0x1c0001c0001c0001c0001c0001c0001c0001b0001b0001b0001b0000000000000000000000000,
        0x2800023000210001f0001e0001d0001d0001c0001c0001c0001c])) (by decide +kernel)

theorem rowBound2914 : RowSum cellPiece42 3913 3934 0x150004111dc86df0e439376c00683
    0x150004111dc86df0e43937758789e :=
  rowCheck_sound constants112_valid (E := rowFormat 152 346 512 24)
    (hints := (join 320
        [0x17000170001700017000170001700017000170001700017000170001700017000170001700417,
        0x1800018000180001800018])) (by decide +kernel)

theorem rowBound2915 : RowSum cellPiece42 3934 3956 0x160001f664b7d95006ced156d2a1b
    0x160001f664b7d95006ced160cde9a :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 26)
    (hints := (join 320 [0x0,
        0x18000180001800018000180001800018000180001800018000180000000000000000000000000,
        0x250001f0001d0001c0001b0001a0001900019000190001900018])) (by decide +kernel)

theorem rowBound2916 : RowSum cellPiece42 3956 3977 0x150001414eb1969d4b2df1db5f7a3
    0x150001414eb1969d4b2df1e4e69be :=
  rowCheck_sound constants112_valid (E := rowFormat 160 362 531 25)
    (hints := (join 320
        [0x1b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001a0001a0001a0001a0001a,
        0x1b0001b0001b0001b0001b])) (by decide +kernel)

theorem rowBound2917 : RowSum cellPiece42 3977 3999 0x1600009f9cc040561dea7d6f08f5d
    0x1600009f9cc040561dea7d79043dc :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 582 27)
    (hints := (join 320 [0x0,
        0x1b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0000000000000000000000000,
        0x2700022000200001f0001e0001d0001c0001c0001c0001c0001b])) (by decide +kernel)

theorem rowBound2918 : RowSum cellPiece42 3999 4020 0x1500038ca4df6d3f2f244f481cd7b
    0x1500038ca4df6d3f2f244f51a3f96 :=
  rowCheck_sound constants112_valid (E := rowFormat 152 346 512 24)
    (hints := (join 320
        [0x18000180001800018000180001800018000180001800018000180001800018000180001800018,
        0x1800018000180001800018])) (by decide +kernel)

theorem rowBound2919 : RowSum cellPiece42 4020 4042 0x160001b871d930ebc8555baedf366
    0x160001b871d930ebc8555bb8da7e5 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 26)
    (hints := (join 320 [0x0,
        0x18000190001900018000180001800018000180001800018000180000000000000000000000000,
        0x25000200001e0001c0001b0001a0001a00019000190001900019])) (by decide +kernel)

theorem rowBound2920 : RowSum cellPiece42 4042 4063 0x15000177bf1840e401dddc39d38f0
    0x15000177bf1840e401dddc435ab0b :=
  rowCheck_sound constants112_valid (E := rowFormat 160 362 531 25)
    (hints := (join 320
        [0x1a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a,
        0x1b0001a0001a0001a0001a])) (by decide +kernel)

theorem rowBound2921 : RowSum cellPiece42 4063 4085 0x160000ba1fbd45f7162d2aa767c4d
    0x160000ba1fbd45f7162d2ab1630cc :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 582 27)
    (hints := (join 320 [0x0,
        0x1b0001b0001b0001b0001b0001b0001b0001b0001b0001b0001b0000000000000000000000000,
        0x2700022000200001e0001d0001c0001c0001c0001b0001b0001b])) (by decide +kernel)

theorem rowBound2922 : RowSum cellPiece42 4085 4106 0x15000316433dd57c76d82698561d6
    0x15000316433dd57c76d826a1dd3f1 :=
  rowCheck_sound constants112_valid (E := rowFormat 152 346 512 24)
    (hints := (join 320
        [0x18000180001800018000180001800018000180001800018000180001800018000180001800018,
        0x1900018000180001800018])) (by decide +kernel)

theorem rowBound2923 : RowSum cellPiece42 4106 4128 0x16000180aee850eede615c239a1bd
    0x16000180aee850eede615c2d9563c :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 26)
    (hints := (join 320 [0x0,
        0x19000190001900019000190001900019000190001900019000190000000000000000000000000,
        0x25000200001e0001c0001b0001a0001a0001a0001a0001900019])) (by decide +kernel)

theorem rowBound2924 : RowSum cellPiece42 4128 4149 0x150001b65d57e4468bf5b9c750391
    0x150001b65d57e4468bf5b9d0d75ac :=
  rowCheck_sound constants112_valid (E := rowFormat 152 346 512 24)
    (hints := (join 320
        [0x1a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a,
        0x1a0001a0001a0001a0001a])) (by decide +kernel)

theorem rowBound2925 : RowSum cellPiece42 4149 4171 0x160000d87b462bec01d9ac9077407
    0x160000d87b462bec01d9ac9a72886 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 581 27)
    (hints := (join 320 [0x0,
        0x1a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0000000000000000000000000,
        0x26000220001f0001e0001d0001c0001c0001b0001b0001b0001b])) (by decide +kernel)

theorem rowBound2926 : RowSum cellPiece42 4171 4192 0x150002ad0bfabcacad9713d2881d8
    0x150002ad0bfabcacad9713dc0f3f3 :=
  rowCheck_sound constants112_valid (E := rowFormat 152 346 512 24)
    (hints := (join 320
        [0x19000190001900019000190001900019000180001800018000180001800018000180001800018,
        0x1900019000190001900019])) (by decide +kernel)

theorem rowBound2927 : RowSum cellPiece42 4192 4214 0x1600014eca35f68ad0f4fa66d508d
    0x1600014eca35f68ad0f4fa70d050c :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 26)
    (hints := (join 320 [0x0,
        0x19000190001900019000190001900019000190001900019000190000000000000000000000000,
        0x25000210001e0001d0001c0001b0001a0001a0001a0001a00019])) (by decide +kernel)

theorem rowBound2928 : RowSum cellPiece42 4214 4235 0x150001fe1e534c8547815ef178e83
    0x150001fe1e534c8547815efb0009e :=
  rowCheck_sound constants112_valid (E := rowFormat 152 346 512 24)
    (hints := (join 320
        [0x19000190001900019000190001900019000190001900019000190001900019000190001900019,
        0x1a0001a0001a0001a0001a])) (by decide +kernel)

theorem rowBound2929 : RowSum cellPiece42 4235 4257 0x160000fb1932e00d8d29fc229260c
    0x160000fb1932e00d8d29fc2c8da8b :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 581 27)
    (hints := (join 320 [0x0,
        0x1a0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a0000000000000000000000000,
        0x26000210001f0001e0001c0001b0001b0001b0001b0001a0001a])) (by decide +kernel)

theorem rowBound2930 : RowSum cellPiece42 4257 4278 0x15000250016dca0be094151f3a945
    0x15000250016dca0be0941528c1b60 :=
  rowCheck_sound constants112_valid (E := rowFormat 152 346 512 24)
    (hints := (join 320
        [0x19000190001900019000190001900019000190001900019000190001900019000190001900019,
        0x1900019000190001900019])) (by decide +kernel)

theorem rowBound2931 : RowSum cellPiece42 4278 4300 0x1600012265374d45c8dc49a58279f
    0x1600012265374d45c8dc49af7dc1e :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 580 27)
    (hints := (join 320 [0x0,
        0x1a0001a0001a0001a0001a0001a0001a000190001900019000190000000000000000000000000,
        0x26000210001f0001d0001c0001b0001b0001b0001a0001a0001a])) (by decide +kernel)

theorem fileBound113 : RowSum cellPiece42 3762 4300 0x21a002d4a5468293dc1a476d4f26f3
    0x21a002d4a5468293dc1a477c90aaaa :=
  ((((rowBound2907.join (rowBound2908.join rowBound2909)).join (rowBound2910.join (rowBound2911.join
      rowBound2912))).join ((rowBound2913.join (rowBound2914.join rowBound2915)).join
      (rowBound2916.join (rowBound2917.join rowBound2918)))).join (((rowBound2919.join
      (rowBound2920.join rowBound2921)).join (rowBound2922.join (rowBound2923.join
      rowBound2924))).join ((rowBound2925.join (rowBound2926.join rowBound2927)).join
      ((rowBound2928.join rowBound2929).join (rowBound2930.join rowBound2931))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
