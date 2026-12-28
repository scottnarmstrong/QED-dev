/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solved.Combined
public import QED.FourLoop.LoopC.NumC.Solved.Data
public import QED.FourLoop.LoopB.SolvedDerived

/-!
# The combinations tend to zero, part 3
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Solved

open QED.FourLoop.LoopC.NumC QED.FourLoop.LoopB QED.FourLoop.LoopB.NumberB
open QED.FourLoop.LoopB.Families QED.FourLoop.LoopB.Passage QED.FourLoop.Passage

variable {bad : Finset ℝ}

theorem CD.lim8 :
    ((CD.c8).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 10) (D := 4) (M := 223)
    (l := [514, 515, 516, 1251, 1517, 2550, 3366, 3734, 3775, 4165])
    (c := [([0, -4, 4], Form.cols (Passage.grow System.K Solution.K (digit16 Solution.map1))
      (System.tab.d138.full System.K N System.tab)), ([5], Form.cols (Passage.grow System4.K
      Solution.K (digit16 Solution.map4)) (System4.tab.x718.full System4.K N System4.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols System.d138_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem CD.lim9 :
    ((CD.c9).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 10) (D := 4) (M := 223)
    (l := [337, 352, 353, 359, 463, 517, 812, 826, 861, 1251, 1517, 2550, 2787, 3354, 3366, 3385,
      3568, 3614, 3615, 3616, 3618, 3734, 3775, 4167])
    (c := [([-4, 4], Form.cols (Passage.grow System.K Solution.K (digit16 Solution.map1))
      (System.tab.d140.full System.K N System.tab)), ([1, -2], Form.cols (Passage.grow
      System4.K Solution.K (digit16 Solution.map4)) (System4.tab.x718.full System4.K N
      System4.tab)), ([1], Form.cols (Passage.grow System6.K Solution.K (digit16
      Solution.map6)) (System6.tab.x774.full System6.K N System6.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols System.d140_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), List.forall_mem_cons.2
      ⟨Solution.portion6.vanishes_cols System6.x774_vanishes (by decide +kernel), fun _ h =>
      absurd h List.not_mem_nil⟩⟩⟩)

theorem CD.lim10 :
    ((CD.c10).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 9) (D := 3) (M := 223)
    (l := [520, 521, 1251, 1517, 2550, 3366, 3734, 3775, 4172])
    (c := [([0, 4], Form.cols (Passage.grow System.K Solution.K (digit16 Solution.map1))
      (System.tab.d145.full System.K N System.tab)), ([-3], Form.cols (Passage.grow System4.K
      Solution.K (digit16 Solution.map4)) (System4.tab.x718.full System4.K N System4.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols System.d145_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem CD.lim11 :
    ((CD.c11).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 9) (D := 3) (M := 223)
    (l := [479, 519, 528, 1251, 1517, 2550, 3366, 3734, 3775, 4177])
    (c := [([0, 2], Form.cols (Passage.grow System.K Solution.K (digit16 Solution.map1))
      (System.tab.d150.full System.K N System.tab)), ([3], Form.cols (Passage.grow System4.K
      Solution.K (digit16 Solution.map4)) (System4.tab.x718.full System4.K N System4.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols System.d150_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem CD.lim12 :
    ((CD.c12).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 11) (D := 5) (M := 223)
    (l := [337, 352, 353, 359, 812, 826, 861, 1251, 1517, 2550, 2787, 3004, 3005, 3354, 3366,
      3385, 3568, 3614, 3615, 3616, 3618, 3734, 3775, 4087])
    (c := [([0, 8, -16, 8], Form.cols (Passage.grow System3.K Solution.K (digit16 Solution.map3))
      (System3.tab.d60.full System3.K N System3.tab)), ([-2, 3], Form.cols (Passage.grow
      System4.K Solution.K (digit16 Solution.map4)) (System4.tab.x718.full System4.K N
      System4.tab)), ([0, -1], Form.cols (Passage.grow System6.K Solution.K (digit16
      Solution.map6)) (System6.tab.x774.full System6.K N System6.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion3.vanishes_cols System3.d60_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), List.forall_mem_cons.2
      ⟨Solution.portion6.vanishes_cols System6.x774_vanishes (by decide +kernel), fun _ h =>
      absurd h List.not_mem_nil⟩⟩⟩)

theorem CD.lim13 :
    ((CD.c13).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 10) (D := 4) (M := 223)
    (l := [372, 373, 374, 409, 429, 430, 431, 496, 1251, 1517, 2483, 2485, 2498, 2499, 2502, 2503,
      2504, 2505, 2506, 2507, 2511, 2550, 2617, 2761, 3290, 3291, 3366, 3734, 3775, 4098])
    (c := [([1], Form.cols (Passage.grow System3.K Solution.K (digit16 Solution.map3))
      (System3.tab.d71.full System3.K N System3.tab)), ([2], Form.cols (Passage.grow System4.K
      Solution.K (digit16 Solution.map4)) (System4.tab.x718.full System4.K N System4.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion3.vanishes_cols System3.d71_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem CD.lim14 :
    ((CD.c14).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 12) (D := 4) (M := 223)
    (l := [1251, 1517, 2550, 3336, 3337, 3338, 3366, 3734, 3775, 4162])
    (c := [([0, 2], Form.cols (Passage.grow System3.K Solution.K (digit16 Solution.map3))
      (System3.tab.d135.full System3.K N System3.tab)), ([-1, 6, 12], Form.cols (Passage.grow
      System4.K Solution.K (digit16 Solution.map4)) (System4.tab.x718.full System4.K N
      System4.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion3.vanishes_cols System3.d135_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem CD.lim15 :
    ((CD.c15).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 10) (D := 4) (M := 223)
    (l := [1251, 1517, 2459, 2460, 2550, 3366, 3734, 3775, 3834, 4238])
    (c := [([0, 0, 8], Form.cols (Passage.grow Long.System.K Solution.K (digit16 Solution.map9))
      (Long.System.tab.d211.full Long.System.K 216 Long.System.tab)), ([1, -3], Form.cols
      (Passage.grow System4.K Solution.K (digit16 Solution.map4)) (System4.tab.x718.full
      System4.K N System4.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion9.vanishes_cols Long.System.d211_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem CD.lim16 :
    ((CD.c16).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 16) (D := 6) (M := 223)
    (l := [337, 352, 353, 359, 812, 826, 861, 1251, 1517, 2550, 2787, 3354, 3366, 3385, 3568,
      3614, 3615, 3616, 3618, 3734, 3775, 3901, 3947, 3948, 4239])
    (c := [([0, 0, 32, -64, 32], Form.cols (Passage.grow Long.System.K Solution.K (digit16
      Solution.map9)) (Long.System.tab.d212.full Long.System.K 216 Long.System.tab)), ([16,
      -19, 24], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.x718.full System4.K N System4.tab)), ([-28, 39, -32], Form.cols
      (Passage.grow System6.K Solution.K (digit16 Solution.map6)) (System6.tab.x774.full
      System6.K N System6.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion9.vanishes_cols Long.System.d212_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), List.forall_mem_cons.2
      ⟨Solution.portion6.vanishes_cols System6.x774_vanishes (by decide +kernel), fun _ h =>
      absurd h List.not_mem_nil⟩⟩⟩)

theorem CD.lim17 :
    ((CD.c17).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 15) (D := 6) (M := 223)
    (l := [337, 352, 353, 359, 812, 826, 861, 1251, 1517, 2550, 2787, 3354, 3366, 3385, 3568,
      3614, 3615, 3616, 3618, 3734, 3775, 3902, 3903, 3948, 4240])
    (c := [([0, 0, 16, -32, 16], Form.cols (Passage.grow Long.System.K Solution.K (digit16
      Solution.map9)) (Long.System.tab.d213.full Long.System.K 216 Long.System.tab)), ([8, -9,
      22], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.x718.full System4.K N System4.tab)), ([-14, 19, -26], Form.cols
      (Passage.grow System6.K Solution.K (digit16 Solution.map6)) (System6.tab.x774.full
      System6.K N System6.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion9.vanishes_cols Long.System.d213_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), List.forall_mem_cons.2
      ⟨Solution.portion6.vanishes_cols System6.x774_vanishes (by decide +kernel), fun _ h =>
      absurd h List.not_mem_nil⟩⟩⟩)

theorem CD.lim18 :
    ((CD.c18).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 14) (D := 5) (M := 223)
    (l := [337, 352, 353, 359, 812, 826, 861, 1251, 1517, 2550, 2787, 3354, 3366, 3385, 3568,
      3614, 3615, 3616, 3618, 3734, 3775, 3931, 3969, 3970, 4241])
    (c := [([0, 16, -32, 16], Form.cols (Passage.grow Long.System.K Solution.K (digit16
      Solution.map9)) (Long.System.tab.d214.full Long.System.K 216 Long.System.tab)), ([-2,
      -4, -19, 4], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.x718.full System4.K N System4.tab)), ([-2, 23], Form.cols (Passage.grow
      System6.K Solution.K (digit16 Solution.map6)) (System6.tab.x774.full System6.K N
      System6.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion9.vanishes_cols Long.System.d214_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), List.forall_mem_cons.2
      ⟨Solution.portion6.vanishes_cols System6.x774_vanishes (by decide +kernel), fun _ h =>
      absurd h List.not_mem_nil⟩⟩⟩)

theorem CD.lim19 :
    ((CD.c19).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 14) (D := 5) (M := 223)
    (l := [337, 352, 353, 359, 812, 826, 861, 1251, 1517, 2550, 2787, 3354, 3366, 3385, 3568,
      3614, 3615, 3616, 3618, 3685, 3734, 3775, 3930, 3931, 4242])
    (c := [([0, 16, -32, 16], Form.cols (Passage.grow Long.System.K Solution.K (digit16
      Solution.map9)) (Long.System.tab.d215.full Long.System.K 216 Long.System.tab)), ([-2,
      -28, 13, -4], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.x718.full System4.K N System4.tab)), ([-1, 22], Form.cols (Passage.grow
      System6.K Solution.K (digit16 Solution.map6)) (System6.tab.x774.full System6.K N
      System6.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion9.vanishes_cols Long.System.d215_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), List.forall_mem_cons.2
      ⟨Solution.portion6.vanishes_cols System6.x774_vanishes (by decide +kernel), fun _ h =>
      absurd h List.not_mem_nil⟩⟩⟩)

theorem CD.lim20 :
    ((CD.c20).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 10) (D := 4) (M := 223)
    (l := [337, 352, 353, 359, 812, 826, 861, 1251, 1517, 2550, 2787, 3354, 3366, 3385, 3568,
      3614, 3615, 3616, 3618, 3734, 3775, 4024, 4025, 4243])
    (c := [([0, -8, 8], Form.cols (Passage.grow Long.System2.K Solution.K (digit16
      Solution.map10)) (Long.System2.tab.d216.full Long.System2.K 223 Long.System2.tab)),
      ([-1], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.x718.full System4.K N System4.tab)), ([1], Form.cols (Passage.grow
      System6.K Solution.K (digit16 Solution.map6)) (System6.tab.x774.full System6.K N
      System6.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion10.vanishes_cols Long.System2.d216_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), List.forall_mem_cons.2
      ⟨Solution.portion6.vanishes_cols System6.x774_vanishes (by decide +kernel), fun _ h =>
      absurd h List.not_mem_nil⟩⟩⟩)

theorem CD.lim21 :
    ((CD.c21).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 12) (D := 5) (M := 223)
    (l := [337, 352, 353, 359, 812, 826, 861, 1251, 1517, 2550, 2787, 3354, 3366, 3385, 3568,
      3614, 3615, 3616, 3618, 3734, 3775, 3998, 3999, 4244])
    (c := [([0, 0, -16, 16], Form.cols (Passage.grow Long.System2.K Solution.K (digit16
      Solution.map10)) (Long.System2.tab.d217.full Long.System2.K 223 Long.System2.tab)), ([1,
      -1, 4], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.x718.full System4.K N System4.tab)), ([0, -4], Form.cols (Passage.grow
      System6.K Solution.K (digit16 Solution.map6)) (System6.tab.x774.full System6.K N
      System6.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion10.vanishes_cols Long.System2.d217_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), List.forall_mem_cons.2
      ⟨Solution.portion6.vanishes_cols System6.x774_vanishes (by decide +kernel), fun _ h =>
      absurd h List.not_mem_nil⟩⟩⟩)

theorem CD.lim22 :
    ((CD.c22).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 12) (D := 5) (M := 223)
    (l := [1251, 1517, 2550, 3366, 3734, 3775, 3975, 4245])
    (c := [([0, 0, -24, 8], Form.cols (Passage.grow Long.System2.K Solution.K (digit16
      Solution.map10)) (Long.System2.tab.d218.full Long.System2.K 223 Long.System2.tab)), ([3,
      -7, 10], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.x718.full System4.K N System4.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion10.vanishes_cols Long.System2.d218_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem CD.lim23 :
    ((CD.c23).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 14) (D := 5) (M := 223)
    (l := [1251, 1517, 2550, 3366, 3734, 3775, 3979, 4004, 4247])
    (c := [([0, 96, -128, 32], Form.cols (Passage.grow Long.System2.K Solution.K (digit16
      Solution.map10)) (Long.System2.tab.d220.full Long.System2.K 223 Long.System2.tab)),
      ([-21, 15], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.x718.full System4.K N System4.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion10.vanishes_cols Long.System2.d220_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem CD.lim24 :
    ((CD.c24).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 13) (D := 5) (M := 223)
    (l := [1251, 1517, 2550, 2952, 2953, 3366, 3734, 3775, 4248])
    (c := [([0, 48, -64, 16], Form.cols (Passage.grow Long.System2.K Solution.K (digit16
      Solution.map10)) (Long.System2.tab.d221.full Long.System2.K 223 Long.System2.tab)), ([3,
      -14, 5], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.x718.full System4.K N System4.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion10.vanishes_cols Long.System2.d221_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem CD.lim25 :
    ((CD.c25).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 10) (D := 4) (M := 223)
    (l := [337, 352, 353, 359, 812, 826, 861, 1251, 1517, 2550, 2787, 3354, 3366, 3385, 3568,
      3614, 3615, 3616, 3618, 3734, 3775, 4005, 4015, 4249])
    (c := [([2, -4, 2], Form.cols (Passage.grow Long.System2.K Solution.K (digit16
      Solution.map10)) (Long.System2.tab.d222.full Long.System2.K 223 Long.System2.tab)),
      ([-1], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.x718.full System4.K N System4.tab)), ([1], Form.cols (Passage.grow
      System6.K Solution.K (digit16 Solution.map6)) (System6.tab.x774.full System6.K N
      System6.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion10.vanishes_cols Long.System2.d222_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), List.forall_mem_cons.2
      ⟨Solution.portion6.vanishes_cols System6.x774_vanishes (by decide +kernel), fun _ h =>
      absurd h List.not_mem_nil⟩⟩⟩)

theorem CE.lim0 (hh8 : headsBad System8.heads ⊆ bad) :
    ((CE.c0).form CE.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 99) (D := 29) (M := 223)
    (l := [224, 225, 226, 241, 242, 256, 279, 280, 314, 315, 336, 337, 347, 349, 352, 353, 359,
      372, 373, 374, 376, 377, 398, 409, 437, 438, 522, 523, 551, 552, 553, 556, 557, 595,
      603, 604, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 630, 631, 632, 633,
      634, 642, 650, 651, 652, 653, 654, 655, 657, 658, 659, 660, 661, 664, 665, 666, 667,
      668, 669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 685, 686, 688, 693,
      696, 699, 703, 704, 719, 721, 723, 724, 727, 728, 730, 731, 762, 764, 766, 767, 768,
      770, 771, 772, 773, 774, 775, 776, 779, 780, 781, 783, 784, 785, 786, 787, 789, 790,
      792, 793, 801, 802, 803, 805, 809, 812, 813, 816, 826, 861, 868, 875, 876, 878, 880,
      882, 887, 903, 926, 946, 947, 958, 959, 960, 961, 962, 963, 964, 965, 966, 968, 972,
      979, 981, 982, 983, 984, 985, 986, 989, 996, 997, 998, 999, 1001, 1002, 1003, 1004,
      1005, 1006, 1007, 1013, 1017, 1018, 1019, 1023, 1024, 1025, 1026, 1089, 1090, 1091,
      1092, 1093, 1094, 1120, 1121, 1124, 1126, 1131, 1133, 1134, 1135, 1136, 1137, 1138,
      1139, 1140, 1141, 1142, 1152, 1153, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163,
      1164, 1175, 1180, 1181, 1182, 1183, 1214, 1215, 1216, 1217, 1221, 1222, 1223, 1251,
      1291, 1292, 1293, 1294, 1295, 1297, 1303, 1305, 1306, 1308, 1311, 1314, 1315, 1317,
      1318, 1319, 1320, 1321, 1322, 1324, 1325, 1326, 1327, 1328, 1330, 1331, 1335, 1336,
      1339, 1342, 1343, 1344, 1345, 1346, 1347, 1348, 1349, 1370, 1372, 1382, 1395, 1396,
      1397, 1398, 1400, 1401, 1447, 1464, 1467, 1484, 1485, 1498, 1499, 1505, 1513, 1514,
      1517, 1541, 1542, 1543, 1546, 1547, 1548, 1550, 1662, 1663, 1742, 1743, 1746, 1748,
      1749, 1750, 1787, 1864, 1865, 1866, 1867, 1875, 1876, 1881, 1882, 1883, 1884, 2185,
      2247, 2259, 2312, 2329, 2332, 2472, 2473, 2474, 2476, 2478, 2502, 2508, 2509, 2510,
      2529, 2541, 2542, 2550, 2572, 2573, 2574, 2634, 2679, 2680, 2683, 2702, 2705, 2787,
      2790, 2791, 2800, 2801, 2802, 2803, 2806, 2809, 2810, 2815, 2819, 2823, 2824, 2825,
      2826, 2827, 2828, 2829, 2830, 2831, 2835, 2839, 2846, 2866, 2871, 2883, 2901, 2936,
      2937, 2938, 2939, 2948, 2949, 2950, 2951, 2952, 2954, 2955, 2956, 2957, 2958, 2959,
      2963, 2982, 3027, 3031, 3033, 3037, 3044, 3045, 3079, 3199, 3253, 3254, 3259, 3262,
      3286, 3293, 3299, 3354, 3360, 3366, 3371, 3380, 3384, 3385, 3388, 3396, 3397, 3433,
      3498, 3499, 3568, 3614, 3615, 3616, 3618, 3734, 3775, 3972, 3973, 3974, 3975, 3976,
      3977, 3978, 3979, 3980, 3981, 4120])
    (c := [([1], Form.cols (Passage.grow System8.K Solution.K (digit16 Solution.map8))
      (System8.wide.d93.full System8.K N System8.wide)), ([0, 0, 0, 0, 0, -21364070547456000,
      2314144252772352000, -28187533126989250560, 148431001613727006720,
      -406926826363660861440, 530691689101178142720, 60592462360100536320,
      -1319756456476221603840, 1977144683994095616000, -1041030379107873423360,
      -582193309194693181440, 1310121637497785548800, -946981037495219650560,
      363102856811265392640, -73427076103085752320, 6125506307366584320], Form.cols
      (Passage.grow System4.K Solution.K (digit16 Solution.map4)) (System4.tab.x718.full
      System4.K N System4.tab)), ([0, 0, 0, 0, 0, 21364070547456000, -2314144252772352000,
      28187533126989250560, -148431001613727006720, 406926826363660861440,
      -530691689101178142720, -60592462360100536320, 1319756456476221603840,
      -1977144683994095616000, 1041030379107873423360, 582193309194693181440,
      -1310121637497785548800, 946981037495219650560, -363102856811265392640,
      73427076103085752320, -6125506307366584320], Form.cols (Passage.grow System6.K
      Solution.K (digit16 Solution.map6)) (System6.tab.x774.full System6.K N System6.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion8.vanishes_cols (System8.d93_vanishes hh8)
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), List.forall_mem_cons.2
      ⟨Solution.portion6.vanishes_cols System6.x774_vanishes (by decide +kernel), fun _ h =>
      absurd h List.not_mem_nil⟩⟩⟩)

theorem CE.lim1 (hh8 : headsBad System8.heads ⊆ bad) :
    ((CE.c1).form CE.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 103) (D := 32) (M := 223)
    (l := [224, 225, 226, 227, 228, 229, 230, 241, 242, 256, 311, 325, 336, 337, 347, 349, 352,
      353, 359, 376, 377, 437, 438, 509, 517, 549, 550, 551, 552, 553, 556, 557, 595, 603,
      604, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 630, 631, 632, 633, 634,
      642, 650, 651, 652, 653, 654, 655, 657, 658, 659, 660, 661, 664, 665, 666, 667, 668,
      669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 685, 686, 687, 688, 693,
      696, 699, 700, 701, 703, 704, 719, 721, 723, 724, 727, 728, 730, 731, 762, 764, 766,
      767, 768, 770, 771, 772, 773, 774, 775, 776, 779, 780, 781, 783, 784, 785, 786, 787,
      789, 790, 792, 793, 801, 802, 803, 805, 809, 812, 813, 816, 826, 853, 854, 855, 856,
      857, 858, 861, 868, 875, 876, 878, 880, 882, 887, 903, 926, 946, 947, 958, 959, 960,
      961, 962, 963, 964, 965, 966, 968, 972, 973, 975, 979, 981, 982, 983, 984, 985, 986,
      989, 997, 998, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1013, 1017, 1023,
      1024, 1025, 1026, 1089, 1090, 1091, 1092, 1093, 1094, 1120, 1121, 1122, 1123, 1124,
      1126, 1131, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1144, 1145,
      1146, 1147, 1149, 1150, 1152, 1153, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161,
      1162, 1163, 1164, 1174, 1175, 1180, 1181, 1182, 1214, 1215, 1216, 1217, 1221, 1222,
      1223, 1251, 1291, 1292, 1293, 1294, 1295, 1297, 1303, 1305, 1306, 1308, 1311, 1314,
      1315, 1317, 1318, 1319, 1320, 1321, 1322, 1324, 1325, 1326, 1327, 1328, 1330, 1331,
      1335, 1336, 1339, 1342, 1343, 1344, 1345, 1346, 1347, 1348, 1349, 1370, 1372, 1382,
      1395, 1396, 1397, 1398, 1400, 1401, 1447, 1464, 1467, 1484, 1485, 1498, 1499, 1505,
      1508, 1509, 1513, 1514, 1517, 1538, 1541, 1542, 1543, 1546, 1547, 1548, 1550, 1662,
      1663, 1742, 1743, 1746, 1749, 1750, 1767, 1787, 1864, 1865, 1866, 1867, 1875, 1876,
      1881, 1882, 1883, 1884, 2185, 2223, 2238, 2247, 2259, 2312, 2329, 2332, 2390, 2472,
      2473, 2474, 2476, 2478, 2502, 2515, 2529, 2541, 2542, 2550, 2572, 2573, 2574, 2634,
      2679, 2680, 2683, 2702, 2705, 2787, 2791, 2800, 2801, 2802, 2803, 2806, 2809, 2810,
      2815, 2816, 2819, 2823, 2824, 2825, 2826, 2827, 2828, 2829, 2830, 2831, 2835, 2839,
      2846, 2866, 2871, 2883, 2901, 2936, 2938, 2952, 2954, 2955, 2956, 2957, 2958, 2959,
      2963, 2982, 3010, 3027, 3031, 3033, 3037, 3044, 3045, 3079, 3199, 3259, 3262, 3286,
      3292, 3293, 3354, 3366, 3371, 3380, 3382, 3384, 3385, 3396, 3397, 3433, 3568, 3614,
      3615, 3616, 3618, 3734, 3775, 3854, 3972, 3973, 3974, 3975, 3976, 3977, 3978, 3979,
      3980, 3981, 3988, 4151])
    (c := [([1], Form.cols (Passage.grow System8.K Solution.K (digit16 Solution.map8))
      (System8.wide.d124.full System8.K N System8.wide)), ([0, 0, 0, 0, 0, 2670508818432000,
      -305291084507136000, 5288425427455672320, -42892496447430389760, 202682570744942346240,
      -596764857974509486080, 1061292346491199979520, -824482288457262489600,
      -922256296775682785280, 3473096784808935997440, -4416389903530616094720,
      2313865097685654589440, 1120706873622039674880, -2993685868678297927680,
      2566195681800600944640, -1265338201602639790080, 377883501980716892160,
      -63492878249943367680, 4594129730524938240], Form.cols (Passage.grow System4.K
      Solution.K (digit16 Solution.map4)) (System4.tab.x718.full System4.K N System4.tab)),
      ([0, 0, 0, 0, 0, 2670508818432000, -299950066870272000, 4688525293715128320,
      -33515445860000133120, 135651679024942080000, -325461499924625326080,
      410369346641949327360, -3743595173363834880, -929743487122410455040,
      1613609810564115087360, -1189170282402385920000, -64475467119117250560,
      991755939383805173760, -1010173989910687580160, 545847701979225784320,
      -173642797644188221440, 30597906692340449280, -2297064865262469120], Form.cols
      (Passage.grow System6.K Solution.K (digit16 Solution.map6)) (System6.tab.x774.full
      System6.K N System6.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion8.vanishes_cols (System8.d124_vanishes hh8)
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), List.forall_mem_cons.2
      ⟨Solution.portion6.vanishes_cols System6.x774_vanishes (by decide +kernel), fun _ h =>
      absurd h List.not_mem_nil⟩⟩⟩)

end QED.FourLoop.LoopC.NumC.Solved
