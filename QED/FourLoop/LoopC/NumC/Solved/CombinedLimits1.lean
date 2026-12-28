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
# The combinations tend to zero, part 1
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Solved

open QED.FourLoop.LoopC.NumC QED.FourLoop.LoopB QED.FourLoop.LoopB.NumberB
open QED.FourLoop.LoopB.Families QED.FourLoop.LoopB.Passage QED.FourLoop.Passage

variable {bad : Finset ℝ}

theorem C.lim20 :
    ((C.c20).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 5) (D := 2) (M := 223)
    (l := [257, 258, 3784, 4051])
    (c := [([1], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d24.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow System.K
      Solution.K (digit16 Solution.map1)) (System.tab.d24.full System.K N System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d24_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d24_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim21 :
    ((C.c21).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 5) (D := 2) (M := 223)
    (l := [267, 268, 3766, 3767, 3785, 4057])
    (c := [([1], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d30.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow System.K
      Solution.K (digit16 Solution.map1)) (System.tab.d30.full System.K N System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d30_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d30_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim22 :
    ((C.c22).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 5) (D := 2) (M := 223)
    (l := [278, 3786, 4062])
    (c := [([1], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d35.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow System.K
      Solution.K (digit16 Solution.map1)) (System.tab.d35.full System.K N System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d35_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d35_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim23 :
    ((C.c23).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 5) (D := 2) (M := 223)
    (l := [3787, 4063])
    (c := [([1], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d36.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow System.K
      Solution.K (digit16 Solution.map1)) (System.tab.d36.full System.K N System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d36_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d36_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim24 :
    ((C.c24).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 5) (D := 2) (M := 223)
    (l := [281, 3788, 4065])
    (c := [([1], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d38.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow System.K
      Solution.K (digit16 Solution.map1)) (System.tab.d38.full System.K N System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d38_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d38_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim25 :
    ((C.c25).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 5) (D := 2) (M := 223)
    (l := [288, 289, 3789, 3790, 4069])
    (c := [([1], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d42.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow System.K
      Solution.K (digit16 Solution.map1)) (System.tab.d42.full System.K N System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d42_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d42_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim26 :
    ((C.c26).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 5) (D := 2) (M := 223)
    (l := [313, 3791, 4079])
    (c := [([1], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d52.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow System.K
      Solution.K (digit16 Solution.map1)) (System.tab.d52.full System.K N System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d52_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d52_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim27 :
    ((C.c27).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 5) (D := 2) (M := 223)
    (l := [319, 320, 3792, 4085])
    (c := [([1], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d58.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow System.K
      Solution.K (digit16 Solution.map1)) (System.tab.d58.full System.K N System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d58_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d58_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim28 :
    ((C.c28).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 7) (D := 3) (M := 223)
    (l := [3517, 3768, 3793, 4090])
    (c := [([0, 4], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d63.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow System.K
      Solution.K (digit16 Solution.map1)) (System.tab.d63.full System.K N System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d63_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d63_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim29 :
    ((C.c29).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 5) (D := 2) (M := 223)
    (l := [328, 3794, 4091])
    (c := [([1], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d64.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow System.K
      Solution.K (digit16 Solution.map1)) (System.tab.d64.full System.K N System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d64_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d64_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim30 :
    ((C.c30).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 5) (D := 2) (M := 223)
    (l := [329, 3795, 4093])
    (c := [([1], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d66.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow System.K
      Solution.K (digit16 Solution.map1)) (System.tab.d66.full System.K N System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d66_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d66_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim31 :
    ((C.c31).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 5) (D := 2) (M := 223)
    (l := [330, 331, 3796, 4094])
    (c := [([1], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d67.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow System.K
      Solution.K (digit16 Solution.map1)) (System.tab.d67.full System.K N System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d67_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d67_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim32 :
    ((C.c32).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 10) (D := 3) (M := 223)
    (l := [334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350,
      351, 352, 353, 354, 355, 356, 357, 358, 359, 3797, 3798, 4097])
    (c := [([0, 4], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d70.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow System.K
      Solution.K (digit16 Solution.map1)) (System.tab.d70.full System.K N System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d70_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d70_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim33 :
    ((C.c33).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 5) (D := 2) (M := 223)
    (l := [376, 377, 3765, 3799, 3800, 4108])
    (c := [([1], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d81.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow System.K
      Solution.K (digit16 Solution.map1)) (System.tab.d81.full System.K N System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d81_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d81_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim34 :
    ((C.c34).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 7) (D := 3) (M := 223)
    (l := [397, 398, 3801, 3802, 3803, 4121])
    (c := [([0, 4], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d94.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow System.K
      Solution.K (digit16 Solution.map1)) (System.tab.d94.full System.K N System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d94_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d94_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim35 :
    ((C.c35).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 7) (D := 3) (M := 223)
    (l := [3804, 3805, 3806, 4139])
    (c := [([0, 4], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d112.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d112.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d112_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d112_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim36 :
    ((C.c36).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 7) (D := 3) (M := 223)
    (l := [3807, 3808, 3809, 4142])
    (c := [([0, 4], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d115.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d115.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d115_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d115_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim37 :
    ((C.c37).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 7) (D := 3) (M := 223)
    (l := [3810, 3811, 3812, 4154])
    (c := [([0, 4], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d127.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d127.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d127_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d127_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim38 :
    ((C.c38).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 7) (D := 3) (M := 223)
    (l := [505, 3813, 3814, 3815, 4155])
    (c := [([0, 4], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d128.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d128.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d128_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d128_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim39 :
    ((C.c39).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 6) (D := 3) (M := 223)
    (l := [3816, 3817, 3818, 4160])
    (c := [([0, 2], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d133.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d133.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d133_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d133_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

end QED.FourLoop.LoopC.NumC.Solved
