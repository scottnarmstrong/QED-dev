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
# The combinations tend to zero, part 0
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Solved

open QED.FourLoop.LoopC.NumC QED.FourLoop.LoopB QED.FourLoop.LoopB.NumberB
open QED.FourLoop.LoopB.Families QED.FourLoop.LoopB.Passage QED.FourLoop.Passage

variable {bad : Finset ℝ}

theorem C.lim0 :
    ((C.c0).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 7) (D := 3) (M := 223)
    (l := [324, 325, 3688, 3689, 4088])
    (c := [([0, 4], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.d61.full System4.K N System4.tab)), ([-1], Form.cols (Passage.grow System.K
      Solution.K (digit16 Solution.map1)) (System.tab.d61.full System.K N System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols System4.d61_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d61_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim1 :
    ((C.c1).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 10) (D := 4) (M := 223)
    (l := [372, 373, 374, 409, 429, 430, 431, 496, 2483, 2485, 2498, 2499, 2502, 2503, 2504, 2505,
      2506, 2507, 2511, 2617, 2761, 3121, 3290, 3291, 3690, 3691, 4098])
    (c := [([0, 2], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.d71.full System4.K N System4.tab)), ([-1], Form.cols (Passage.grow
      System3.K Solution.K (digit16 Solution.map3)) (System3.tab.d71.full System3.K N
      System3.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols System4.d71_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion3.vanishes_cols
      System3.d71_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim2 :
    ((C.c2).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 6) (D := 2) (M := 223)
    (l := [366, 3692, 3693, 4101])
    (c := [([1], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.d74.full System4.K N System4.tab)), ([-1], Form.cols (Passage.grow System.K
      Solution.K (digit16 Solution.map1)) (System.tab.d74.full System.K N System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols System4.d74_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d74_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim3 :
    ((C.c3).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 6) (D := 3) (M := 223)
    (l := [3694, 3695, 3696, 4111])
    (c := [([0, 2], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.d84.full System4.K N System4.tab)), ([-1], Form.cols (Passage.grow System.K
      Solution.K (digit16 Solution.map1)) (System.tab.d84.full System.K N System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols System4.d84_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d84_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim4 :
    ((C.c4).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 5) (D := 2) (M := 223)
    (l := [394, 396, 3697, 4119])
    (c := [([1], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.d92.full System4.K N System4.tab)), ([-1], Form.cols (Passage.grow System.K
      Solution.K (digit16 Solution.map1)) (System.tab.d92.full System.K N System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols System4.d92_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d92_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim5 :
    ((C.c5).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 8) (D := 2) (M := 223)
    (l := [448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 3698, 3699, 3700, 4134])
    (c := [([2], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.d107.full System4.K N System4.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d107.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols System4.d107_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d107_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim6 :
    ((C.c6).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 7) (D := 3) (M := 223)
    (l := [3701, 3702, 3703, 4136])
    (c := [([0, 4], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.d109.full System4.K N System4.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d109.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols System4.d109_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d109_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim7 :
    ((C.c7).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 6) (D := 3) (M := 223)
    (l := [463, 464, 3704, 3705, 3706, 4137])
    (c := [([0, 2], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.d110.full System4.K N System4.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d110.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols System4.d110_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d110_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim8 :
    ((C.c8).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 10) (D := 3) (M := 223)
    (l := [441, 461, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482,
      483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 3707, 3708, 4140])
    (c := [([0, 4], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.d113.full System4.K N System4.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d113.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols System4.d113_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d113_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim9 :
    ((C.c9).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 10) (D := 3) (M := 223)
    (l := [441, 460, 461, 462, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 480, 481,
      482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 3708, 3709, 4141])
    (c := [([0, 4], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.d114.full System4.K N System4.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d114.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols System4.d114_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d114_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim10 :
    ((C.c10).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 5) (D := 2) (M := 223)
    (l := [498, 499, 3710, 4144])
    (c := [([1], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.d117.full System4.K N System4.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d117.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols System4.d117_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d117_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim11 :
    ((C.c11).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 7) (D := 3) (M := 223)
    (l := [500, 3711, 3712, 3713, 4145])
    (c := [([0, 4], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.d118.full System4.K N System4.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d118.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols System4.d118_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d118_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim12 :
    ((C.c12).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 7) (D := 3) (M := 223)
    (l := [398, 3714, 3715, 3716, 4146])
    (c := [([0, 4], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.d119.full System4.K N System4.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d119.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols System4.d119_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d119_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim13 :
    ((C.c13).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 5) (D := 2) (M := 223)
    (l := [3717, 4147])
    (c := [([1], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.d120.full System4.K N System4.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d120.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols System4.d120_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d120_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim14 :
    ((C.c14).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 6) (D := 3) (M := 223)
    (l := [3718, 3719, 3720, 4148])
    (c := [([0, 2], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.d121.full System4.K N System4.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d121.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols System4.d121_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d121_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim15 :
    ((C.c15).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 6) (D := 3) (M := 223)
    (l := [509, 510, 3721, 3722, 3723, 4159])
    (c := [([0, 2], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.d132.full System4.K N System4.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d132.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols System4.d132_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d132_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim16 :
    ((C.c16).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 6) (D := 3) (M := 223)
    (l := [3724, 3725, 3726, 4164])
    (c := [([0, 2], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.d137.full System4.K N System4.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d137.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols System4.d137_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d137_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim17 :
    ((C.c17).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 6) (D := 3) (M := 223)
    (l := [3727, 3728, 3729, 4166])
    (c := [([0, 2], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.d139.full System4.K N System4.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d139.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols System4.d139_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d139_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim18 :
    ((C.c18).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 6) (D := 3) (M := 223)
    (l := [518, 519, 3730, 3731, 3732, 4171])
    (c := [([0, 2], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.d144.full System4.K N System4.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d144.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols System4.d144_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d144_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim19 :
    ((C.c19).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 5) (D := 2) (M := 223)
    (l := [3733, 4198])
    (c := [([1], Form.cols (Passage.grow System4.K Solution.K (digit16 Solution.map4))
      (System4.tab.d171.full System4.K N System4.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d171.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols System4.d171_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d171_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

end QED.FourLoop.LoopC.NumC.Solved
