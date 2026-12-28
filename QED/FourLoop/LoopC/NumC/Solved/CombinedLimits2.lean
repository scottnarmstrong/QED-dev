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
# The combinations tend to zero, part 2
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Solved

open QED.FourLoop.LoopC.NumC QED.FourLoop.LoopB QED.FourLoop.LoopB.NumberB
open QED.FourLoop.LoopB.Families QED.FourLoop.LoopB.Passage QED.FourLoop.Passage

variable {bad : Finset ℝ}

theorem C.lim40 :
    ((C.c40).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 6) (D := 3) (M := 223)
    (l := [463, 517, 3819, 3820, 3821, 4167])
    (c := [([0, 2], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d140.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d140.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d140_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d140_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim41 :
    ((C.c41).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 5) (D := 2) (M := 223)
    (l := [520, 521, 3822, 4172])
    (c := [([1], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d145.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d145.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d145_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d145_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim42 :
    ((C.c42).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 6) (D := 2) (M := 223)
    (l := [328, 524, 3794, 3823, 4174])
    (c := [([1], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d147.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d147.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d147_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d147_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim43 :
    ((C.c43).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 6) (D := 2) (M := 223)
    (l := [278, 527, 3786, 3824, 4176])
    (c := [([1], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d149.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d149.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d149_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d149_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim44 :
    ((C.c44).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 5) (D := 2) (M := 223)
    (l := [456, 457, 3825, 4201])
    (c := [([1], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d174.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d174.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d174_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d174_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim45 :
    ((C.c45).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 5) (D := 2) (M := 223)
    (l := [3826, 4203])
    (c := [([1], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d176.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d176.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d176_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d176_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim46 :
    ((C.c46).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 5) (D := 2) (M := 223)
    (l := [567, 568, 3827, 4205])
    (c := [([1], Form.cols (Passage.grow System6.K Solution.K (digit16 Solution.map6))
      (System6.tab.d178.full System6.K N System6.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d178.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion6.vanishes_cols System6.d178_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d178_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim47 :
    ((C.c47).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 5) (D := 2) (M := 223)
    (l := [3971, 4118])
    (c := [([1], Form.cols (Passage.grow System8.K Solution.K (digit16 Solution.map8))
      (System8.tab.d91.full System8.K N System8.tab)), ([-1], Form.cols (Passage.grow System.K
      Solution.K (digit16 Solution.map1)) (System.tab.d91.full System.K N System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion8.vanishes_cols System8.d91_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d91_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim48 :
    ((C.c48).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 9) (D := 3) (M := 223)
    (l := [373, 374, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 3982, 3983, 3984,
      4124])
    (c := [([0, 4], Form.cols (Passage.grow System8.K Solution.K (digit16 Solution.map8))
      (System8.tab.d97.full System8.K N System8.tab)), ([-1], Form.cols (Passage.grow System.K
      Solution.K (digit16 Solution.map1)) (System.tab.d97.full System.K N System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion8.vanishes_cols System8.d97_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d97_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim49 :
    ((C.c49).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 9) (D := 3) (M := 223)
    (l := [435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 3985, 3986, 3987, 4132])
    (c := [([0, 4], Form.cols (Passage.grow System8.K Solution.K (digit16 Solution.map8))
      (System8.tab.d105.full System8.K N System8.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d105.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion8.vanishes_cols System8.d105_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d105_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem C.lim50 :
    ((C.c50).form C.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 7) (D := 3) (M := 223)
    (l := [332, 333, 579, 580, 3989, 3990, 3991, 4211])
    (c := [([0, 2], Form.cols (Passage.grow System8.K Solution.K (digit16 Solution.map8))
      (System8.tab.d184.full System8.K N System8.tab)), ([-1], Form.cols (Passage.grow
      System.K Solution.K (digit16 Solution.map1)) (System.tab.d184.full System.K N
      System.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion8.vanishes_cols System8.d184_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols
      System.d184_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem CB.lim0 (hh8 : headsBad System8.heads ⊆ bad) :
    ((CB.c0).form CB.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 99) (D := 29) (M := 223)
    (l := [224, 225, 226, 241, 242, 256, 279, 280, 314, 315, 336, 347, 349, 372, 373, 374, 376,
      377, 398, 409, 437, 438, 522, 523, 551, 552, 553, 556, 557, 595, 603, 604, 610, 611,
      612, 613, 614, 615, 616, 617, 618, 619, 620, 630, 631, 632, 633, 634, 642, 650, 651,
      652, 653, 654, 655, 657, 658, 659, 660, 661, 664, 665, 666, 667, 668, 669, 670, 671,
      672, 673, 674, 675, 676, 677, 678, 679, 680, 685, 686, 688, 693, 696, 699, 703, 704,
      719, 721, 723, 724, 727, 728, 730, 731, 762, 764, 766, 767, 768, 770, 771, 772, 773,
      774, 775, 776, 779, 780, 781, 783, 784, 785, 786, 787, 789, 790, 792, 793, 801, 802,
      803, 805, 809, 812, 813, 816, 868, 875, 876, 878, 880, 882, 887, 903, 926, 946, 947,
      958, 959, 960, 961, 962, 963, 964, 965, 966, 968, 972, 979, 981, 982, 983, 984, 985,
      986, 989, 996, 997, 998, 999, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1013, 1017,
      1018, 1019, 1023, 1024, 1025, 1026, 1089, 1090, 1091, 1092, 1093, 1094, 1120, 1121,
      1124, 1126, 1131, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1152,
      1153, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1175, 1180, 1181, 1182,
      1183, 1214, 1215, 1216, 1217, 1221, 1222, 1223, 1291, 1292, 1293, 1294, 1295, 1297,
      1303, 1305, 1306, 1308, 1311, 1314, 1315, 1317, 1318, 1319, 1320, 1321, 1322, 1324,
      1325, 1326, 1327, 1328, 1330, 1331, 1335, 1336, 1339, 1342, 1343, 1344, 1345, 1346,
      1347, 1348, 1349, 1370, 1372, 1382, 1395, 1396, 1397, 1398, 1400, 1401, 1447, 1464,
      1467, 1484, 1485, 1498, 1499, 1505, 1513, 1514, 1541, 1542, 1543, 1546, 1547, 1548,
      1550, 1662, 1663, 1742, 1743, 1746, 1748, 1749, 1750, 1787, 1864, 1865, 1866, 1867,
      1875, 1876, 1881, 1882, 1883, 1884, 2185, 2247, 2259, 2312, 2329, 2332, 2472, 2473,
      2474, 2476, 2478, 2502, 2508, 2509, 2510, 2529, 2541, 2542, 2572, 2573, 2574, 2634,
      2679, 2680, 2683, 2702, 2705, 2787, 2790, 2791, 2800, 2801, 2802, 2803, 2806, 2809,
      2810, 2815, 2819, 2823, 2824, 2825, 2826, 2827, 2828, 2829, 2830, 2831, 2835, 2839,
      2846, 2866, 2871, 2883, 2901, 2936, 2937, 2938, 2939, 2948, 2949, 2950, 2951, 2952,
      2954, 2955, 2956, 2957, 2958, 2959, 2963, 2982, 3027, 3031, 3033, 3037, 3044, 3045,
      3079, 3199, 3253, 3254, 3259, 3262, 3286, 3293, 3299, 3360, 3371, 3380, 3384, 3388,
      3396, 3397, 3433, 3498, 3499, 3906, 3907, 3972, 3973, 3974, 3975, 3976, 3977, 3978,
      3979, 3980, 3981, 4120])
    (c := [([0, 0, 0, 0, 0, 0, -170912564379648000, 18854979150938112000, -262697485624651284480,
      1656961696963822878720, -5855810901744833003520, 11943810747537814978560,
      -11261741937647332884480, -7281997536761956270080, 37418000474453114880000,
      -50520609628578290073600, 27816097064121194250240, 11467823014234387906560,
      -33195340973483871436800, 28537492554395921940480, -13972910617766689505280,
      4128660122598427852800, -685424709742551367680, 49004050458932674560], Form.cols
      (Passage.grow Long.System2.K Solution.K (digit16 Solution.map10))
      (Long.System2.tab.d93.full Long.System2.K 223 Long.System2.tab)), ([-1], Form.cols
      (Passage.grow System8.K Solution.K (digit16 Solution.map8)) (System8.wide.d93.full
      System8.K N System8.wide))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion10.vanishes_cols Long.System2.d93_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion8.vanishes_cols
      (System8.d93_vanishes hh8) (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem CD.lim0 :
    ((CD.c0).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 9) (D := 3) (M := 223)
    (l := [314, 315, 1251, 1517, 2550, 3366, 3734, 3775, 4080])
    (c := [([0, 2], Form.cols (Passage.grow System.K Solution.K (digit16 Solution.map1))
      (System.tab.d53.full System.K N System.tab)), ([-3], Form.cols (Passage.grow System4.K
      Solution.K (digit16 Solution.map4)) (System4.tab.x718.full System4.K N System4.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols System.d53_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem CD.lim1 :
    ((CD.c1).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 10) (D := 3) (M := 223)
    (l := [360, 361, 362, 1251, 1517, 2550, 3366, 3734, 3775, 4099])
    (c := [([0, 2], Form.cols (Passage.grow System.K Solution.K (digit16 Solution.map1))
      (System.tab.d72.full System.K N System.tab)), ([-5], Form.cols (Passage.grow System4.K
      Solution.K (digit16 Solution.map4)) (System4.tab.x718.full System4.K N System4.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols System.d72_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem CD.lim2 :
    ((CD.c2).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 10) (D := 4) (M := 223)
    (l := [429, 430, 431, 1251, 1517, 2550, 3366, 3734, 3775, 4129])
    (c := [([0, -8, 8], Form.cols (Passage.grow System.K Solution.K (digit16 Solution.map1))
      (System.tab.d102.full System.K N System.tab)), ([-3], Form.cols (Passage.grow System4.K
      Solution.K (digit16 Solution.map4)) (System4.tab.x718.full System4.K N System4.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols System.d102_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem CD.lim3 :
    ((CD.c3).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 11) (D := 4) (M := 223)
    (l := [429, 432, 434, 1251, 1517, 2550, 3366, 3734, 3775, 4131])
    (c := [([0, -8, 8], Form.cols (Passage.grow System.K Solution.K (digit16 Solution.map1))
      (System.tab.d104.full System.K N System.tab)), ([-5, 2], Form.cols (Passage.grow
      System4.K Solution.K (digit16 Solution.map4)) (System4.tab.x718.full System4.K N
      System4.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols System.d104_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem CD.lim4 :
    ((CD.c4).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 8) (D := 3) (M := 223)
    (l := [463, 464, 1251, 1517, 2550, 3366, 3734, 3775, 4137])
    (c := [([1], Form.cols (Passage.grow System.K Solution.K (digit16 Solution.map1))
      (System.tab.d110.full System.K N System.tab)), ([-1], Form.cols (Passage.grow System4.K
      Solution.K (digit16 Solution.map4)) (System4.tab.x718.full System4.K N System4.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols System.d110_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem CD.lim5 :
    ((CD.c5).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 11) (D := 4) (M := 223)
    (l := [441, 460, 461, 462, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 480, 481,
      482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 1251, 1517, 2550,
      3366, 3734, 3775, 4141])
    (c := [([-1, 1], Form.cols (Passage.grow System.K Solution.K (digit16 Solution.map1))
      (System.tab.d114.full System.K N System.tab)), ([1], Form.cols (Passage.grow System4.K
      Solution.K (digit16 Solution.map4)) (System4.tab.x718.full System4.K N System4.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols System.d114_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem CD.lim6 :
    ((CD.c6).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 9) (D := 3) (M := 223)
    (l := [495, 496, 497, 1251, 1517, 2550, 3366, 3734, 3775, 4143])
    (c := [([-1, 1], Form.cols (Passage.grow System.K Solution.K (digit16 Solution.map1))
      (System.tab.d116.full System.K N System.tab)), ([2], Form.cols (Passage.grow System4.K
      Solution.K (digit16 Solution.map4)) (System4.tab.x718.full System4.K N System4.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols System.d116_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem CD.lim7 :
    ((CD.c7).form CD.col).Vanishes bad fun d x c => Solution.value d x (T.back c) :=
  GroupData.relVanishes_cmb (B := 9) (D := 4) (M := 223)
    (l := [512, 513, 1251, 1517, 2550, 3366, 3734, 3775, 4163])
    (c := [([0, -4, 4], Form.cols (Passage.grow System.K Solution.K (digit16 Solution.map1))
      (System.tab.d136.full System.K N System.tab)), ([-1], Form.cols (Passage.grow System4.K
      Solution.K (digit16 Solution.map4)) (System4.tab.x718.full System4.K N System4.tab))])
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨Solution.portion1.vanishes_cols System.d136_vanishes
      (by decide +kernel), List.forall_mem_cons.2 ⟨Solution.portion4.vanishes_cols
      System4.x718_vanishes (by decide +kernel), fun _ h => absurd h List.not_mem_nil⟩⟩)

end QED.FourLoop.LoopC.NumC.Solved
