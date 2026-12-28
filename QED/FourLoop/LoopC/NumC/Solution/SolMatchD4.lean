/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Long.System2.Vanish0
public import QED.FourLoop.LoopC.NumC.System.Vanish0
public import QED.FourLoop.LoopC.NumC.System4.Vanish0
public import QED.FourLoop.LoopC.NumC.System6.Vanish0
public import QED.FourLoop.LoopC.NumC.System8.Vanish0
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion1
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion4
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion6
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion8
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion10
public import QED.FourLoop.LoopB.SolvedDerived

/-!
# The relations from two equations for one derivative, part 4

Two tables have an equation for the derivative of the same function. The stored forms are the
combinations without the derivative.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

theorem match_derived565 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 565) :=
  Bits.of_cmb (B := 5) (D := 2) (M := 223)
    (l := [498, 499, 3710, 4144])
    (c := [([1], Form.cols (LoopB.Passage.grow System4.K K (digit16 map4))
      (System4.tab.d117.full System4.K N System4.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d117.full System.K N System.tab))])
    565 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.d117_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d117_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived765 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 765) :=
  Bits.of_cmb (B := 6) (D := 2) (M := 223)
    (l := [278, 527, 3786, 3824, 4176])
    (c := [([1], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6))
      (System6.tab.d149.full System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d149.full System.K N System.tab))])
    765 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d149_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d149_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived772 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 772) :=
  Bits.of_cmb (B := 5) (D := 2) (M := 223)
    (l := [330, 331, 3796, 4094])
    (c := [([1], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6)) (System6.tab.d67.full
      System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow System.K K (digit16
      map1)) (System.tab.d67.full System.K N System.tab))])
    772 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d67_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d67_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived789 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 789) :=
  Bits.of_cmb (B := 7) (D := 3) (M := 223)
    (l := [500, 3711, 3712, 3713, 4145])
    (c := [([0, 4], Form.cols (LoopB.Passage.grow System4.K K (digit16 map4))
      (System4.tab.d118.full System4.K N System4.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d118.full System.K N System.tab))])
    789 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.d118_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d118_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived790 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 790) :=
  Bits.of_cmb (B := 99) (D := 29) (M := 223)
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
    (c := [([0, 0, 0, 0, 0, 0, -170912564379648000, 18854979150938112000,
      -262697485624651284480, 1656961696963822878720, -5855810901744833003520,
      11943810747537814978560, -11261741937647332884480, -7281997536761956270080,
      37418000474453114880000, -50520609628578290073600, 27816097064121194250240,
      11467823014234387906560, -33195340973483871436800, 28537492554395921940480,
      -13972910617766689505280, 4128660122598427852800, -685424709742551367680,
      49004050458932674560], Form.cols (LoopB.Passage.grow Long.System2.K K (digit16 map10))
      (Long.System2.tab.d93.full Long.System2.K 223 Long.System2.tab)), ([-1], Form.cols
      (LoopB.Passage.grow System8.K K (digit16 map8)) (System8.wide.d93.full System8.K N
      System8.wide))])
    790 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion10.vanishes_cols Long.System2.d93_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion8.vanishes_cols (System8.d93_vanishes hh8)
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived804 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 804) :=
  Bits.of_cmb (B := 7) (D := 3) (M := 223)
    (l := [397, 398, 3801, 3802, 3803, 4121])
    (c := [([0, 4], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6))
      (System6.tab.d94.full System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d94.full System.K N System.tab))])
    804 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d94_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d94_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived1057 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 1057) :=
  Bits.of_cmb (B := 7) (D := 3) (M := 223)
    (l := [398, 3714, 3715, 3716, 4146])
    (c := [([0, 4], Form.cols (LoopB.Passage.grow System4.K K (digit16 map4))
      (System4.tab.d119.full System4.K N System4.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System.K K (digit16 map1)) (System.tab.d119.full System.K N System.tab))])
    1057 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.d119_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d119_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem match_derived1146 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 1146) :=
  Bits.of_cmb (B := 5) (D := 2) (M := 223)
    (l := [313, 3791, 4079])
    (c := [([1], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6)) (System6.tab.d52.full
      System6.K N System6.tab)), ([-1], Form.cols (LoopB.Passage.grow System.K K (digit16
      map1)) (System.tab.d52.full System.K N System.tab))])
    1146 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.d52_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d52_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem matchD4 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 565) (Nat.shiftLeft 1 765)) (Nat.lor
        (Nat.shiftLeft 1 772) (Nat.shiftLeft 1 789))) (Nat.lor (Nat.lor (Nat.shiftLeft 1 790)
        (Nat.shiftLeft 1 804)) (Nat.lor (Nat.shiftLeft 1 1057) (Nat.shiftLeft 1 1146)))) :=
  ((((match_derived565 hh8)).or
    ((match_derived765 hh8))).or
    (((match_derived772 hh8)).or
    ((match_derived789 hh8)))).or
    ((((match_derived790 hh8)).or
    ((match_derived804 hh8))).or
    (((match_derived1057 hh8)).or
    ((match_derived1146 hh8))))

end QED.FourLoop.LoopC.NumC.Solution
