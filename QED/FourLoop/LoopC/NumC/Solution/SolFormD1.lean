/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System.Vanish0
public import QED.FourLoop.LoopC.NumC.System3.Vanish0
public import QED.FourLoop.LoopC.NumC.System4.Vanish0
public import QED.FourLoop.LoopC.NumC.System6.Vanish0
public import QED.FourLoop.LoopC.NumC.System8.Vanish0
public import QED.FourLoop.LoopC.NumC.Solution.SolTab
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion1
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion3
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion4
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion6
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion8
public import QED.FourLoop.LoopB.SolvedDerived

/-!
# The forms of the rows from two equations for one derivative, part 1

Two tables have an equation for the derivative of the same function. The stored forms are the
combinations without the derivative.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

theorem form_derived114 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 114) :=
  Bits.of_cmb (B := 11) (D := 4) (M := 223)
    (l := [441, 460, 461, 462, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 480, 481,
      482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 1251, 1517,
      2550, 3366, 3734, 3775, 4141])
    (c := [([-1, 1], Form.cols (LoopB.Passage.grow System.K K (digit16 map1))
      (System.tab.d114.full System.K N System.tab)), ([1], Form.cols (LoopB.Passage.grow
      System4.K K (digit16 map4)) (System4.tab.x718.full System4.K N System4.tab))])
    114 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d114_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem form_derived116 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 116) :=
  Bits.of_cmb (B := 9) (D := 3) (M := 223)
    (l := [495, 496, 497, 1251, 1517, 2550, 3366, 3734, 3775, 4143])
    (c := [([-1, 1], Form.cols (LoopB.Passage.grow System.K K (digit16 map1))
      (System.tab.d116.full System.K N System.tab)), ([2], Form.cols (LoopB.Passage.grow
      System4.K K (digit16 map4)) (System4.tab.x718.full System4.K N System4.tab))])
    116 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d116_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem form_derived124 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 124) :=
  Bits.of_cmb (B := 103) (D := 32) (M := 223)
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
    (c := [([1], Form.cols (LoopB.Passage.grow System8.K K (digit16 map8))
      (System8.wide.d124.full System8.K N System8.wide)), ([0, 0, 0, 0, 0, 2670508818432000,
      -305291084507136000, 5288425427455672320, -42892496447430389760,
      202682570744942346240, -596764857974509486080, 1061292346491199979520,
      -824482288457262489600, -922256296775682785280, 3473096784808935997440,
      -4416389903530616094720, 2313865097685654589440, 1120706873622039674880,
      -2993685868678297927680, 2566195681800600944640, -1265338201602639790080,
      377883501980716892160, -63492878249943367680, 4594129730524938240], Form.cols
      (LoopB.Passage.grow System4.K K (digit16 map4)) (System4.tab.x718.full System4.K N
      System4.tab)), ([0, 0, 0, 0, 0, 2670508818432000, -299950066870272000,
      4688525293715128320, -33515445860000133120, 135651679024942080000,
      -325461499924625326080, 410369346641949327360, -3743595173363834880,
      -929743487122410455040, 1613609810564115087360, -1189170282402385920000,
      -64475467119117250560, 991755939383805173760, -1010173989910687580160,
      545847701979225784320, -173642797644188221440, 30597906692340449280,
      -2297064865262469120], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6))
      (System6.tab.x774.full System6.K N System6.tab))])
    124 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion8.vanishes_cols (System8.d124_vanishes hh8)
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.x774_vanishes
            (by decide +kernel),
          fun _ h => absurd h List.not_mem_nil⟩⟩⟩)

theorem form_derived135 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 135) :=
  Bits.of_cmb (B := 12) (D := 4) (M := 223)
    (l := [1251, 1517, 2550, 3336, 3337, 3338, 3366, 3734, 3775, 4162])
    (c := [([0, 2], Form.cols (LoopB.Passage.grow System3.K K (digit16 map3))
      (System3.tab.d135.full System3.K N System3.tab)), ([-1, 6, 12], Form.cols
      (LoopB.Passage.grow System4.K K (digit16 map4)) (System4.tab.x718.full System4.K N
      System4.tab))])
    135 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion3.vanishes_cols System3.d135_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem form_derived136 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 136) :=
  Bits.of_cmb (B := 9) (D := 4) (M := 223)
    (l := [512, 513, 1251, 1517, 2550, 3366, 3734, 3775, 4163])
    (c := [([0, -4, 4], Form.cols (LoopB.Passage.grow System.K K (digit16 map1))
      (System.tab.d136.full System.K N System.tab)), ([-1], Form.cols (LoopB.Passage.grow
      System4.K K (digit16 map4)) (System4.tab.x718.full System4.K N System4.tab))])
    136 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d136_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem form_derived138 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 138) :=
  Bits.of_cmb (B := 10) (D := 4) (M := 223)
    (l := [514, 515, 516, 1251, 1517, 2550, 3366, 3734, 3775, 4165])
    (c := [([0, -4, 4], Form.cols (LoopB.Passage.grow System.K K (digit16 map1))
      (System.tab.d138.full System.K N System.tab)), ([5], Form.cols (LoopB.Passage.grow
      System4.K K (digit16 map4)) (System4.tab.x718.full System4.K N System4.tab))])
    138 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d138_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem form_derived140 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 140) :=
  Bits.of_cmb (B := 10) (D := 4) (M := 223)
    (l := [337, 352, 353, 359, 463, 517, 812, 826, 861, 1251, 1517, 2550, 2787, 3354, 3366,
      3385, 3568, 3614, 3615, 3616, 3618, 3734, 3775, 4167])
    (c := [([-4, 4], Form.cols (LoopB.Passage.grow System.K K (digit16 map1))
      (System.tab.d140.full System.K N System.tab)), ([1, -2], Form.cols (LoopB.Passage.grow
      System4.K K (digit16 map4)) (System4.tab.x718.full System4.K N System4.tab)), ([1],
      Form.cols (LoopB.Passage.grow System6.K K (digit16 map6)) (System6.tab.x774.full
      System6.K N System6.tab))])
    140 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d140_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.x774_vanishes
            (by decide +kernel),
          fun _ h => absurd h List.not_mem_nil⟩⟩⟩)

theorem form_derived145 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 145) :=
  Bits.of_cmb (B := 9) (D := 3) (M := 223)
    (l := [520, 521, 1251, 1517, 2550, 3366, 3734, 3775, 4172])
    (c := [([0, 4], Form.cols (LoopB.Passage.grow System.K K (digit16 map1))
      (System.tab.d145.full System.K N System.tab)), ([-3], Form.cols (LoopB.Passage.grow
      System4.K K (digit16 map4)) (System4.tab.x718.full System4.K N System4.tab))])
    145 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d145_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem formD1 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 114) (Nat.shiftLeft 1 116)) (Nat.lor
        (Nat.shiftLeft 1 124) (Nat.shiftLeft 1 135))) (Nat.lor (Nat.lor (Nat.shiftLeft 1 136)
        (Nat.shiftLeft 1 138)) (Nat.lor (Nat.shiftLeft 1 140) (Nat.shiftLeft 1 145)))) :=
  ((((form_derived114 hh8)).or
    ((form_derived116 hh8))).or
    (((form_derived124 hh8)).or
    ((form_derived135 hh8)))).or
    ((((form_derived136 hh8)).or
    ((form_derived138 hh8))).or
    (((form_derived140 hh8)).or
    ((form_derived145 hh8))))

end QED.FourLoop.LoopC.NumC.Solution
