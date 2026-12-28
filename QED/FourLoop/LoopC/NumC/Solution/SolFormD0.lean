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
# The forms of the rows from two equations for one derivative, part 0

Two tables have an equation for the derivative of the same function. The stored forms are the
combinations without the derivative.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

theorem form_derived53 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 53) :=
  Bits.of_cmb (B := 9) (D := 3) (M := 223)
    (l := [314, 315, 1251, 1517, 2550, 3366, 3734, 3775, 4080])
    (c := [([0, 2], Form.cols (LoopB.Passage.grow System.K K (digit16 map1))
      (System.tab.d53.full System.K N System.tab)), ([-3], Form.cols (LoopB.Passage.grow
      System4.K K (digit16 map4)) (System4.tab.x718.full System4.K N System4.tab))])
    53 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d53_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem form_derived60 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 60) :=
  Bits.of_cmb (B := 11) (D := 5) (M := 223)
    (l := [337, 352, 353, 359, 812, 826, 861, 1251, 1517, 2550, 2787, 3004, 3005, 3354, 3366,
      3385, 3568, 3614, 3615, 3616, 3618, 3734, 3775, 4087])
    (c := [([0, 8, -16, 8], Form.cols (LoopB.Passage.grow System3.K K (digit16 map3))
      (System3.tab.d60.full System3.K N System3.tab)), ([-2, 3], Form.cols
      (LoopB.Passage.grow System4.K K (digit16 map4)) (System4.tab.x718.full System4.K N
      System4.tab)), ([0, -1], Form.cols (LoopB.Passage.grow System6.K K (digit16 map6))
      (System6.tab.x774.full System6.K N System6.tab))])
    60 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion3.vanishes_cols System3.d60_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.x774_vanishes
            (by decide +kernel),
          fun _ h => absurd h List.not_mem_nil⟩⟩⟩)

theorem form_derived71 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 71) :=
  Bits.of_cmb (B := 10) (D := 4) (M := 223)
    (l := [372, 373, 374, 409, 429, 430, 431, 496, 1251, 1517, 2483, 2485, 2498, 2499, 2502,
      2503, 2504, 2505, 2506, 2507, 2511, 2550, 2617, 2761, 3290, 3291, 3366, 3734, 3775,
      4098])
    (c := [([1], Form.cols (LoopB.Passage.grow System3.K K (digit16 map3)) (System3.tab.d71.full
      System3.K N System3.tab)), ([2], Form.cols (LoopB.Passage.grow System4.K K (digit16
      map4)) (System4.tab.x718.full System4.K N System4.tab))])
    71 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion3.vanishes_cols System3.d71_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem form_derived72 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 72) :=
  Bits.of_cmb (B := 10) (D := 3) (M := 223)
    (l := [360, 361, 362, 1251, 1517, 2550, 3366, 3734, 3775, 4099])
    (c := [([0, 2], Form.cols (LoopB.Passage.grow System.K K (digit16 map1))
      (System.tab.d72.full System.K N System.tab)), ([-5], Form.cols (LoopB.Passage.grow
      System4.K K (digit16 map4)) (System4.tab.x718.full System4.K N System4.tab))])
    72 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d72_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem form_derived93 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 93) :=
  Bits.of_cmb (B := 99) (D := 29) (M := 223)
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
    (c := [([1], Form.cols (LoopB.Passage.grow System8.K K (digit16 map8))
      (System8.wide.d93.full System8.K N System8.wide)), ([0, 0, 0, 0, 0,
      -21364070547456000, 2314144252772352000, -28187533126989250560, 148431001613727006720,
      -406926826363660861440, 530691689101178142720, 60592462360100536320,
      -1319756456476221603840, 1977144683994095616000, -1041030379107873423360,
      -582193309194693181440, 1310121637497785548800, -946981037495219650560,
      363102856811265392640, -73427076103085752320, 6125506307366584320], Form.cols
      (LoopB.Passage.grow System4.K K (digit16 map4)) (System4.tab.x718.full System4.K N
      System4.tab)), ([0, 0, 0, 0, 0, 21364070547456000, -2314144252772352000,
      28187533126989250560, -148431001613727006720, 406926826363660861440,
      -530691689101178142720, -60592462360100536320, 1319756456476221603840,
      -1977144683994095616000, 1041030379107873423360, 582193309194693181440,
      -1310121637497785548800, 946981037495219650560, -363102856811265392640,
      73427076103085752320, -6125506307366584320], Form.cols (LoopB.Passage.grow System6.K K
      (digit16 map6)) (System6.tab.x774.full System6.K N System6.tab))])
    93 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion8.vanishes_cols (System8.d93_vanishes hh8)
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        List.forall_mem_cons.2 ⟨portion6.vanishes_cols System6.x774_vanishes
            (by decide +kernel),
          fun _ h => absurd h List.not_mem_nil⟩⟩⟩)

theorem form_derived102 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 102) :=
  Bits.of_cmb (B := 10) (D := 4) (M := 223)
    (l := [429, 430, 431, 1251, 1517, 2550, 3366, 3734, 3775, 4129])
    (c := [([0, -8, 8], Form.cols (LoopB.Passage.grow System.K K (digit16 map1))
      (System.tab.d102.full System.K N System.tab)), ([-3], Form.cols (LoopB.Passage.grow
      System4.K K (digit16 map4)) (System4.tab.x718.full System4.K N System4.tab))])
    102 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d102_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem form_derived104 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 104) :=
  Bits.of_cmb (B := 11) (D := 4) (M := 223)
    (l := [429, 432, 434, 1251, 1517, 2550, 3366, 3734, 3775, 4131])
    (c := [([0, -8, 8], Form.cols (LoopB.Passage.grow System.K K (digit16 map1))
      (System.tab.d104.full System.K N System.tab)), ([-5, 2], Form.cols (LoopB.Passage.grow
      System4.K K (digit16 map4)) (System4.tab.x718.full System4.K N System4.tab))])
    104 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d104_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem form_derived110 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.shiftLeft 1 110) :=
  Bits.of_cmb (B := 8) (D := 3) (M := 223)
    (l := [463, 464, 1251, 1517, 2550, 3366, 3734, 3775, 4137])
    (c := [([1], Form.cols (LoopB.Passage.grow System.K K (digit16 map1)) (System.tab.d110.full
      System.K N System.tab)), ([-1], Form.cols (LoopB.Passage.grow System4.K K (digit16
      map4)) (System4.tab.x718.full System4.K N System4.tab))])
    110 (by decide +kernel)
    (List.forall_mem_cons.2 ⟨portion1.vanishes_cols System.d110_vanishes
        (by decide +kernel),
      List.forall_mem_cons.2 ⟨portion4.vanishes_cols System4.x718_vanishes
          (by decide +kernel),
        fun _ h => absurd h List.not_mem_nil⟩⟩)

theorem formD0 (hh8 : headsBad QED.FourLoop.LoopC.NumC.System8.heads ⊆ bad) :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 53) (Nat.shiftLeft 1 60)) (Nat.lor
        (Nat.shiftLeft 1 71) (Nat.shiftLeft 1 72))) (Nat.lor (Nat.lor (Nat.shiftLeft 1 93)
        (Nat.shiftLeft 1 102)) (Nat.lor (Nat.shiftLeft 1 104) (Nat.shiftLeft 1 110)))) :=
  ((((form_derived53 hh8)).or
    ((form_derived60 hh8))).or
    (((form_derived71 hh8)).or
    ((form_derived72 hh8)))).or
    ((((form_derived93 hh8)).or
    ((form_derived102 hh8))).or
    (((form_derived104 hh8)).or
    ((form_derived110 hh8))))

end QED.FourLoop.LoopC.NumC.Solution
