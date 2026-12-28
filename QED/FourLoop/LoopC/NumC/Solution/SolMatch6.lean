/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System.Vanish6
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion1
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 6

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System.Vanish6` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match6_0`
number_text match6_0_bits "
2f0002000010821400000200004000000001400000001400800200000200000000000000000000200000300200004000
00000000000020a1400000000721e0702000000100108001000080000000000000000002800600210004000000000000
00000000000100000000001001802010000000000200000000000000200000000000000000000000080020000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match6_0 : List (ℕ × Form) :=
  [(41, System.tab.r3033.full System.K N System.tab), (55, System.tab.r2764.full System.K N
  System.tab), (153, System.tab.r2519.full System.K N System.tab), (213, System.tab.r3219.full
  System.K N System.tab), (256, System.tab.r2863.full System.K N System.tab), (265,
  System.tab.r2554.full System.K N System.tab), (275, System.tab.r2865.full System.K N
  System.tab), (276, System.tab.r2514.full System.K N System.tab), (288, System.tab.r2817.full
  System.K N System.tab), (332, System.tab.r2826.full System.K N System.tab), (430,
  System.tab.r2586.full System.K N System.tab), (444, System.tab.r2686.full System.K N
  System.tab), (449, System.tab.r2541.full System.K N System.tab), (461, System.tab.r2769.full
  System.K N System.tab), (462, System.tab.r2768.full System.K N System.tab), (475,
  System.tab.r2734.full System.K N System.tab), (477, System.tab.r2763.full System.K N
  System.tab), (555, System.tab.r2507.full System.K N System.tab), (572, System.tab.r2606.full
  System.K N System.tab), (587, System.tab.r3223.full System.K N System.tab), (592,
  System.tab.r3111.full System.K N System.tab), (604, System.tab.r3015.full System.K N
  System.tab), (633, System.tab.r2503.full System.K N System.tab), (640, System.tab.r2601.full
  System.K N System.tab), (641, System.tab.r2597.full System.K N System.tab), (642,
  System.tab.r2593.full System.K N System.tab), (649, System.tab.r2759.full System.K N
  System.tab), (650, System.tab.r2753.full System.K N System.tab), (651, System.tab.r2756.full
  System.K N System.tab), (652, System.tab.r2750.full System.K N System.tab), (657,
  System.tab.r2511.full System.K N System.tab), (660, System.tab.r2767.full System.K N
  System.tab), (661, System.tab.r2766.full System.K N System.tab), (662, System.tab.r2825.full
  System.K N System.tab), (698, System.tab.r2571.full System.K N System.tab), (700,
  System.tab.r2567.full System.K N System.tab), (705, System.tab.r2708.full System.K N
  System.tab), (707, System.tab.r2732.full System.K N System.tab), (713, System.tab.r2693.full
  System.K N System.tab), (778, System.tab.r3022.full System.K N System.tab), (797,
  System.tab.r2923.full System.K N System.tab), (808, System.tab.r3029.full System.K N
  System.tab), (809, System.tab.r3020.full System.K N System.tab), (833, System.tab.r2728.full
  System.K N System.tab), (917, System.tab.r2824.full System.K N System.tab), (941,
  System.tab.r2501.full System.K N System.tab), (955, System.tab.r2569.full System.K N
  System.tab), (966, System.tab.r2719.full System.K N System.tab), (968, System.tab.r2685.full
  System.K N System.tab), (1002, System.tab.r2547.full System.K N System.tab), (1004,
  System.tab.r2555.full System.K N System.tab), (1042, System.tab.r2982.full System.K N
  System.tab), (1061, System.tab.r3053.full System.K N System.tab), (1086, System.tab.r2981.full
  System.K N System.tab), (1088, System.tab.r3150.full System.K N System.tab), (1093,
  System.tab.r2993.full System.K N System.tab), (1099, System.tab.r2942.full System.K N
  System.tab), (1104, System.tab.r2932.full System.K N System.tab), (1125, System.tab.r2499.full
  System.K N System.tab), (1140, System.tab.r2754.full System.K N System.tab), (1141,
  System.tab.r2758.full System.K N System.tab), (1142, System.tab.r2747.full System.K N
  System.tab), (1143, System.tab.r2752.full System.K N System.tab), (1145, System.tab.r2748.full
  System.K N System.tab)]

theorem match6_0_ok : (Nat.beq (bitsOf match6_0) match6_0_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match6_0) = true := by
  decide +kernel

theorem match6_0_vanish : RowsVanish bad System.value match6_0 :=
  ⟨System.r3033_vanishes, System.r2764_vanishes, System.r2519_vanishes, System.r3219_vanishes,
  System.r2863_vanishes, System.r2554_vanishes, System.r2865_vanishes, System.r2514_vanishes,
  System.r2817_vanishes, System.r2826_vanishes, System.r2586_vanishes, System.r2686_vanishes,
  System.r2541_vanishes, System.r2769_vanishes, System.r2768_vanishes, System.r2734_vanishes,
  System.r2763_vanishes, System.r2507_vanishes, System.r2606_vanishes, System.r3223_vanishes,
  System.r3111_vanishes, System.r3015_vanishes, System.r2503_vanishes, System.r2601_vanishes,
  System.r2597_vanishes, System.r2593_vanishes, System.r2759_vanishes, System.r2753_vanishes,
  System.r2756_vanishes, System.r2750_vanishes, System.r2511_vanishes, System.r2767_vanishes,
  System.r2766_vanishes, System.r2825_vanishes, System.r2571_vanishes, System.r2567_vanishes,
  System.r2708_vanishes, System.r2732_vanishes, System.r2693_vanishes, System.r3022_vanishes,
  System.r2923_vanishes, System.r3029_vanishes, System.r3020_vanishes, System.r2728_vanishes,
  System.r2824_vanishes, System.r2501_vanishes, System.r2569_vanishes, System.r2719_vanishes,
  System.r2685_vanishes, System.r2547_vanishes, System.r2555_vanishes, System.r2982_vanishes,
  System.r3053_vanishes, System.r2981_vanishes, System.r3150_vanishes, System.r2993_vanishes,
  System.r2942_vanishes, System.r2932_vanishes, System.r2499_vanishes, System.r2754_vanishes,
  System.r2758_vanishes, System.r2747_vanishes, System.r2752_vanishes, System.r2748_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match6_1`
number_text match6_1_bits "
80000c08001720000000001040800000000000800000100200000008900048000000200000000004000000000b000200
00000400000801000002c00080000d2000001d0224000043801080000000400020000001100000800200000000000c00
083000000300000800000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match6_1 : List (ℕ × Form) :=
  [(1167, System.tab.r3155.full System.K N System.tab), (1188, System.tab.r2855.full System.K N
  System.tab), (1189, System.tab.r2854.full System.K N System.tab), (1216, System.tab.r2731.full
  System.K N System.tab), (1217, System.tab.r2730.full System.K N System.tab), (1223,
  System.tab.r2959.full System.K N System.tab), (1238, System.tab.r2929.full System.K N
  System.tab), (1239, System.tab.r2928.full System.K N System.tab), (1285, System.tab.r3178.full
  System.K N System.tab), (1299, System.tab.r3021.full System.K N System.tab), (1320,
  System.tab.r3077.full System.K N System.tab), (1324, System.tab.r3048.full System.K N
  System.tab), (1353, System.tab.r3007.full System.K N System.tab), (1370, System.tab.r2933.full
  System.K N System.tab), (1403, System.tab.r2609.full System.K N System.tab), (1408,
  System.tab.r2633.full System.K N System.tab), (1419, System.tab.r2741.full System.K N
  System.tab), (1420, System.tab.r2755.full System.K N System.tab), (1421, System.tab.r2743.full
  System.K N System.tab), (1426, System.tab.r2991.full System.K N System.tab), (1446,
  System.tab.r2846.full System.K N System.tab), (1449, System.tab.r2845.full System.K N
  System.tab), (1453, System.tab.r2549.full System.K N System.tab), (1460, System.tab.r2736.full
  System.K N System.tab), (1462, System.tab.r2749.full System.K N System.tab), (1463,
  System.tab.r2744.full System.K N System.tab), (1464, System.tab.r2735.full System.K N
  System.tab), (1489, System.tab.r3092.full System.K N System.tab), (1492, System.tab.r3087.full
  System.K N System.tab), (1494, System.tab.r3153.full System.K N System.tab), (1495,
  System.tab.r3152.full System.K N System.tab), (1515, System.tab.r3037.full System.K N
  System.tab), (1530, System.tab.r2847.full System.K N System.tab), (1531, System.tab.r2843.full
  System.K N System.tab), (1533, System.tab.r2840.full System.K N System.tab), (1556,
  System.tab.r2717.full System.K N System.tab), (1567, System.tab.r2881.full System.K N
  System.tab), (1590, System.tab.r3118.full System.K N System.tab), (1621, System.tab.r2540.full
  System.K N System.tab), (1636, System.tab.r3123.full System.K N System.tab), (1637,
  System.tab.r3122.full System.K N System.tab), (1639, System.tab.r2513.full System.K N
  System.tab), (1678, System.tab.r2548.full System.K N System.tab), (1721, System.tab.r3016.full
  System.K N System.tab), (1751, System.tab.r2835.full System.K N System.tab), (1754,
  System.tab.r2821.full System.K N System.tab), (1768, System.tab.r2714.full System.K N
  System.tab), (1771, System.tab.r2694.full System.K N System.tab), (1775, System.tab.r2683.full
  System.K N System.tab), (1805, System.tab.r3145.full System.K N System.tab), (1816,
  System.tab.r3146.full System.K N System.tab), (1843, System.tab.r2842.full System.K N
  System.tab), (1891, System.tab.r2559.full System.K N System.tab), (1898, System.tab.r2500.full
  System.K N System.tab), (1904, System.tab.r3091.full System.K N System.tab), (1945,
  System.tab.r2534.full System.K N System.tab), (1948, System.tab.r2823.full System.K N
  System.tab), (1949, System.tab.r2822.full System.K N System.tab), (1950, System.tab.r2496.full
  System.K N System.tab), (1952, System.tab.r2816.full System.K N System.tab), (1967,
  System.tab.r3158.full System.K N System.tab), (1974, System.tab.r2712.full System.K N
  System.tab), (1975, System.tab.r2709.full System.K N System.tab), (1995, System.tab.r3102.full
  System.K N System.tab)]

theorem match6_1_ok : (Nat.beq (bitsOf match6_1) match6_1_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match6_1) = true := by
  decide +kernel

theorem match6_1_vanish : RowsVanish bad System.value match6_1 :=
  ⟨System.r3155_vanishes, System.r2855_vanishes, System.r2854_vanishes, System.r2731_vanishes,
  System.r2730_vanishes, System.r2959_vanishes, System.r2929_vanishes, System.r2928_vanishes,
  System.r3178_vanishes, System.r3021_vanishes, System.r3077_vanishes, System.r3048_vanishes,
  System.r3007_vanishes, System.r2933_vanishes, System.r2609_vanishes, System.r2633_vanishes,
  System.r2741_vanishes, System.r2755_vanishes, System.r2743_vanishes, System.r2991_vanishes,
  System.r2846_vanishes, System.r2845_vanishes, System.r2549_vanishes, System.r2736_vanishes,
  System.r2749_vanishes, System.r2744_vanishes, System.r2735_vanishes, System.r3092_vanishes,
  System.r3087_vanishes, System.r3153_vanishes, System.r3152_vanishes, System.r3037_vanishes,
  System.r2847_vanishes, System.r2843_vanishes, System.r2840_vanishes, System.r2717_vanishes,
  System.r2881_vanishes, System.r3118_vanishes, System.r2540_vanishes, System.r3123_vanishes,
  System.r3122_vanishes, System.r2513_vanishes, System.r2548_vanishes, System.r3016_vanishes,
  System.r2835_vanishes, System.r2821_vanishes, System.r2714_vanishes, System.r2694_vanishes,
  System.r2683_vanishes, System.r3145_vanishes, System.r3146_vanishes, System.r2842_vanishes,
  System.r2559_vanishes, System.r2500_vanishes, System.r3091_vanishes, System.r2534_vanishes,
  System.r2823_vanishes, System.r2822_vanishes, System.r2496_vanishes, System.r2816_vanishes,
  System.r3158_vanishes, System.r2712_vanishes, System.r2709_vanishes, System.r3102_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match6_2`
number_text match6_2_bits "
2800000080000000000000000000c8000000004004000000000040000000000000000000000006000001ac0000020040
00000419400000000000006290000004000000080000000000000000000061080000000004e000030212618000008850
0000024000008800200000631e0000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match6_2 : List (ℕ × Form) :=
  [(2005, System.tab.r2960.full System.K N System.tab), (2006, System.tab.r2978.full System.K N
  System.tab), (2007, System.tab.r2975.full System.K N System.tab), (2008, System.tab.r2494.full
  System.K N System.tab), (2012, System.tab.r2977.full System.K N System.tab), (2013,
  System.tab.r2974.full System.K N System.tab), (2017, System.tab.r2568.full System.K N
  System.tab), (2018, System.tab.r3100.full System.K N System.tab), (2041, System.tab.r3180.full
  System.K N System.tab), (2055, System.tab.r2583.full System.K N System.tab), (2059,
  System.tab.r2789.full System.K N System.tab), (2082, System.tab.r2729.full System.K N
  System.tab), (2085, System.tab.r2680.full System.K N System.tab), (2112, System.tab.r2575.full
  System.K N System.tab), (2114, System.tab.r2582.full System.K N System.tab), (2119,
  System.tab.r3179.full System.K N System.tab), (2123, System.tab.r2533.full System.K N
  System.tab), (2147, System.tab.r2715.full System.K N System.tab), (2148, System.tab.r2700.full
  System.K N System.tab), (2153, System.tab.r2530.full System.K N System.tab), (2154,
  System.tab.r2536.full System.K N System.tab), (2157, System.tab.r2544.full System.K N
  System.tab), (2160, System.tab.r2528.full System.K N System.tab), (2165, System.tab.r3096.full
  System.K N System.tab), (2172, System.tab.r2701.full System.K N System.tab), (2173,
  System.tab.r2698.full System.K N System.tab), (2193, System.tab.r2682.full System.K N
  System.tab), (2194, System.tab.r2676.full System.K N System.tab), (2195, System.tab.r2674.full
  System.K N System.tab), (2198, System.tab.r2672.full System.K N System.tab), (2239,
  System.tab.r3116.full System.K N System.tab), (2244, System.tab.r3067.full System.K N
  System.tab), (2249, System.tab.r2793.full System.K N System.tab), (2250, System.tab.r2538.full
  System.K N System.tab), (2335, System.tab.r3117.full System.K N System.tab), (2366,
  System.tab.r2689.full System.K N System.tab), (2392, System.tab.r2539.full System.K N
  System.tab), (2395, System.tab.r2692.full System.K N System.tab), (2397, System.tab.r2705.full
  System.K N System.tab), (2401, System.tab.r2681.full System.K N System.tab), (2402,
  System.tab.r2675.full System.K N System.tab), (2458, System.tab.r2796.full System.K N
  System.tab), (2460, System.tab.r2788.full System.K N System.tab), (2463, System.tab.r2529.full
  System.K N System.tab), (2464, System.tab.r2546.full System.K N System.tab), (2470,
  System.tab.r2834.full System.K N System.tab), (2498, System.tab.r2795.full System.K N
  System.tab), (2509, System.tab.r2837.full System.K N System.tab), (2534, System.tab.r2798.full
  System.K N System.tab), (2535, System.tab.r2782.full System.K N System.tab), (2537,
  System.tab.r2781.full System.K N System.tab), (2539, System.tab.r2820.full System.K N
  System.tab), (2540, System.tab.r2818.full System.K N System.tab), (2565, System.tab.r2778.full
  System.K N System.tab), (2566, System.tab.r2783.full System.K N System.tab), (2666,
  System.tab.r3062.full System.K N System.tab), (2710, System.tab.r2819.full System.K N
  System.tab), (2722, System.tab.r2979.full System.K N System.tab), (2759, System.tab.r2707.full
  System.K N System.tab), (2762, System.tab.r2687.full System.K N System.tab), (2763,
  System.tab.r2684.full System.K N System.tab), (2843, System.tab.r2963.full System.K N
  System.tab), (2871, System.tab.r2721.full System.K N System.tab), (2873, System.tab.r2710.full
  System.K N System.tab)]

theorem match6_2_ok : (Nat.beq (bitsOf match6_2) match6_2_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match6_2) = true := by
  decide +kernel

theorem match6_2_vanish : RowsVanish bad System.value match6_2 :=
  ⟨System.r2960_vanishes, System.r2978_vanishes, System.r2975_vanishes, System.r2494_vanishes,
  System.r2977_vanishes, System.r2974_vanishes, System.r2568_vanishes, System.r3100_vanishes,
  System.r3180_vanishes, System.r2583_vanishes, System.r2789_vanishes, System.r2729_vanishes,
  System.r2680_vanishes, System.r2575_vanishes, System.r2582_vanishes, System.r3179_vanishes,
  System.r2533_vanishes, System.r2715_vanishes, System.r2700_vanishes, System.r2530_vanishes,
  System.r2536_vanishes, System.r2544_vanishes, System.r2528_vanishes, System.r3096_vanishes,
  System.r2701_vanishes, System.r2698_vanishes, System.r2682_vanishes, System.r2676_vanishes,
  System.r2674_vanishes, System.r2672_vanishes, System.r3116_vanishes, System.r3067_vanishes,
  System.r2793_vanishes, System.r2538_vanishes, System.r3117_vanishes, System.r2689_vanishes,
  System.r2539_vanishes, System.r2692_vanishes, System.r2705_vanishes, System.r2681_vanishes,
  System.r2675_vanishes, System.r2796_vanishes, System.r2788_vanishes, System.r2529_vanishes,
  System.r2546_vanishes, System.r2834_vanishes, System.r2795_vanishes, System.r2837_vanishes,
  System.r2798_vanishes, System.r2782_vanishes, System.r2781_vanishes, System.r2820_vanishes,
  System.r2818_vanishes, System.r2778_vanishes, System.r2783_vanishes, System.r3062_vanishes,
  System.r2819_vanishes, System.r2979_vanishes, System.r2707_vanishes, System.r2687_vanishes,
  System.r2684_vanishes, System.r2963_vanishes, System.r2721_vanishes, System.r2710_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match6_3`
number_text match6_3_bits "
1ffc6000000100000000000000000c1000006100001000000c8200400000800000000000000000000800060000000000
000000031010c000040400500000000102000000702a4000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match6_3 : List (ℕ × Form) :=
  [(2874, System.tab.r2690.full System.K N System.tab), (2877, System.tab.r2711.full System.K N
  System.tab), (2879, System.tab.r2696.full System.K N System.tab), (2881, System.tab.r2679.full
  System.K N System.tab), (2888, System.tab.r2726.full System.K N System.tab), (2889,
  System.tab.r2724.full System.K N System.tab), (2890, System.tab.r2785.full System.K N
  System.tab), (2917, System.tab.r2836.full System.K N System.tab), (2924, System.tab.r3089.full
  System.K N System.tab), (2960, System.tab.r2791.full System.K N System.tab), (2962,
  System.tab.r2779.full System.K N System.tab), (2974, System.tab.r2772.full System.K N
  System.tab), (2982, System.tab.r2716.full System.K N System.tab), (3002, System.tab.r2777.full
  System.K N System.tab), (3003, System.tab.r2787.full System.K N System.tab), (3008,
  System.tab.r2773.full System.K N System.tab), (3016, System.tab.r2774.full System.K N
  System.tab), (3020, System.tab.r2718.full System.K N System.tab), (3021, System.tab.r2727.full
  System.K N System.tab), (3093, System.tab.r2695.full System.K N System.tab), (3094,
  System.tab.r2691.full System.K N System.tab), (3111, System.tab.r2792.full System.K N
  System.tab), (3195, System.tab.r2706.full System.K N System.tab), (3218, System.tab.r2678.full
  System.K N System.tab), (3229, System.tab.r2770.full System.K N System.tab), (3235,
  System.tab.r2673.full System.K N System.tab), (3238, System.tab.r3036.full System.K N
  System.tab), (3239, System.tab.r3034.full System.K N System.tab), (3264, System.tab.r2699.full
  System.K N System.tab), (3284, System.tab.r2771.full System.K N System.tab), (3289,
  System.tab.r2697.full System.K N System.tab), (3290, System.tab.r2794.full System.K N
  System.tab), (3312, System.tab.r2671.full System.K N System.tab), (3318, System.tab.r2677.full
  System.K N System.tab), (3319, System.tab.r2720.full System.K N System.tab), (3388,
  System.tab.r2688.full System.K N System.tab), (3417, System.tab.r2502.full System.K N
  System.tab), (3418, System.tab.r2742.full System.K N System.tab), (3422, System.tab.r2757.full
  System.K N System.tab), (3423, System.tab.r2765.full System.K N System.tab), (3424,
  System.tab.r2858.full System.K N System.tab), (3425, System.tab.r2859.full System.K N
  System.tab), (3426, System.tab.r2860.full System.K N System.tab), (3427, System.tab.r2861.full
  System.K N System.tab), (3428, System.tab.r2866.full System.K N System.tab), (3429,
  System.tab.r2867.full System.K N System.tab), (3430, System.tab.r2868.full System.K N
  System.tab), (3431, System.tab.r2870.full System.K N System.tab), (3432, System.tab.r2871.full
  System.K N System.tab)]

theorem match6_3_ok : (Nat.beq (bitsOf match6_3) match6_3_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match6_3) = true := by
  decide +kernel

theorem match6_3_vanish : RowsVanish bad System.value match6_3 :=
  ⟨System.r2690_vanishes, System.r2711_vanishes, System.r2696_vanishes, System.r2679_vanishes,
  System.r2726_vanishes, System.r2724_vanishes, System.r2785_vanishes, System.r2836_vanishes,
  System.r3089_vanishes, System.r2791_vanishes, System.r2779_vanishes, System.r2772_vanishes,
  System.r2716_vanishes, System.r2777_vanishes, System.r2787_vanishes, System.r2773_vanishes,
  System.r2774_vanishes, System.r2718_vanishes, System.r2727_vanishes, System.r2695_vanishes,
  System.r2691_vanishes, System.r2792_vanishes, System.r2706_vanishes, System.r2678_vanishes,
  System.r2770_vanishes, System.r2673_vanishes, System.r3036_vanishes, System.r3034_vanishes,
  System.r2699_vanishes, System.r2771_vanishes, System.r2697_vanishes, System.r2794_vanishes,
  System.r2671_vanishes, System.r2677_vanishes, System.r2720_vanishes, System.r2688_vanishes,
  System.r2502_vanishes, System.r2742_vanishes, System.r2757_vanishes, System.r2765_vanishes,
  System.r2858_vanishes, System.r2859_vanishes, System.r2860_vanishes, System.r2861_vanishes,
  System.r2866_vanishes, System.r2867_vanishes, System.r2868_vanishes, System.r2870_vanishes,
  System.r2871_vanishes, trivial⟩

theorem match6 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match6_0_bits match6_1_bits) (Nat.lor match6_2_bits match6_3_bits)) :=
  (((Bits.of_portion portion1 _ match6_0_ok (match6_0_vanish))).or
    ((Bits.of_portion portion1 _ match6_1_ok (match6_1_vanish)))).or
    (((Bits.of_portion portion1 _ match6_2_ok (match6_2_vanish))).or
    ((Bits.of_portion portion1 _ match6_3_ok (match6_3_vanish))))

end QED.FourLoop.LoopC.NumC.Solution
