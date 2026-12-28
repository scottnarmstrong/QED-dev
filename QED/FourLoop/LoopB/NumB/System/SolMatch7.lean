/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Vanish7
public import QED.FourLoop.LoopB.NumB.System.SolData
public import QED.FourLoop.LoopB.RenumberText
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 7

The stored forms are those of the certificates of the file `Vanish7` in the new order of the
columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match7_0`
number_text match7_0_bits "
801000080000000800000000010002004001200400000001800000008004060011080400100000000000000000100020
081000010000040000000000200400000060000000800008011000000060000000000020000000000800000000000000
000000460204000000000000000000000000000000000000000000001000000000970000000000010000000000200008
2000000000000000004002000400002000410000b800000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match7_0 : List (ℕ × Form) :=
  [(23, tab.r2737.full K N tab), (24, tab.r2691.full K N tab), (25, tab.r2830.full K N tab), (27,
  tab.r2848.full K N tab), (44, tab.r2722.full K N tab), (50, tab.r2688.full K N tab), (65,
  tab.r2784.full K N tab), (86, tab.r2843.full K N tab), (101, tab.r2692.full K N tab), (114,
  tab.r2705.full K N tab), (185, tab.r2649.full K N tab), (191, tab.r2880.full K N tab), (209,
  tab.r2757.full K N tab), (252, tab.r2868.full K N tab), (300, tab.r2836.full K N tab), (301,
  tab.r2839.full K N tab), (302, tab.r2603.full K N tab), (304, tab.r2599.full K N tab), (307,
  tab.r2770.full K N tab), (344, tab.r2648.full K N tab), (526, tab.r2842.full K N tab), (533,
  tab.r2881.full K N tab), (541, tab.r2694.full K N tab), (542, tab.r2866.full K N tab), (546,
  tab.r2734.full K N tab), (631, tab.r2650.full K N tab), (673, tab.r2647.full K N tab), (721,
  tab.r2835.full K N tab), (722, tab.r2673.full K N tab), (752, tab.r2698.full K N tab), (756,
  tab.r2696.full K N tab), (767, tab.r2682.full K N tab), (787, tab.r2879.full K N tab), (817,
  tab.r2752.full K N tab), (818, tab.r2750.full K N tab), (846, tab.r2655.full K N tab), (857,
  tab.r2871.full K N tab), (902, tab.r2778.full K N tab), (924, tab.r2838.full K N tab), (944,
  tab.r2745.full K N tab), (951, tab.r2862.full K N tab), (961, tab.r2756.full K N tab), (976,
  tab.r2877.full K N tab), (1048, tab.r2683.full K N tab), (1062, tab.r2840.full K N tab), (1071,
  tab.r2614.full K N tab), (1076, tab.r2815.full K N tab), (1080, tab.r2719.full K N tab), (1093,
  tab.r2746.full K N tab), (1094, tab.r2744.full K N tab), (1102, tab.r2728.full K N tab), (1115,
  tab.r2727.full K N tab), (1147, tab.r2870.full K N tab), (1148, tab.r2646.full K N tab), (1182,
  tab.r2841.full K N tab), (1193, tab.r2642.full K N tab), (1196, tab.r2641.full K N tab), (1210,
  tab.r2832.full K N tab), (1221, tab.r2724.full K N tab), (1236, tab.r2829.full K N tab), (1279,
  tab.r2643.full K N tab), (1311, tab.r2861.full K N tab), (1328, tab.r2869.full K N tab), (1339,
  tab.r2754.full K N tab)]

theorem match7_0_ok : (Nat.beq (bitsOf match7_0) match7_0_bits &&
    matchAll (renum K solPerm) (sol.f) match7_0) = true := by
  decide +kernel

theorem match7_0_vanish : RowsVanish bad value match7_0 :=
  ⟨r2737_vanishes, r2691_vanishes, r2830_vanishes, r2848_vanishes, r2722_vanishes, r2688_vanishes,
  r2784_vanishes, r2843_vanishes, r2692_vanishes, r2705_vanishes, r2649_vanishes, r2880_vanishes,
  r2757_vanishes, r2868_vanishes, r2836_vanishes, r2839_vanishes, r2603_vanishes, r2599_vanishes,
  r2770_vanishes, r2648_vanishes, r2842_vanishes, r2881_vanishes, r2694_vanishes, r2866_vanishes,
  r2734_vanishes, r2650_vanishes, r2647_vanishes, r2835_vanishes, r2673_vanishes, r2698_vanishes,
  r2696_vanishes, r2682_vanishes, r2879_vanishes, r2752_vanishes, r2750_vanishes, r2655_vanishes,
  r2871_vanishes, r2778_vanishes, r2838_vanishes, r2745_vanishes, r2862_vanishes, r2756_vanishes,
  r2877_vanishes, r2683_vanishes, r2840_vanishes, r2614_vanishes, r2815_vanishes, r2719_vanishes,
  r2746_vanishes, r2744_vanishes, r2728_vanishes, r2727_vanishes, r2870_vanishes, r2646_vanishes,
  r2841_vanishes, r2642_vanishes, r2641_vanishes, r2832_vanishes, r2724_vanishes, r2829_vanishes,
  r2643_vanishes, r2861_vanishes, r2869_vanishes, r2754_vanishes, trivial⟩

-- the numbers of the certificates in the list `match7_1`
number_text match7_1_bits "
100138000080000200000004108000005000001188008080800000000010000000044540500200060064004401000000
00000000000180080100000000808000000000001000014c0000080002c0018000000804200000000000000c00000000
001000414000000000001000002000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match7_1 : List (ℕ × Form) :=
  [(1345, tab.r2739.full K N tab), (1368, tab.r2886.full K N tab), (1418, tab.r2672.full K N tab),
  (1420, tab.r2671.full K N tab), (1426, tab.r2639.full K N tab), (1440, tab.r2695.full K N tab),
  (1486, tab.r2680.full K N tab), (1487, tab.r2681.full K N tab), (1545, tab.r2651.full K N tab),
  (1550, tab.r2716.full K N tab), (1559, tab.r2720.full K N tab), (1587, tab.r2850.full K N tab),
  (1588, tab.r2723.full K N tab), (1602, tab.r2726.full K N tab), (1603, tab.r2748.full K N tab),
  (1605, tab.r2742.full K N tab), (1623, tab.r2666.full K N tab), (1646, tab.r2755.full K N tab),
  (1647, tab.r2751.full K N tab), (1650, tab.r2753.full K N tab), (1652, tab.r2738.full K N tab),
  (1672, tab.r2887.full K N tab), (1723, tab.r2708.full K N tab), (1731, tab.r2743.full K N tab),
  (1764, tab.r2725.full K N tab), (1775, tab.r2831.full K N tab), (1787, tab.r2775.full K N tab),
  (1788, tab.r2774.full K N tab), (1860, tab.r2710.full K N tab), (1870, tab.r2711.full K N tab),
  (1874, tab.r2679.full K N tab), (1886, tab.r2678.full K N tab), (1889, tab.r2635.full K N tab),
  (1890, tab.r2659.full K N tab), (1901, tab.r2766.full K N tab), (1902, tab.r2767.full K N tab),
  (1917, tab.r2627.full K N tab), (1928, tab.r2781.full K N tab), (1930, tab.r2834.full K N tab),
  (1938, tab.r2721.full K N tab), (1940, tab.r2740.full K N tab), (1942, tab.r2736.full K N tab),
  (1946, tab.r2718.full K N tab), (1950, tab.r2687.full K N tab), (1984, tab.r2814.full K N tab),
  (2027, tab.r2796.full K N tab), (2035, tab.r2797.full K N tab), (2043, tab.r2826.full K N tab),
  (2055, tab.r2638.full K N tab), (2059, tab.r2773.full K N tab), (2060, tab.r2777.full K N tab),
  (2064, tab.r2837.full K N tab), (2088, tab.r2715.full K N tab), (2090, tab.r2713.full K N tab),
  (2115, tab.r2573.full K N tab), (2120, tab.r2586.full K N tab), (2126, tab.r2762.full K N tab),
  (2157, tab.r2747.full K N tab), (2179, tab.r2803.full K N tab), (2199, tab.r2811.full K N tab),
  (2200, tab.r2772.full K N tab), (2201, tab.r2771.full K N tab), (2204, tab.r2822.full K N tab),
  (2216, tab.r2769.full K N tab)]

theorem match7_1_ok : (Nat.beq (bitsOf match7_1) match7_1_bits &&
    matchAll (renum K solPerm) (sol.f) match7_1) = true := by
  decide +kernel

theorem match7_1_vanish : RowsVanish bad value match7_1 :=
  ⟨r2739_vanishes, r2886_vanishes, r2672_vanishes, r2671_vanishes, r2639_vanishes, r2695_vanishes,
  r2680_vanishes, r2681_vanishes, r2651_vanishes, r2716_vanishes, r2720_vanishes, r2850_vanishes,
  r2723_vanishes, r2726_vanishes, r2748_vanishes, r2742_vanishes, r2666_vanishes, r2755_vanishes,
  r2751_vanishes, r2753_vanishes, r2738_vanishes, r2887_vanishes, r2708_vanishes, r2743_vanishes,
  r2725_vanishes, r2831_vanishes, r2775_vanishes, r2774_vanishes, r2710_vanishes, r2711_vanishes,
  r2679_vanishes, r2678_vanishes, r2635_vanishes, r2659_vanishes, r2766_vanishes, r2767_vanishes,
  r2627_vanishes, r2781_vanishes, r2834_vanishes, r2721_vanishes, r2740_vanishes, r2736_vanishes,
  r2718_vanishes, r2687_vanishes, r2814_vanishes, r2796_vanishes, r2797_vanishes, r2826_vanishes,
  r2638_vanishes, r2773_vanishes, r2777_vanishes, r2837_vanishes, r2715_vanishes, r2713_vanishes,
  r2573_vanishes, r2586_vanishes, r2762_vanishes, r2747_vanishes, r2803_vanishes, r2811_vanishes,
  r2772_vanishes, r2771_vanishes, r2822_vanishes, r2769_vanishes, trivial⟩

-- the numbers of the certificates in the list `match7_2`
number_text match7_2_bits "
46406b380002c8010000008038000220400300d420400042e300d7140000000000720960000200004040000000018012
0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match7_2 : List (ℕ × Form) :=
  [(2218, tab.r2764.full K N tab), (2219, tab.r2761.full K N tab), (2225, tab.r2789.full K N tab),
  (2228, tab.r2782.full K N tab), (2239, tab.r2707.full K N tab), (2240, tab.r2765.full K N tab),
  (2278, tab.r2637.full K N tab), (2286, tab.r2584.full K N tab), (2305, tab.r2597.full K N tab),
  (2325, tab.r2590.full K N tab), (2326, tab.r2591.full K N tab), (2328, tab.r2693.full K N tab),
  (2331, tab.r2589.full K N tab), (2337, tab.r2616.full K N tab), (2340, tab.r2813.full K N tab),
  (2341, tab.r2807.full K N tab), (2342, tab.r2633.full K N tab), (2386, tab.r2741.full K N tab),
  (2388, tab.r2674.full K N tab), (2392, tab.r2626.full K N tab), (2393, tab.r2676.full K N tab),
  (2394, tab.r2625.full K N tab), (2396, tab.r2609.full K N tab), (2398, tab.r2828.full K N tab),
  (2399, tab.r2827.full K N tab), (2408, tab.r2858.full K N tab), (2409, tab.r2857.full K N tab),
  (2413, tab.r2668.full K N tab), (2414, tab.r2677.full K N tab), (2415, tab.r2654.full K N tab),
  (2417, tab.r2801.full K N tab), (2422, tab.r2585.full K N tab), (2438, tab.r2825.full K N tab),
  (2445, tab.r2658.full K N tab), (2450, tab.r2795.full K N tab), (2452, tab.r2819.full K N tab),
  (2454, tab.r2644.full K N tab), (2455, tab.r2824.full K N tab), (2464, tab.r2623.full K N tab),
  (2465, tab.r2793.full K N tab), (2478, tab.r2613.full K N tab), (2485, tab.r2856.full K N tab),
  (2489, tab.r2794.full K N tab), (2507, tab.r2812.full K N tab), (2508, tab.r2657.full K N tab),
  (2509, tab.r2818.full K N tab), (2519, tab.r2833.full K N tab), (2544, tab.r2640.full K N tab),
  (2555, tab.r2575.full K N tab), (2558, tab.r2634.full K N tab), (2559, tab.r2611.full K N tab),
  (2561, tab.r2653.full K N tab), (2579, tab.r2808.full K N tab), (2580, tab.r2806.full K N tab),
  (2581, tab.r2587.full K N tab), (2584, tab.r2821.full K N tab), (2585, tab.r2810.full K N tab),
  (2587, tab.r2667.full K N tab), (2589, tab.r2661.full K N tab), (2590, tab.r2852.full K N tab),
  (2598, tab.r2577.full K N tab), (2601, tab.r2823.full K N tab), (2602, tab.r2817.full K N tab),
  (2606, tab.r2662.full K N tab)]

theorem match7_2_ok : (Nat.beq (bitsOf match7_2) match7_2_bits &&
    matchAll (renum K solPerm) (sol.f) match7_2) = true := by
  decide +kernel

theorem match7_2_vanish : RowsVanish bad value match7_2 :=
  ⟨r2764_vanishes, r2761_vanishes, r2789_vanishes, r2782_vanishes, r2707_vanishes, r2765_vanishes,
  r2637_vanishes, r2584_vanishes, r2597_vanishes, r2590_vanishes, r2591_vanishes, r2693_vanishes,
  r2589_vanishes, r2616_vanishes, r2813_vanishes, r2807_vanishes, r2633_vanishes, r2741_vanishes,
  r2674_vanishes, r2626_vanishes, r2676_vanishes, r2625_vanishes, r2609_vanishes, r2828_vanishes,
  r2827_vanishes, r2858_vanishes, r2857_vanishes, r2668_vanishes, r2677_vanishes, r2654_vanishes,
  r2801_vanishes, r2585_vanishes, r2825_vanishes, r2658_vanishes, r2795_vanishes, r2819_vanishes,
  r2644_vanishes, r2824_vanishes, r2623_vanishes, r2793_vanishes, r2613_vanishes, r2856_vanishes,
  r2794_vanishes, r2812_vanishes, r2657_vanishes, r2818_vanishes, r2833_vanishes, r2640_vanishes,
  r2575_vanishes, r2634_vanishes, r2611_vanishes, r2653_vanishes, r2808_vanishes, r2806_vanishes,
  r2587_vanishes, r2821_vanishes, r2810_vanishes, r2667_vanishes, r2661_vanishes, r2852_vanishes,
  r2577_vanishes, r2823_vanishes, r2817_vanishes, r2662_vanishes, trivial⟩

-- the numbers of the certificates in the list `match7_3`
number_text match7_3_bits "
c0800800000010200000000100004030080000000800000824208001c410000000091068017480000800000000020138
8f7c60440003000028000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match7_3 : List (ℕ × Form) :=
  [(2607, tab.r2652.full K N tab), (2609, tab.r2604.full K N tab), (2628, tab.r2628.full K N tab),
  (2629, tab.r2622.full K N tab), (2646, tab.r2579.full K N tab), (2650, tab.r2788.full K N tab),
  (2657, tab.r2663.full K N tab), (2658, tab.r2631.full K N tab), (2662, tab.r2618.full K N tab),
  (2663, tab.r2664.full K N tab), (2664, tab.r2624.full K N tab), (2665, tab.r2636.full K N tab),
  (2666, tab.r2665.full K N tab), (2668, tab.r2602.full K N tab), (2669, tab.r2608.full K N tab),
  (2670, tab.r2601.full K N tab), (2671, tab.r2629.full K N tab), (2675, tab.r2816.full K N tab),
  (2679, tab.r2802.full K N tab), (2680, tab.r2800.full K N tab), (2681, tab.r2786.full K N tab),
  (2684, tab.r2847.full K N tab), (2693, tab.r2592.full K N tab), (2735, tab.r2791.full K N tab),
  (2755, tab.r2844.full K N tab), (2758, tab.r2596.full K N tab), (2760, tab.r2583.full K N tab),
  (2761, tab.r2860.full K N tab), (2762, tab.r2851.full K N tab), (2764, tab.r2595.full K N tab),
  (2775, tab.r2593.full K N tab), (2777, tab.r2620.full K N tab), (2778, tab.r2576.full K N tab),
  (2784, tab.r2859.full K N tab), (2788, tab.r2581.full K N tab), (2791, tab.r2578.full K N tab),
  (2824, tab.r2582.full K N tab), (2830, tab.r2660.full K N tab), (2834, tab.r2855.full K N tab),
  (2835, tab.r2853.full K N tab), (2836, tab.r2854.full K N tab), (2851, tab.r2645.full K N tab),
  (2857, tab.r2669.full K N tab), (2862, tab.r2670.full K N tab), (2865, tab.r2615.full K N tab),
  (2871, tab.r2849.full K N tab), (2895, tab.r2845.full K N tab), (2927, tab.r2632.full K N tab),
  (2936, tab.r2820.full K N tab), (2937, tab.r2621.full K N tab), (2946, tab.r2630.full K N tab),
  (2964, tab.r2610.full K N tab), (3001, tab.r2594.full K N tab), (3008, tab.r2612.full K N tab),
  (3039, tab.r2607.full K N tab), (3051, tab.r2617.full K N tab), (3058, tab.r2865.full K N tab),
  (3059, tab.r2864.full K N tab)]

theorem match7_3_ok : (Nat.beq (bitsOf match7_3) match7_3_bits &&
    matchAll (renum K solPerm) (sol.f) match7_3) = true := by
  decide +kernel

theorem match7_3_vanish : RowsVanish bad value match7_3 :=
  ⟨r2652_vanishes, r2604_vanishes, r2628_vanishes, r2622_vanishes, r2579_vanishes, r2788_vanishes,
  r2663_vanishes, r2631_vanishes, r2618_vanishes, r2664_vanishes, r2624_vanishes, r2636_vanishes,
  r2665_vanishes, r2602_vanishes, r2608_vanishes, r2601_vanishes, r2629_vanishes, r2816_vanishes,
  r2802_vanishes, r2800_vanishes, r2786_vanishes, r2847_vanishes, r2592_vanishes, r2791_vanishes,
  r2844_vanishes, r2596_vanishes, r2583_vanishes, r2860_vanishes, r2851_vanishes, r2595_vanishes,
  r2593_vanishes, r2620_vanishes, r2576_vanishes, r2859_vanishes, r2581_vanishes, r2578_vanishes,
  r2582_vanishes, r2660_vanishes, r2855_vanishes, r2853_vanishes, r2854_vanishes, r2645_vanishes,
  r2669_vanishes, r2670_vanishes, r2615_vanishes, r2849_vanishes, r2845_vanishes, r2632_vanishes,
  r2820_vanishes, r2621_vanishes, r2630_vanishes, r2610_vanishes, r2594_vanishes, r2612_vanishes,
  r2607_vanishes, r2617_vanishes, r2865_vanishes, r2864_vanishes, trivial⟩

theorem match7 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match7_0_bits match7_1_bits) (Nat.lor match7_2_bits match7_3_bits)) :=
  (((Bits.of_list _ match7_0_ok (match7_0_vanish))).or
    ((Bits.of_list _ match7_1_ok (match7_1_vanish)))).or
    (((Bits.of_list _ match7_2_ok (match7_2_vanish))).or
    ((Bits.of_list _ match7_3_ok (match7_3_vanish))))

end QED.FourLoop.LoopB.NumB.System
