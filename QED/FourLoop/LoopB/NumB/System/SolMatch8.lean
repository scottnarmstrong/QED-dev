/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Vanish8
public import QED.FourLoop.LoopB.NumB.System.SolData
public import QED.FourLoop.LoopB.RenumberText
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 8

The stored forms are those of the certificates of the file `Vanish8` in the new order of the
columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match8_0`
number_text match8_0_bits "
60000001020000000000001800007000800000011f810000000000000000000070001000200800000000000000300000
00000000000042007c80700004000000000000000000011200000040003e000000601080c00000000000000006000008
00000280000000000180000080000000000000000020000048"

/-- Certificates with the numbers of their relations. -/
noncomputable def match8_0 : List (ℕ × Form) :=
  [(3, tab.r3201.full K N tab), (6, tab.r3082.full K N tab), (29, tab.r3217.full K N tab), (103,
  tab.r3216.full K N tab), (127, tab.r2905.full K N tab), (128, tab.r3137.full K N tab), (175,
  tab.r2927.full K N tab), (177, tab.r3211.full K N tab), (203, tab.r2913.full K N tab), (225,
  tab.r2895.full K N tab), (226, tab.r2896.full K N tab), (294, tab.r2987.full K N tab), (295,
  tab.r2983.full K N tab), (303, tab.r3174.full K N tab), (308, tab.r2925.full K N tab), (317,
  tab.r2967.full K N tab), (318, tab.r2997.full K N tab), (345, tab.r2920.full K N tab), (346,
  tab.r2919.full K N tab), (347, tab.r3210.full K N tab), (348, tab.r3209.full K N tab), (349,
  tab.r3208.full K N tab), (366, tab.r3213.full K N tab), (393, tab.r2955.full K N tab), (396,
  tab.r2901.full K N tab), (400, tab.r3198.full K N tab), (482, tab.r3043.full K N tab), (500,
  tab.r2953.full K N tab), (501, tab.r2963.full K N tab), (502, tab.r2959.full K N tab), (511,
  tab.r2902.full K N tab), (514, tab.r2995.full K N tab), (515, tab.r2992.full K N tab), (516,
  tab.r2989.full K N tab), (517, tab.r2984.full K N tab), (518, tab.r2982.full K N tab), (529,
  tab.r3197.full K N tab), (534, tab.r2926.full K N tab), (604, tab.r2962.full K N tab), (605,
  tab.r2894.full K N tab), (667, tab.r2899.full K N tab), (677, tab.r3204.full K N tab), (692,
  tab.r2960.full K N tab), (708, tab.r2991.full K N tab), (709, tab.r2990.full K N tab), (710,
  tab.r2974.full K N tab), (792, tab.r3147.full K N tab), (799, tab.r2988.full K N tab), (800,
  tab.r2981.full K N tab), (801, tab.r2971.full K N tab), (802, tab.r2979.full K N tab), (803,
  tab.r2986.full K N tab), (804, tab.r2985.full K N tab), (808, tab.r3188.full K N tab), (839,
  tab.r3203.full K N tab), (852, tab.r2980.full K N tab), (853, tab.r2978.full K N tab), (854,
  tab.r2977.full K N tab), (875, tab.r2958.full K N tab), (876, tab.r2957.full K N tab), (929,
  tab.r3193.full K N tab), (936, tab.r3113.full K N tab), (965, tab.r2912.full K N tab), (966,
  tab.r2911.full K N tab)]

theorem match8_0_ok : (Nat.beq (bitsOf match8_0) match8_0_bits &&
    matchAll (renum K solPerm) (sol.f) match8_0) = true := by
  decide +kernel

theorem match8_0_vanish : RowsVanish bad value match8_0 :=
  ⟨r3201_vanishes, r3082_vanishes, r3217_vanishes, r3216_vanishes, r2905_vanishes, r3137_vanishes,
  r2927_vanishes, r3211_vanishes, r2913_vanishes, r2895_vanishes, r2896_vanishes, r2987_vanishes,
  r2983_vanishes, r3174_vanishes, r2925_vanishes, r2967_vanishes, r2997_vanishes, r2920_vanishes,
  r2919_vanishes, r3210_vanishes, r3209_vanishes, r3208_vanishes, r3213_vanishes, r2955_vanishes,
  r2901_vanishes, r3198_vanishes, r3043_vanishes, r2953_vanishes, r2963_vanishes, r2959_vanishes,
  r2902_vanishes, r2995_vanishes, r2992_vanishes, r2989_vanishes, r2984_vanishes, r2982_vanishes,
  r3197_vanishes, r2926_vanishes, r2962_vanishes, r2894_vanishes, r2899_vanishes, r3204_vanishes,
  r2960_vanishes, r2991_vanishes, r2990_vanishes, r2974_vanishes, r3147_vanishes, r2988_vanishes,
  r2981_vanishes, r2971_vanishes, r2979_vanishes, r2986_vanishes, r2985_vanishes, r3188_vanishes,
  r3203_vanishes, r2980_vanishes, r2978_vanishes, r2977_vanishes, r2958_vanishes, r2957_vanishes,
  r3193_vanishes, r3113_vanishes, r2912_vanishes, r2911_vanishes, trivial⟩

-- the numbers of the certificates in the list `match8_1`
number_text match8_1_bits "
48000000000000000840c00022020003000640000278000000010800000002063e008008006000800202400000000000
000001b000c0055800000000000000000007000000400200000618000000000000200004022000800600000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match8_1 : List (ℕ × Form) :=
  [(1041, tab.r2956.full K N tab), (1042, tab.r2951.full K N tab), (1055, tab.r2975.full K N tab),
  (1069, tab.r3046.full K N tab), (1073, tab.r3153.full K N tab), (1082, tab.r2916.full K N tab),
  (1101, tab.r2970.full K N tab), (1155, tab.r3060.full K N tab), (1156, tab.r3059.full K N tab),
  (1161, tab.r2954.full K N tab), (1162, tab.r2952.full K N tab), (1185, tab.r2908.full K N tab),
  (1198, tab.r3138.full K N tab), (1224, tab.r2973.full K N tab), (1225, tab.r2969.full K N tab),
  (1226, tab.r3206.full K N tab), (1307, tab.r3005.full K N tab), (1308, tab.r3006.full K N tab),
  (1310, tab.r2910.full K N tab), (1312, tab.r2907.full K N tab), (1314, tab.r3192.full K N tab),
  (1326, tab.r2909.full K N tab), (1327, tab.r2904.full K N tab), (1340, tab.r2972.full K N tab),
  (1341, tab.r2968.full K N tab), (1343, tab.r2966.full K N tab), (1344, tab.r2965.full K N tab),
  (1414, tab.r2903.full K N tab), (1417, tab.r2906.full K N tab), (1425, tab.r3191.full K N tab),
  (1439, tab.r2945.full K N tab), (1453, tab.r2900.full K N tab), (1454, tab.r2897.full K N tab),
  (1467, tab.r3058.full K N tab), (1479, tab.r3004.full K N tab), (1489, tab.r3052.full K N tab),
  (1490, tab.r3054.full K N tab), (1491, tab.r3047.full K N tab), (1492, tab.r3050.full K N tab),
  (1493, tab.r3049.full K N tab), (1497, tab.r3159.full K N tab), (1498, tab.r3136.full K N tab),
  (1505, tab.r3069.full K N tab), (1539, tab.r2889.full K N tab), (1544, tab.r3061.full K N tab),
  (1579, tab.r3185.full K N tab), (1580, tab.r3171.full K N tab), (1581, tab.r3172.full K N tab),
  (1582, tab.r3195.full K N tab), (1585, tab.r3154.full K N tab), (1606, tab.r2950.full K N tab),
  (1609, tab.r3084.full K N tab), (1610, tab.r2891.full K N tab), (1624, tab.r3189.full K N tab),
  (1625, tab.r3044.full K N tab), (1641, tab.r3178.full K N tab), (1649, tab.r2946.full K N tab),
  (1653, tab.r3146.full K N tab), (1670, tab.r2890.full K N tab), (1671, tab.r2888.full K N tab),
  (1678, tab.r3111.full K N tab), (1683, tab.r3125.full K N tab), (1747, tab.r2949.full K N tab),
  (1750, tab.r2948.full K N tab)]

theorem match8_1_ok : (Nat.beq (bitsOf match8_1) match8_1_bits &&
    matchAll (renum K solPerm) (sol.f) match8_1) = true := by
  decide +kernel

theorem match8_1_vanish : RowsVanish bad value match8_1 :=
  ⟨r2956_vanishes, r2951_vanishes, r2975_vanishes, r3046_vanishes, r3153_vanishes, r2916_vanishes,
  r2970_vanishes, r3060_vanishes, r3059_vanishes, r2954_vanishes, r2952_vanishes, r2908_vanishes,
  r3138_vanishes, r2973_vanishes, r2969_vanishes, r3206_vanishes, r3005_vanishes, r3006_vanishes,
  r2910_vanishes, r2907_vanishes, r3192_vanishes, r2909_vanishes, r2904_vanishes, r2972_vanishes,
  r2968_vanishes, r2966_vanishes, r2965_vanishes, r2903_vanishes, r2906_vanishes, r3191_vanishes,
  r2945_vanishes, r2900_vanishes, r2897_vanishes, r3058_vanishes, r3004_vanishes, r3052_vanishes,
  r3054_vanishes, r3047_vanishes, r3050_vanishes, r3049_vanishes, r3159_vanishes, r3136_vanishes,
  r3069_vanishes, r2889_vanishes, r3061_vanishes, r3185_vanishes, r3171_vanishes, r3172_vanishes,
  r3195_vanishes, r3154_vanishes, r2950_vanishes, r3084_vanishes, r2891_vanishes, r3189_vanishes,
  r3044_vanishes, r3178_vanishes, r2946_vanishes, r3146_vanishes, r2890_vanishes, r2888_vanishes,
  r3111_vanishes, r3125_vanishes, r2949_vanishes, r2948_vanishes, trivial⟩

-- the numbers of the certificates in the list `match8_2`
number_text match8_2_bits "
801c60332400c00022b080002110180090840001005b001880002000000f86002000f000000880000440100000000000
000008100000000000200200000000000004200000000000400000000000008000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match8_2 : List (ℕ × Form) :=
  [(1751, tab.r2947.full K N tab), (1806, tab.r3132.full K N tab), (1853, tab.r3017.full K N tab),
  (1858, tab.r3144.full K N tab), (1913, tab.r3150.full K N tab), (1925, tab.r2914.full K N tab),
  (1972, tab.r3034.full K N tab), (1979, tab.r3103.full K N tab), (2044, tab.r3081.full K N tab),
  (2054, tab.r3032.full K N tab), (2058, tab.r3127.full K N tab), (2079, tab.r3126.full K N tab),
  (2083, tab.r3121.full K N tab), (2108, tab.r3187.full K N tab), (2109, tab.r3170.full K N tab),
  (2110, tab.r3183.full K N tab), (2111, tab.r3030.full K N tab), (2125, tab.r3109.full K N tab),
  (2137, tab.r3051.full K N tab), (2138, tab.r3182.full K N tab), (2143, tab.r3110.full K N tab),
  (2144, tab.r3130.full K N tab), (2145, tab.r3101.full K N tab), (2146, tab.r3067.full K N tab),
  (2147, tab.r3018.full K N tab), (2173, tab.r3079.full K N tab), (2191, tab.r3133.full K N tab),
  (2195, tab.r3219.full K N tab), (2196, tab.r3218.full K N tab), (2208, tab.r3186.full K N tab),
  (2209, tab.r3038.full K N tab), (2211, tab.r3048.full K N tab), (2212, tab.r3181.full K N tab),
  (2214, tab.r3180.full K N tab), (2224, tab.r3027.full K N tab), (2242, tab.r3129.full K N tab),
  (2247, tab.r3176.full K N tab), (2252, tab.r3107.full K N tab), (2255, tab.r3003.full K N tab),
  (2267, tab.r3041.full K N tab), (2268, tab.r3040.full K N tab), (2276, tab.r3078.full K N tab),
  (2280, tab.r3112.full K N tab), (2285, tab.r3035.full K N tab), (2303, tab.r3074.full K N tab),
  (2308, tab.r3021.full K N tab), (2309, tab.r3020.full K N tab), (2311, tab.r3029.full K N tab),
  (2313, tab.r3184.full K N tab), (2317, tab.r3106.full K N tab), (2334, tab.r3094.full K N tab),
  (2335, tab.r3062.full K N tab), (2346, tab.r3169.full K N tab), (2349, tab.r3175.full K N tab),
  (2352, tab.r3167.full K N tab), (2353, tab.r3131.full K N tab), (2356, tab.r3168.full K N tab),
  (2357, tab.r3151.full K N tab), (2365, tab.r3166.full K N tab), (2366, tab.r3165.full K N tab),
  (2370, tab.r3145.full K N tab), (2371, tab.r3148.full K N tab), (2372, tab.r3162.full K N tab),
  (2383, tab.r3143.full K N tab)]

theorem match8_2_ok : (Nat.beq (bitsOf match8_2) match8_2_bits &&
    matchAll (renum K solPerm) (sol.f) match8_2) = true := by
  decide +kernel

theorem match8_2_vanish : RowsVanish bad value match8_2 :=
  ⟨r2947_vanishes, r3132_vanishes, r3017_vanishes, r3144_vanishes, r3150_vanishes, r2914_vanishes,
  r3034_vanishes, r3103_vanishes, r3081_vanishes, r3032_vanishes, r3127_vanishes, r3126_vanishes,
  r3121_vanishes, r3187_vanishes, r3170_vanishes, r3183_vanishes, r3030_vanishes, r3109_vanishes,
  r3051_vanishes, r3182_vanishes, r3110_vanishes, r3130_vanishes, r3101_vanishes, r3067_vanishes,
  r3018_vanishes, r3079_vanishes, r3133_vanishes, r3219_vanishes, r3218_vanishes, r3186_vanishes,
  r3038_vanishes, r3048_vanishes, r3181_vanishes, r3180_vanishes, r3027_vanishes, r3129_vanishes,
  r3176_vanishes, r3107_vanishes, r3003_vanishes, r3041_vanishes, r3040_vanishes, r3078_vanishes,
  r3112_vanishes, r3035_vanishes, r3074_vanishes, r3021_vanishes, r3020_vanishes, r3029_vanishes,
  r3184_vanishes, r3106_vanishes, r3094_vanishes, r3062_vanishes, r3169_vanishes, r3175_vanishes,
  r3167_vanishes, r3131_vanishes, r3168_vanishes, r3151_vanishes, r3166_vanishes, r3165_vanishes,
  r3145_vanishes, r3148_vanishes, r3162_vanishes, r3143_vanishes, trivial⟩

-- the numbers of the certificates in the list `match8_3`
number_text match8_3_bits "
2000000000000000000180000000800000024000000000d91080f3907000005500003000020101000800000000000024
0240802380000009800006030806c0001020000800000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match8_3 : List (ℕ × Form) :=
  [(2387, tab.r3124.full K N tab), (2405, tab.r3123.full K N tab), (2412, tab.r3119.full K N tab),
  (2430, tab.r3118.full K N tab), (2431, tab.r3116.full K N tab), (2433, tab.r3026.full K N tab),
  (2434, tab.r3025.full K N tab), (2443, tab.r3039.full K N tab), (2448, tab.r3099.full K N tab),
  (2449, tab.r3098.full K N tab), (2457, tab.r3179.full K N tab), (2458, tab.r3161.full K N tab),
  (2479, tab.r3149.full K N tab), (2480, tab.r3152.full K N tab), (2483, tab.r3141.full K N tab),
  (2511, tab.r3115.full K N tab), (2512, tab.r3120.full K N tab), (2513, tab.r3057.full K N tab),
  (2517, tab.r3042.full K N tab), (2527, tab.r3053.full K N tab), (2534, tab.r3024.full K N tab),
  (2537, tab.r3076.full K N tab), (2546, tab.r3091.full K N tab), (2549, tab.r3075.full K N tab),
  (2603, tab.r3117.full K N tab), (2616, tab.r3108.full K N tab), (2624, tab.r3023.full K N tab),
  (2633, tab.r3083.full K N tab), (2652, tab.r3037.full K N tab), (2653, tab.r3036.full K N tab),
  (2672, tab.r3122.full K N tab), (2674, tab.r3097.full K N tab), (2676, tab.r3100.full K N tab),
  (2678, tab.r3086.full K N tab), (2700, tab.r3033.full K N tab), (2701, tab.r3031.full K N tab),
  (2702, tab.r3022.full K N tab), (2708, tab.r3105.full K N tab), (2711, tab.r3104.full K N tab),
  (2712, tab.r3102.full K N tab), (2713, tab.r3096.full K N tab), (2716, tab.r3095.full K N tab),
  (2717, tab.r3093.full K N tab), (2718, tab.r3080.full K N tab), (2719, tab.r3092.full K N tab),
  (2727, tab.r3028.full K N tab), (2732, tab.r3056.full K N tab), (2736, tab.r3073.full K N tab),
  (2739, tab.r3088.full K N tab), (2740, tab.r3089.full K N tab), (2742, tab.r3077.full K N tab),
  (2743, tab.r3071.full K N tab), (2782, tab.r3055.full K N tab), (2785, tab.r3072.full K N tab),
  (2815, tab.r3019.full K N tab), (2847, tab.r3070.full K N tab), (2848, tab.r3196.full K N tab),
  (2925, tab.r3134.full K N tab)]

theorem match8_3_ok : (Nat.beq (bitsOf match8_3) match8_3_bits &&
    matchAll (renum K solPerm) (sol.f) match8_3) = true := by
  decide +kernel

theorem match8_3_vanish : RowsVanish bad value match8_3 :=
  ⟨r3124_vanishes, r3123_vanishes, r3119_vanishes, r3118_vanishes, r3116_vanishes, r3026_vanishes,
  r3025_vanishes, r3039_vanishes, r3099_vanishes, r3098_vanishes, r3179_vanishes, r3161_vanishes,
  r3149_vanishes, r3152_vanishes, r3141_vanishes, r3115_vanishes, r3120_vanishes, r3057_vanishes,
  r3042_vanishes, r3053_vanishes, r3024_vanishes, r3076_vanishes, r3091_vanishes, r3075_vanishes,
  r3117_vanishes, r3108_vanishes, r3023_vanishes, r3083_vanishes, r3037_vanishes, r3036_vanishes,
  r3122_vanishes, r3097_vanishes, r3100_vanishes, r3086_vanishes, r3033_vanishes, r3031_vanishes,
  r3022_vanishes, r3105_vanishes, r3104_vanishes, r3102_vanishes, r3096_vanishes, r3095_vanishes,
  r3093_vanishes, r3080_vanishes, r3092_vanishes, r3028_vanishes, r3056_vanishes, r3073_vanishes,
  r3088_vanishes, r3089_vanishes, r3077_vanishes, r3071_vanishes, r3055_vanishes, r3072_vanishes,
  r3019_vanishes, r3070_vanishes, r3196_vanishes, r3134_vanishes, trivial⟩

theorem match8 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match8_0_bits match8_1_bits) (Nat.lor match8_2_bits match8_3_bits)) :=
  (((Bits.of_list _ match8_0_ok (match8_0_vanish))).or
    ((Bits.of_list _ match8_1_ok (match8_1_vanish)))).or
    (((Bits.of_list _ match8_2_ok (match8_2_vanish))).or
    ((Bits.of_list _ match8_3_ok (match8_3_vanish))))

end QED.FourLoop.LoopB.NumB.System
