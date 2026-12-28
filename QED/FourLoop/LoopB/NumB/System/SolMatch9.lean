/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Vanish9
public import QED.FourLoop.LoopB.NumB.System.SolData
public import QED.FourLoop.LoopB.RenumberText
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 9

The stored forms are those of the certificates of the file `Vanish9` in the new order of the
columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match9_0`
number_text match9_0_bits "
20000000000000000000001d000080000008000001000020000001708000000000000000000000800020001000000000
000001800c020000000000000000000001000073800000c0000600010000000000000000000000000000000100000000
700008001000008000000000000000200400000000000004000000000000000000001800000000000000000000000000
0000020000008000400002821e3c80400000804"

/-- Certificates with the numbers of their relations. -/
noncomputable def match9_0 : List (ℕ × Form) :=
  [(2, tab.r3257.full K N tab), (11, tab.r3468.full K N tab), (34, tab.r3470.full K N tab), (43,
  tab.r3373.full K N tab), (46, tab.r3516.full K N tab), (47, tab.r3359.full K N tab), (48,
  tab.r3518.full K N tab), (49, tab.r3452.full K N tab), (53, tab.r3482.full K N tab), (54,
  tab.r3389.full K N tab), (55, tab.r3392.full K N tab), (56, tab.r3393.full K N tab), (61,
  tab.r3374.full K N tab), (67, tab.r3333.full K N tab), (69, tab.r3347.full K N tab), (90,
  tab.r3231.full K N tab), (107, tab.r3267.full K N tab), (133, tab.r3259.full K N tab), (263,
  tab.r3345.full K N tab), (264, tab.r3440.full K N tab), (350, tab.r3263.full K N tab), (406,
  tab.r3325.full K N tab), (417, tab.r3479.full K N tab), (483, tab.r3314.full K N tab), (504,
  tab.r3256.full K N tab), (519, tab.r3344.full K N tab), (536, tab.r3438.full K N tab), (537,
  tab.r3437.full K N tab), (538, tab.r3381.full K N tab), (572, tab.r3510.full K N tab), (700,
  tab.r3245.full K N tab), (717, tab.r3251.full K N tab), (718, tab.r3246.full K N tab), (738,
  tab.r3505.full K N tab), (739, tab.r3508.full K N tab), (763, tab.r3507.full K N tab), (764,
  tab.r3504.full K N tab), (765, tab.r3503.full K N tab), (768, tab.r3500.full K N tab), (769,
  tab.r3506.full K N tab), (770, tab.r3499.full K N tab), (788, tab.r3313.full K N tab), (877,
  tab.r3262.full K N tab), (886, tab.r3326.full K N tab), (887, tab.r3242.full K N tab), (899,
  tab.r3261.full K N tab), (900, tab.r3266.full K N tab), (960, tab.r3264.full K N tab), (977,
  tab.r3228.full K N tab), (995, tab.r3341.full K N tab), (1083, tab.r3476.full K N tab), (1088,
  tab.r3385.full K N tab), (1089, tab.r3498.full K N tab), (1090, tab.r3491.full K N tab), (1092,
  tab.r3467.full K N tab), (1121, tab.r3340.full K N tab), (1140, tab.r3227.full K N tab), (1167,
  tab.r3260.full K N tab), (1195, tab.r3311.full K N tab), (1212, tab.r3435.full K N tab), (1214,
  tab.r3497.full K N tab), (1215, tab.r3496.full K N tab), (1216, tab.r3495.full K N tab), (1305,
  tab.r3238.full K N tab)]

theorem match9_0_ok : (Nat.beq (bitsOf match9_0) match9_0_bits &&
    matchAll (renum K solPerm) (sol.f) match9_0) = true := by
  decide +kernel

theorem match9_0_vanish : RowsVanish bad value match9_0 :=
  ⟨r3257_vanishes, r3468_vanishes, r3470_vanishes, r3373_vanishes, r3516_vanishes, r3359_vanishes,
  r3518_vanishes, r3452_vanishes, r3482_vanishes, r3389_vanishes, r3392_vanishes, r3393_vanishes,
  r3374_vanishes, r3333_vanishes, r3347_vanishes, r3231_vanishes, r3267_vanishes, r3259_vanishes,
  r3345_vanishes, r3440_vanishes, r3263_vanishes, r3325_vanishes, r3479_vanishes, r3314_vanishes,
  r3256_vanishes, r3344_vanishes, r3438_vanishes, r3437_vanishes, r3381_vanishes, r3510_vanishes,
  r3245_vanishes, r3251_vanishes, r3246_vanishes, r3505_vanishes, r3508_vanishes, r3507_vanishes,
  r3504_vanishes, r3503_vanishes, r3500_vanishes, r3506_vanishes, r3499_vanishes, r3313_vanishes,
  r3262_vanishes, r3326_vanishes, r3242_vanishes, r3261_vanishes, r3266_vanishes, r3264_vanishes,
  r3228_vanishes, r3341_vanishes, r3476_vanishes, r3385_vanishes, r3498_vanishes, r3491_vanishes,
  r3467_vanishes, r3340_vanishes, r3227_vanishes, r3260_vanishes, r3311_vanishes, r3435_vanishes,
  r3497_vanishes, r3496_vanishes, r3495_vanishes, r3238_vanishes, trivial⟩

-- the numbers of the certificates in the list `match9_1`
number_text match9_1_bits "
40000008400040046000000808c00000e0010010000000b02000000000000000007000000000000001898000000001c0
3800000000060000000000000000000000013c0020022400000000000090028000002c00000000000000000000160000
000000000004c00000800080000400000000000c00000040000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match9_1 : List (ℕ × Form) :=
  [(1306, tab.r3237.full K N tab), (1334, tab.r3490.full K N tab), (1335, tab.r3488.full K N tab),
  (1382, tab.r3309.full K N tab), (1403, tab.r3278.full K N tab), (1419, tab.r3320.full K N tab),
  (1442, tab.r3351.full K N tab), (1443, tab.r3352.full K N tab), (1446, tab.r3417.full K N tab),
  (1509, tab.r3338.full K N tab), (1510, tab.r3489.full K N tab), (1512, tab.r3475.full K N tab),
  (1598, tab.r3422.full K N tab), (1599, tab.r3349.full K N tab), (1601, tab.r3487.full K N tab),
  (1627, tab.r3315.full K N tab), (1629, tab.r3310.full K N tab), (1640, tab.r3230.full K N tab),
  (1643, tab.r3436.full K N tab), (1694, tab.r3513.full K N tab), (1697, tab.r3243.full K N tab),
  (1701, tab.r3308.full K N tab), (1713, tab.r3387.full K N tab), (1726, tab.r3494.full K N tab),
  (1727, tab.r3493.full K N tab), (1728, tab.r3492.full K N tab), (1729, tab.r3375.full K N tab),
  (1732, tab.r3342.full K N tab), (1829, tab.r3226.full K N tab), (1830, tab.r3225.full K N tab),
  (1871, tab.r3249.full K N tab), (1872, tab.r3248.full K N tab), (1873, tab.r3250.full K N tab),
  (1882, tab.r3254.full K N tab), (1883, tab.r3241.full K N tab), (1884, tab.r3247.full K N tab),
  (1923, tab.r3486.full K N tab), (1924, tab.r3484.full K N tab), (1927, tab.r3235.full K N tab),
  (1931, tab.r3428.full K N tab), (1932, tab.r3427.full K N tab), (1992, tab.r3222.full K N tab),
  (1993, tab.r3224.full K N tab), (1994, tab.r3223.full K N tab), (2065, tab.r3258.full K N tab),
  (2072, tab.r3431.full K N tab), (2073, tab.r3434.full K N tab), (2075, tab.r3350.full K N tab),
  (2104, tab.r3265.full K N tab), (2116, tab.r3289.full K N tab), (2129, tab.r3433.full K N tab),
  (2130, tab.r3432.full K N tab), (2131, tab.r3449.full K N tab), (2154, tab.r3354.full K N tab),
  (2155, tab.r3355.full K N tab), (2159, tab.r3380.full K N tab), (2167, tab.r3407.full K N tab),
  (2193, tab.r3221.full K N tab), (2194, tab.r3220.full K N tab), (2198, tab.r3425.full K N tab),
  (2210, tab.r3296.full K N tab), (2226, tab.r3386.full K N tab), (2231, tab.r3337.full K N tab),
  (2258, tab.r3430.full K N tab)]

theorem match9_1_ok : (Nat.beq (bitsOf match9_1) match9_1_bits &&
    matchAll (renum K solPerm) (sol.f) match9_1) = true := by
  decide +kernel

theorem match9_1_vanish : RowsVanish bad value match9_1 :=
  ⟨r3237_vanishes, r3490_vanishes, r3488_vanishes, r3309_vanishes, r3278_vanishes, r3320_vanishes,
  r3351_vanishes, r3352_vanishes, r3417_vanishes, r3338_vanishes, r3489_vanishes, r3475_vanishes,
  r3422_vanishes, r3349_vanishes, r3487_vanishes, r3315_vanishes, r3310_vanishes, r3230_vanishes,
  r3436_vanishes, r3513_vanishes, r3243_vanishes, r3308_vanishes, r3387_vanishes, r3494_vanishes,
  r3493_vanishes, r3492_vanishes, r3375_vanishes, r3342_vanishes, r3226_vanishes, r3225_vanishes,
  r3249_vanishes, r3248_vanishes, r3250_vanishes, r3254_vanishes, r3241_vanishes, r3247_vanishes,
  r3486_vanishes, r3484_vanishes, r3235_vanishes, r3428_vanishes, r3427_vanishes, r3222_vanishes,
  r3224_vanishes, r3223_vanishes, r3258_vanishes, r3431_vanishes, r3434_vanishes, r3350_vanishes,
  r3265_vanishes, r3289_vanishes, r3433_vanishes, r3432_vanishes, r3449_vanishes, r3354_vanishes,
  r3355_vanishes, r3380_vanishes, r3407_vanishes, r3221_vanishes, r3220_vanishes, r3425_vanishes,
  r3296_vanishes, r3386_vanishes, r3337_vanishes, r3430_vanishes, trivial⟩

-- the numbers of the certificates in the list `match9_2`
number_text match9_2_bits "
2d06c0000208002000000000c20000100000810408800064008300c00014c10104021001000000088000020000000000
200001000e0570000000100000180001e009880401000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match9_2 : List (ℕ × Form) :=
  [(2260, tab.r3335.full K N tab), (2270, tab.r3317.full K N tab), (2279, tab.r3336.full K N tab),
  (2283, tab.r3324.full K N tab), (2284, tab.r3255.full K N tab), (2287, tab.r3418.full K N tab),
  (2297, tab.r3466.full K N tab), (2298, tab.r3332.full K N tab), (2299, tab.r3529.full K N tab),
  (2300, tab.r3446.full K N tab), (2319, tab.r3419.full K N tab), (2320, tab.r3360.full K N tab),
  (2344, tab.r3322.full K N tab), (2376, tab.r3383.full K N tab), (2377, tab.r3382.full K N tab),
  (2378, tab.r3420.full K N tab), (2380, tab.r3465.full K N tab), (2382, tab.r3448.full K N tab),
  (2389, tab.r3244.full K N tab), (2390, tab.r3239.full K N tab), (2391, tab.r3240.full K N tab),
  (2404, tab.r3280.full K N tab), (2425, tab.r3234.full K N tab), (2469, tab.r3268.full K N tab),
  (2491, tab.r3232.full K N tab), (2495, tab.r3272.full K N tab), (2524, tab.r3273.full K N tab),
  (2536, tab.r3371.full K N tab), (2541, tab.r3233.full K N tab), (2550, tab.r3236.full K N tab),
  (2556, tab.r3464.full K N tab), (2564, tab.r3343.full K N tab), (2570, tab.r3469.full K N tab),
  (2571, tab.r3471.full K N tab), (2574, tab.r3462.full K N tab), (2576, tab.r3457.full K N tab),
  (2594, tab.r3279.full K N tab), (2595, tab.r3458.full K N tab), (2604, tab.r3319.full K N tab),
  (2605, tab.r3321.full K N tab), (2611, tab.r3294.full K N tab), (2622, tab.r3304.full K N tab),
  (2625, tab.r3526.full K N tab), (2626, tab.r3463.full K N tab), (2643, tab.r3416.full K N tab),
  (2647, tab.r3456.full K N tab), (2654, tab.r3316.full K N tab), (2660, tab.r3282.full K N tab),
  (2667, tab.r3323.full K N tab), (2688, tab.r3290.full K N tab), (2709, tab.r3252.full K N tab),
  (2714, tab.r3362.full K N tab), (2715, tab.r3377.full K N tab), (2753, tab.r3346.full K N tab),
  (2767, tab.r3396.full K N tab), (2773, tab.r3367.full K N tab), (2794, tab.r3521.full K N tab),
  (2795, tab.r3524.full K N tab), (2797, tab.r3365.full K N tab), (2798, tab.r3370.full K N tab),
  (2804, tab.r3363.full K N tab), (2806, tab.r3413.full K N tab), (2807, tab.r3414.full K N tab),
  (2809, tab.r3421.full K N tab)]

theorem match9_2_ok : (Nat.beq (bitsOf match9_2) match9_2_bits &&
    matchAll (renum K solPerm) (sol.f) match9_2) = true := by
  decide +kernel

theorem match9_2_vanish : RowsVanish bad value match9_2 :=
  ⟨r3335_vanishes, r3317_vanishes, r3336_vanishes, r3324_vanishes, r3255_vanishes, r3418_vanishes,
  r3466_vanishes, r3332_vanishes, r3529_vanishes, r3446_vanishes, r3419_vanishes, r3360_vanishes,
  r3322_vanishes, r3383_vanishes, r3382_vanishes, r3420_vanishes, r3465_vanishes, r3448_vanishes,
  r3244_vanishes, r3239_vanishes, r3240_vanishes, r3280_vanishes, r3234_vanishes, r3268_vanishes,
  r3232_vanishes, r3272_vanishes, r3273_vanishes, r3371_vanishes, r3233_vanishes, r3236_vanishes,
  r3464_vanishes, r3343_vanishes, r3469_vanishes, r3471_vanishes, r3462_vanishes, r3457_vanishes,
  r3279_vanishes, r3458_vanishes, r3319_vanishes, r3321_vanishes, r3294_vanishes, r3304_vanishes,
  r3526_vanishes, r3463_vanishes, r3416_vanishes, r3456_vanishes, r3316_vanishes, r3282_vanishes,
  r3323_vanishes, r3290_vanishes, r3252_vanishes, r3362_vanishes, r3377_vanishes, r3346_vanishes,
  r3396_vanishes, r3367_vanishes, r3521_vanishes, r3524_vanishes, r3365_vanishes, r3370_vanishes,
  r3363_vanishes, r3413_vanishes, r3414_vanishes, r3421_vanishes, trivial⟩

-- the numbers of the certificates in the list `match9_3`
number_text match9_3_bits "
1800014000b000000d2c873bc8401502e0225120008c0d800643209c0050000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match9_3 : List (ℕ × Form) :=
  [(2812, tab.r3384.full K N tab), (2814, tab.r3378.full K N tab), (2826, tab.r3369.full K N tab),
  (2827, tab.r3368.full K N tab), (2828, tab.r3366.full K N tab), (2831, tab.r3318.full K N tab),
  (2837, tab.r3364.full K N tab), (2840, tab.r3474.full K N tab), (2841, tab.r3348.full K N tab),
  (2846, tab.r3388.full K N tab), (2849, tab.r3397.full K N tab), (2850, tab.r3472.full K N tab),
  (2863, tab.r3307.full K N tab), (2864, tab.r3303.full K N tab), (2866, tab.r3302.full K N tab),
  (2867, tab.r3293.full K N tab), (2874, tab.r3305.full K N tab), (2875, tab.r3306.full K N tab),
  (2879, tab.r3274.full K N tab), (2893, tab.r3275.full K N tab), (2896, tab.r3270.full K N tab),
  (2900, tab.r3277.full K N tab), (2902, tab.r3285.full K N tab), (2905, tab.r3283.full K N tab),
  (2909, tab.r3291.full K N tab), (2917, tab.r3535.full K N tab), (2918, tab.r3376.full K N tab),
  (2919, tab.r3473.full K N tab), (2921, tab.r3525.full K N tab), (2928, tab.r3288.full K N tab),
  (2930, tab.r3271.full K N tab), (2932, tab.r3301.full K N tab), (2942, tab.r3295.full K N tab),
  (2947, tab.r3292.full K N tab), (2950, tab.r3530.full K N tab), (2951, tab.r3522.full K N tab),
  (2952, tab.r3532.full K N tab), (2953, tab.r3276.full K N tab), (2955, tab.r3395.full K N tab),
  (2956, tab.r3415.full K N tab), (2957, tab.r3411.full K N tab), (2960, tab.r3412.full K N tab),
  (2961, tab.r3409.full K N tab), (2962, tab.r3408.full K N tab), (2967, tab.r3358.full K N tab),
  (2970, tab.r3287.full K N tab), (2971, tab.r3410.full K N tab), (2973, tab.r3405.full K N tab),
  (2976, tab.r3284.full K N tab), (2978, tab.r3281.full K N tab), (2979, tab.r3297.full K N tab),
  (3004, tab.r3298.full K N tab), (3005, tab.r3312.full K N tab), (3007, tab.r3299.full K N tab),
  (3022, tab.r3534.full K N tab), (3024, tab.r3533.full K N tab), (3043, tab.r3361.full K N tab),
  (3044, tab.r3286.full K N tab)]

theorem match9_3_ok : (Nat.beq (bitsOf match9_3) match9_3_bits &&
    matchAll (renum K solPerm) (sol.f) match9_3) = true := by
  decide +kernel

theorem match9_3_vanish : RowsVanish bad value match9_3 :=
  ⟨r3384_vanishes, r3378_vanishes, r3369_vanishes, r3368_vanishes, r3366_vanishes, r3318_vanishes,
  r3364_vanishes, r3474_vanishes, r3348_vanishes, r3388_vanishes, r3397_vanishes, r3472_vanishes,
  r3307_vanishes, r3303_vanishes, r3302_vanishes, r3293_vanishes, r3305_vanishes, r3306_vanishes,
  r3274_vanishes, r3275_vanishes, r3270_vanishes, r3277_vanishes, r3285_vanishes, r3283_vanishes,
  r3291_vanishes, r3535_vanishes, r3376_vanishes, r3473_vanishes, r3525_vanishes, r3288_vanishes,
  r3271_vanishes, r3301_vanishes, r3295_vanishes, r3292_vanishes, r3530_vanishes, r3522_vanishes,
  r3532_vanishes, r3276_vanishes, r3395_vanishes, r3415_vanishes, r3411_vanishes, r3412_vanishes,
  r3409_vanishes, r3408_vanishes, r3358_vanishes, r3287_vanishes, r3410_vanishes, r3405_vanishes,
  r3284_vanishes, r3281_vanishes, r3297_vanishes, r3298_vanishes, r3312_vanishes, r3299_vanishes,
  r3534_vanishes, r3533_vanishes, r3361_vanishes, r3286_vanishes, trivial⟩

theorem match9 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match9_0_bits match9_1_bits) (Nat.lor match9_2_bits match9_3_bits)) :=
  (((Bits.of_list _ match9_0_ok (match9_0_vanish))).or
    ((Bits.of_list _ match9_1_ok (match9_1_vanish)))).or
    (((Bits.of_list _ match9_2_ok (match9_2_vanish))).or
    ((Bits.of_list _ match9_3_ok (match9_3_vanish))))

end QED.FourLoop.LoopB.NumB.System
