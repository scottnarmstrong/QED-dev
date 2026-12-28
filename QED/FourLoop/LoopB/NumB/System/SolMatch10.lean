/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Vanish10
public import QED.FourLoop.LoopB.NumB.System.SolData
public import QED.FourLoop.LoopB.RenumberText
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 10

The stored forms are those of the certificates of the file `Vanish10` in the new order of the
columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match10_0`
number_text match10_0_bits "
3000000000002000000000000000800200000000080000000018000000000000000000000044003f0000000000000000
000000008420000000001c00000000000000000000000100010018000000000000000000000002480000000180000000
0000000000000000000000000000000000050000000000000000000000000000000000000000000000000d8000000000
000000000000000000000000000000000000000000000200080000000000000000000000000000000000000000001000
000a000015841805fb04100381"

/-- Certificates with the numbers of their relations. -/
noncomputable def match10_0 : List (ℕ × Form) :=
  [(0, tab.r3763.full K N tab), (7, tab.r3684.full K N tab), (8, tab.r3815.full K N tab), (9,
  tab.r3575.full K N tab), (20, tab.r3555.full K N tab), (26, tab.r3567.full K N tab), (32,
  tab.r3574.full K N tab), (33, tab.r3577.full K N tab), (35, tab.r3833.full K N tab), (36,
  tab.r3834.full K N tab), (37, tab.r3801.full K N tab), (38, tab.r3832.full K N tab), (39,
  tab.r3830.full K N tab), (40, tab.r3552.full K N tab), (42, tab.r3550.full K N tab), (51,
  tab.r3817.full K N tab), (52, tab.r3580.full K N tab), (58, tab.r3601.full K N tab), (63,
  tab.r3557.full K N tab), (64, tab.r3685.full K N tab), (66, tab.r3803.full K N tab), (68,
  tab.r3764.full K N tab), (89, tab.r3795.full K N tab), (91, tab.r3698.full K N tab), (116,
  tab.r3796.full K N tab), (291, tab.r3752.full K N tab), (305, tab.r3735.full K N tab), (527,
  tab.r3793.full K N tab), (528, tab.r3789.full K N tab), (530, tab.r3734.full K N tab), (531,
  tab.r3731.full K N tab), (728, tab.r3724.full K N tab), (730, tab.r3722.full K N tab), (903,
  tab.r3749.full K N tab), (904, tab.r3745.full K N tab), (939, tab.r3547.full K N tab), (942,
  tab.r3812.full K N tab), (945, tab.r3672.full K N tab), (1043, tab.r3748.full K N tab), (1044,
  tab.r3747.full K N tab), (1056, tab.r3746.full K N tab), (1072, tab.r3732.full K N tab), (1170,
  tab.r3744.full K N tab), (1171, tab.r3743.full K N tab), (1172, tab.r3741.full K N tab), (1213,
  tab.r3659.full K N tab), (1218, tab.r3776.full K N tab), (1223, tab.r3673.full K N tab), (1320,
  tab.r3733.full K N tab), (1321, tab.r3729.full K N tab), (1322, tab.r3728.full K N tab), (1323,
  tab.r3727.full K N tab), (1324, tab.r3725.full K N tab), (1325, tab.r3792.full K N tab), (1338,
  tab.r3814.full K N tab), (1342, tab.r3740.full K N tab), (1435, tab.r3777.full K N tab), (1436,
  tab.r3813.full K N tab), (1475, tab.r3742.full K N tab), (1513, tab.r3671.full K N tab), (1527,
  tab.r3811.full K N tab), (1589, tab.r3669.full K N tab), (1636, tab.r3774.full K N tab), (1637,
  tab.r3573.full K N tab)]

theorem match10_0_ok : (Nat.beq (bitsOf match10_0) match10_0_bits &&
    matchAll (renum K solPerm) (sol.f) match10_0) = true := by
  decide +kernel

theorem match10_0_vanish : RowsVanish bad value match10_0 :=
  ⟨r3763_vanishes, r3684_vanishes, r3815_vanishes, r3575_vanishes, r3555_vanishes, r3567_vanishes,
  r3574_vanishes, r3577_vanishes, r3833_vanishes, r3834_vanishes, r3801_vanishes, r3832_vanishes,
  r3830_vanishes, r3552_vanishes, r3550_vanishes, r3817_vanishes, r3580_vanishes, r3601_vanishes,
  r3557_vanishes, r3685_vanishes, r3803_vanishes, r3764_vanishes, r3795_vanishes, r3698_vanishes,
  r3796_vanishes, r3752_vanishes, r3735_vanishes, r3793_vanishes, r3789_vanishes, r3734_vanishes,
  r3731_vanishes, r3724_vanishes, r3722_vanishes, r3749_vanishes, r3745_vanishes, r3547_vanishes,
  r3812_vanishes, r3672_vanishes, r3748_vanishes, r3747_vanishes, r3746_vanishes, r3732_vanishes,
  r3744_vanishes, r3743_vanishes, r3741_vanishes, r3659_vanishes, r3776_vanishes, r3673_vanishes,
  r3733_vanishes, r3729_vanishes, r3728_vanishes, r3727_vanishes, r3725_vanishes, r3792_vanishes,
  r3814_vanishes, r3740_vanishes, r3777_vanishes, r3813_vanishes, r3742_vanishes, r3671_vanishes,
  r3811_vanishes, r3669_vanishes, r3774_vanishes, r3573_vanishes, trivial⟩

-- the numbers of the certificates in the list `match10_1`
number_text match10_1_bits "
400000000000000000400000000022800040000000480010001000001042120000140200000000790010053000020000
00020000020000024000000000000000000000006030a8041000008000000000000000000040000000000000430003fe
40000020000003000000820c000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match10_1 : List (ℕ × Form) :=
  [(1638, tab.r3701.full K N tab), (1639, tab.r3703.full K N tab), (1645, tab.r3800.full K N tab),
  (1651, tab.r3679.full K N tab), (1676, tab.r3719.full K N tab), (1677, tab.r3714.full K N tab),
  (1705, tab.r3787.full K N tab), (1730, tab.r3613.full K N tab), (1733, tab.r3683.full K N tab),
  (1734, tab.r3682.full K N tab), (1735, tab.r3680.full K N tab), (1736, tab.r3681.full K N tab),
  (1737, tab.r3551.full K N tab), (1738, tab.r3678.full K N tab), (1739, tab.r3670.full K N tab),
  (1740, tab.r3751.full K N tab), (1741, tab.r3739.full K N tab), (1756, tab.r3738.full K N tab),
  (1757, tab.r3737.full K N tab), (1762, tab.r3554.full K N tab), (1818, tab.r3790.full K N tab),
  (1899, tab.r3668.full K N tab), (1920, tab.r3808.full K N tab), (1926, tab.r3700.full K N tab),
  (1935, tab.r3585.full K N tab), (1937, tab.r3570.full K N tab), (1939, tab.r3810.full K N tab),
  (1944, tab.r3807.full K N tab), (1945, tab.r3676.full K N tab), (1953, tab.r3571.full K N tab),
  (1954, tab.r3572.full K N tab), (2050, tab.r3712.full K N tab), (2053, tab.r3791.full K N tab),
  (2077, tab.r3804.full K N tab), (2101, tab.r3655.full K N tab), (2133, tab.r3627.full K N tab),
  (2152, tab.r3568.full K N tab), (2153, tab.r3566.full K N tab), (2156, tab.r3677.full K N tab),
  (2158, tab.r3549.full K N tab), (2168, tab.r3617.full K N tab), (2180, tab.r3541.full K N tab),
  (2183, tab.r3658.full K N tab), (2184, tab.r3844.full K N tab), (2185, tab.r3826.full K N tab),
  (2186, tab.r3675.full K N tab), (2221, tab.r3660.full K N tab), (2230, tab.r3537.full K N tab),
  (2232, tab.r3805.full K N tab), (2253, tab.r3626.full K N tab), (2256, tab.r3624.full K N tab),
  (2261, tab.r3536.full K N tab), (2266, tab.r3718.full K N tab), (2272, tab.r3663.full K N tab),
  (2296, tab.r3625.full K N tab), (2312, tab.r3662.full K N tab), (2327, tab.r3544.full K N tab),
  (2330, tab.r3838.full K N tab), (2362, tab.r3794.full K N tab), (2379, tab.r3615.full K N tab),
  (2381, tab.r3545.full K N tab), (2385, tab.r3674.full K N tab), (2426, tab.r3843.full K N tab),
  (2498, tab.r3596.full K N tab)]

theorem match10_1_ok : (Nat.beq (bitsOf match10_1) match10_1_bits &&
    matchAll (renum K solPerm) (sol.f) match10_1) = true := by
  decide +kernel

theorem match10_1_vanish : RowsVanish bad value match10_1 :=
  ⟨r3701_vanishes, r3703_vanishes, r3800_vanishes, r3679_vanishes, r3719_vanishes, r3714_vanishes,
  r3787_vanishes, r3613_vanishes, r3683_vanishes, r3682_vanishes, r3680_vanishes, r3681_vanishes,
  r3551_vanishes, r3678_vanishes, r3670_vanishes, r3751_vanishes, r3739_vanishes, r3738_vanishes,
  r3737_vanishes, r3554_vanishes, r3790_vanishes, r3668_vanishes, r3808_vanishes, r3700_vanishes,
  r3585_vanishes, r3570_vanishes, r3810_vanishes, r3807_vanishes, r3676_vanishes, r3571_vanishes,
  r3572_vanishes, r3712_vanishes, r3791_vanishes, r3804_vanishes, r3655_vanishes, r3627_vanishes,
  r3568_vanishes, r3566_vanishes, r3677_vanishes, r3549_vanishes, r3617_vanishes, r3541_vanishes,
  r3658_vanishes, r3844_vanishes, r3826_vanishes, r3675_vanishes, r3660_vanishes, r3537_vanishes,
  r3805_vanishes, r3626_vanishes, r3624_vanishes, r3536_vanishes, r3718_vanishes, r3663_vanishes,
  r3625_vanishes, r3662_vanishes, r3544_vanishes, r3838_vanishes, r3794_vanishes, r3615_vanishes,
  r3545_vanishes, r3674_vanishes, r3843_vanishes, r3596_vanishes, trivial⟩

-- the numbers of the certificates in the list `match10_2`
number_text match10_2_bits "
31b600038f00c0000d40d2e8060004100809e00200800008118200000000030000002000020100201c80112800061000
080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match10_2 : List (ℕ × Form) :=
  [(2503, tab.r3661.full K N tab), (2520, tab.r3702.full K N tab), (2525, tab.r3697.full K N tab),
  (2526, tab.r3715.full K N tab), (2543, tab.r3783.full K N tab), (2545, tab.r3723.full K N tab),
  (2548, tab.r3823.full K N tab), (2552, tab.r3665.full K N tab), (2563, tab.r3829.full K N tab),
  (2566, tab.r3825.full K N tab), (2567, tab.r3827.full K N tab), (2568, tab.r3828.full K N tab),
  (2577, tab.r3799.full K N tab), (2588, tab.r3798.full K N tab), (2597, tab.r3841.full K N tab),
  (2617, tab.r3710.full K N tab), (2644, tab.r3623.full K N tab), (2645, tab.r3620.full K N tab),
  (2685, tab.r3694.full K N tab), (2691, tab.r3546.full K N tab), (2692, tab.r3538.full K N tab),
  (2696, tab.r3690.full K N tab), (2703, tab.r3666.full K N tab), (2723, tab.r3696.full K N tab),
  (2733, tab.r3716.full K N tab), (2745, tab.r3779.full K N tab), (2746, tab.r3646.full K N tab),
  (2747, tab.r3644.full K N tab), (2748, tab.r3692.full K N tab), (2751, tab.r3559.full K N tab),
  (2759, tab.r3693.full K N tab), (2768, tab.r3781.full K N tab), (2774, tab.r3775.full K N tab),
  (2789, tab.r3638.full K N tab), (2790, tab.r3640.full K N tab), (2799, tab.r3611.full K N tab),
  (2801, tab.r3610.full K N tab), (2802, tab.r3614.full K N tab), (2803, tab.r3619.full K N tab),
  (2805, tab.r3788.full K N tab), (2808, tab.r3592.full K N tab), (2810, tab.r3565.full K N tab),
  (2811, tab.r3784.full K N tab), (2818, tab.r3622.full K N tab), (2820, tab.r3621.full K N tab),
  (2822, tab.r3616.full K N tab), (2823, tab.r3667.full K N tab), (2842, tab.r3608.full K N tab),
  (2843, tab.r3607.full K N tab), (2852, tab.r3542.full K N tab), (2853, tab.r3769.full K N tab),
  (2854, tab.r3773.full K N tab), (2855, tab.r3768.full K N tab), (2859, tab.r3786.full K N tab),
  (2860, tab.r3561.full K N tab), (2861, tab.r3836.full K N tab), (2877, tab.r3785.full K N tab),
  (2878, tab.r3604.full K N tab), (2880, tab.r3606.full K N tab), (2881, tab.r3766.full K N tab),
  (2883, tab.r3761.full K N tab), (2884, tab.r3762.full K N tab), (2888, tab.r3562.full K N tab),
  (2889, tab.r3564.full K N tab)]

theorem match10_2_ok : (Nat.beq (bitsOf match10_2) match10_2_bits &&
    matchAll (renum K solPerm) (sol.f) match10_2) = true := by
  decide +kernel

theorem match10_2_vanish : RowsVanish bad value match10_2 :=
  ⟨r3661_vanishes, r3702_vanishes, r3697_vanishes, r3715_vanishes, r3783_vanishes, r3723_vanishes,
  r3823_vanishes, r3665_vanishes, r3829_vanishes, r3825_vanishes, r3827_vanishes, r3828_vanishes,
  r3799_vanishes, r3798_vanishes, r3841_vanishes, r3710_vanishes, r3623_vanishes, r3620_vanishes,
  r3694_vanishes, r3546_vanishes, r3538_vanishes, r3690_vanishes, r3666_vanishes, r3696_vanishes,
  r3716_vanishes, r3779_vanishes, r3646_vanishes, r3644_vanishes, r3692_vanishes, r3559_vanishes,
  r3693_vanishes, r3781_vanishes, r3775_vanishes, r3638_vanishes, r3640_vanishes, r3611_vanishes,
  r3610_vanishes, r3614_vanishes, r3619_vanishes, r3788_vanishes, r3592_vanishes, r3565_vanishes,
  r3784_vanishes, r3622_vanishes, r3621_vanishes, r3616_vanishes, r3667_vanishes, r3608_vanishes,
  r3607_vanishes, r3542_vanishes, r3769_vanishes, r3773_vanishes, r3768_vanishes, r3786_vanishes,
  r3561_vanishes, r3836_vanishes, r3785_vanishes, r3604_vanishes, r3606_vanishes, r3766_vanishes,
  r3761_vanishes, r3762_vanishes, r3562_vanishes, r3564_vanishes, trivial⟩

-- the numbers of the certificates in the list `match10_3`
number_text match10_3_bits "
4443420395c497ff3f203000023a0600d1fc0004c0000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match10_3 : List (ℕ × Form) :=
  [(2890, tab.r3563.full K N tab), (2891, tab.r3558.full K N tab), (2894, tab.r3647.full K N tab),
  (2910, tab.r3767.full K N tab), (2911, tab.r3765.full K N tab), (2912, tab.r3609.full K N tab),
  (2913, tab.r3543.full K N tab), (2914, tab.r3758.full K N tab), (2915, tab.r3756.full K N tab),
  (2916, tab.r3771.full K N tab), (2920, tab.r3582.full K N tab), (2922, tab.r3560.full K N tab),
  (2923, tab.r3602.full K N tab), (2933, tab.r3782.full K N tab), (2934, tab.r3778.full K N tab),
  (2941, tab.r3654.full K N tab), (2943, tab.r3651.full K N tab), (2944, tab.r3539.full K N tab),
  (2945, tab.r3639.full K N tab), (2949, tab.r3540.full K N tab), (2968, tab.r3819.full K N tab),
  (2969, tab.r3605.full K N tab), (2977, tab.r3772.full K N tab), (2980, tab.r3842.full K N tab),
  (2981, tab.r3587.full K N tab), (2982, tab.r3599.full K N tab), (2983, tab.r3594.full K N tab),
  (2984, tab.r3597.full K N tab), (2985, tab.r3593.full K N tab), (2988, tab.r3657.full K N tab),
  (2989, tab.r3656.full K N tab), (2990, tab.r3664.full K N tab), (2991, tab.r3650.full K N tab),
  (2992, tab.r3649.full K N tab), (2993, tab.r3598.full K N tab), (2994, tab.r3595.full K N tab),
  (2995, tab.r3653.full K N tab), (2996, tab.r3648.full K N tab), (2997, tab.r3642.full K N tab),
  (2998, tab.r3641.full K N tab), (3000, tab.r3590.full K N tab), (3003, tab.r3645.full K N tab),
  (3006, tab.r3633.full K N tab), (3010, tab.r3635.full K N tab), (3011, tab.r3634.full K N tab),
  (3012, tab.r3631.full K N tab), (3014, tab.r3652.full K N tab), (3016, tab.r3840.full K N tab),
  (3019, tab.r3600.full K N tab), (3020, tab.r3586.full K N tab), (3021, tab.r3576.full K N tab),
  (3029, tab.r3837.full K N tab), (3034, tab.r3588.full K N tab), (3036, tab.r3581.full K N tab),
  (3037, tab.r3820.full K N tab), (3042, tab.r3584.full K N tab), (3046, tab.r3556.full K N tab),
  (3050, tab.r3818.full K N tab)]

theorem match10_3_ok : (Nat.beq (bitsOf match10_3) match10_3_bits &&
    matchAll (renum K solPerm) (sol.f) match10_3) = true := by
  decide +kernel

theorem match10_3_vanish : RowsVanish bad value match10_3 :=
  ⟨r3563_vanishes, r3558_vanishes, r3647_vanishes, r3767_vanishes, r3765_vanishes, r3609_vanishes,
  r3543_vanishes, r3758_vanishes, r3756_vanishes, r3771_vanishes, r3582_vanishes, r3560_vanishes,
  r3602_vanishes, r3782_vanishes, r3778_vanishes, r3654_vanishes, r3651_vanishes, r3539_vanishes,
  r3639_vanishes, r3540_vanishes, r3819_vanishes, r3605_vanishes, r3772_vanishes, r3842_vanishes,
  r3587_vanishes, r3599_vanishes, r3594_vanishes, r3597_vanishes, r3593_vanishes, r3657_vanishes,
  r3656_vanishes, r3664_vanishes, r3650_vanishes, r3649_vanishes, r3598_vanishes, r3595_vanishes,
  r3653_vanishes, r3648_vanishes, r3642_vanishes, r3641_vanishes, r3590_vanishes, r3645_vanishes,
  r3633_vanishes, r3635_vanishes, r3634_vanishes, r3631_vanishes, r3652_vanishes, r3840_vanishes,
  r3600_vanishes, r3586_vanishes, r3576_vanishes, r3837_vanishes, r3588_vanishes, r3581_vanishes,
  r3820_vanishes, r3584_vanishes, r3556_vanishes, r3818_vanishes, trivial⟩

theorem match10 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match10_0_bits match10_1_bits) (Nat.lor match10_2_bits match10_3_bits)) :=
  (((Bits.of_list _ match10_0_ok (match10_0_vanish))).or
    ((Bits.of_list _ match10_1_ok (match10_1_vanish)))).or
    (((Bits.of_list _ match10_2_ok (match10_2_vanish))).or
    ((Bits.of_list _ match10_3_ok (match10_3_vanish))))

end QED.FourLoop.LoopB.NumB.System
