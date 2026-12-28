/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System.Vanish7
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion1
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 7

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System.Vanish7` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match7_0`
number_text match7_0_bits "
80000000180008030200000804400000200008008000000000000007c000d12040000070004c00402000000004000001
00c0000809840c8001200080000000006000200000804400004100280200000000000840000088000000000000000000
0400004000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match7_0 : List (ℕ × Form) :=
  [(38, System.tab.r3257.full System.K N System.tab), (58, System.tab.r3727.full System.K N
  System.tab), (139, System.tab.r3612.full System.K N System.tab), (143, System.tab.r3973.full
  System.K N System.tab), (166, System.tab.r3933.full System.K N System.tab), (171,
  System.tab.r3970.full System.K N System.tab), (217, System.tab.r3450.full System.K N
  System.tab), (227, System.tab.r3860.full System.K N System.tab), (229, System.tab.r3858.full
  System.K N System.tab), (240, System.tab.r3949.full System.K N System.tab), (246,
  System.tab.r3943.full System.K N System.tab), (266, System.tab.r3391.full System.K N
  System.tab), (270, System.tab.r3945.full System.K N System.tab), (279, System.tab.r3898.full
  System.K N System.tab), (301, System.tab.r3333.full System.K N System.tab), (317,
  System.tab.r3285.full System.K N System.tab), (318, System.tab.r3283.full System.K N
  System.tab), (359, System.tab.r3889.full System.K N System.tab), (373, System.tab.r3338.full
  System.K N System.tab), (376, System.tab.r3441.full System.K N System.tab), (391,
  System.tab.r3339.full System.K N System.tab), (394, System.tab.r3452.full System.K N
  System.tab), (395, System.tab.r3451.full System.K N System.tab), (402, System.tab.r3425.full
  System.K N System.tab), (407, System.tab.r3948.full System.K N System.tab), (408,
  System.tab.r3964.full System.K N System.tab), (411, System.tab.r3600.full System.K N
  System.tab), (419, System.tab.r3942.full System.K N System.tab), (438, System.tab.r3624.full
  System.K N System.tab), (439, System.tab.r3620.full System.K N System.tab), (448,
  System.tab.r3950.full System.K N System.tab), (474, System.tab.r3909.full System.K N
  System.tab), (509, System.tab.r3380.full System.K N System.tab), (518, System.tab.r3370.full
  System.K N System.tab), (530, System.tab.r3686.full System.K N System.tab), (531,
  System.tab.r3684.full System.K N System.tab), (534, System.tab.r3842.full System.K N
  System.tab), (548, System.tab.r3449.full System.K N System.tab), (549, System.tab.r3447.full
  System.K N System.tab), (550, System.tab.r3444.full System.K N System.tab), (574,
  System.tab.r3442.full System.K N System.tab), (581, System.tab.r3455.full System.K N
  System.tab), (584, System.tab.r3433.full System.K N System.tab), (588, System.tab.r3609.full
  System.K N System.tab), (590, System.tab.r3603.full System.K N System.tab), (591,
  System.tab.r3586.full System.K N System.tab), (606, System.tab.r3965.full System.K N
  System.tab), (607, System.tab.r3959.full System.K N System.tab), (608, System.tab.r3585.full
  System.K N System.tab), (609, System.tab.r3583.full System.K N System.tab), (610,
  System.tab.r3598.full System.K N System.tab), (671, System.tab.r3880.full System.K N
  System.tab), (683, System.tab.r3263.full System.K N System.tab), (701, System.tab.r3468.full
  System.K N System.tab), (726, System.tab.r3281.full System.K N System.tab), (730,
  System.tab.r3286.full System.K N System.tab), (739, System.tab.r3284.full System.K N
  System.tab), (761, System.tab.r3371.full System.K N System.tab), (768, System.tab.r3448.full
  System.K N System.tab), (769, System.tab.r3446.full System.K N System.tab), (779,
  System.tab.r3445.full System.K N System.tab), (795, System.tab.r3856.full System.K N
  System.tab), (796, System.tab.r3855.full System.K N System.tab), (831, System.tab.r3374.full
  System.K N System.tab)]

theorem match7_0_ok : (Nat.beq (bitsOf match7_0) match7_0_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match7_0) = true := by
  decide +kernel

theorem match7_0_vanish : RowsVanish bad System.value match7_0 :=
  ⟨System.r3257_vanishes, System.r3727_vanishes, System.r3612_vanishes, System.r3973_vanishes,
  System.r3933_vanishes, System.r3970_vanishes, System.r3450_vanishes, System.r3860_vanishes,
  System.r3858_vanishes, System.r3949_vanishes, System.r3943_vanishes, System.r3391_vanishes,
  System.r3945_vanishes, System.r3898_vanishes, System.r3333_vanishes, System.r3285_vanishes,
  System.r3283_vanishes, System.r3889_vanishes, System.r3338_vanishes, System.r3441_vanishes,
  System.r3339_vanishes, System.r3452_vanishes, System.r3451_vanishes, System.r3425_vanishes,
  System.r3948_vanishes, System.r3964_vanishes, System.r3600_vanishes, System.r3942_vanishes,
  System.r3624_vanishes, System.r3620_vanishes, System.r3950_vanishes, System.r3909_vanishes,
  System.r3380_vanishes, System.r3370_vanishes, System.r3686_vanishes, System.r3684_vanishes,
  System.r3842_vanishes, System.r3449_vanishes, System.r3447_vanishes, System.r3444_vanishes,
  System.r3442_vanishes, System.r3455_vanishes, System.r3433_vanishes, System.r3609_vanishes,
  System.r3603_vanishes, System.r3586_vanishes, System.r3965_vanishes, System.r3959_vanishes,
  System.r3585_vanishes, System.r3583_vanishes, System.r3598_vanishes, System.r3880_vanishes,
  System.r3263_vanishes, System.r3468_vanishes, System.r3281_vanishes, System.r3286_vanishes,
  System.r3284_vanishes, System.r3371_vanishes, System.r3448_vanishes, System.r3446_vanishes,
  System.r3445_vanishes, System.r3856_vanishes, System.r3855_vanishes, System.r3374_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match7_1`
number_text match7_1_bits "
a8040023000427e82001c0000040000330000001234000004014000210100000000a78e8000000048000488000000000
0040000010000002c0000000001070000060024000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match7_1 : List (ℕ × Form) :=
  [(834, System.tab.r3957.full System.K N System.tab), (837, System.tab.r3587.full System.K N
  System.tab), (849, System.tab.r3599.full System.K N System.tab), (850, System.tab.r3597.full
  System.K N System.tab), (872, System.tab.r3791.full System.K N System.tab), (873,
  System.tab.r3786.full System.K N System.tab), (874, System.tab.r3768.full System.K N
  System.tab), (880, System.tab.r3721.full System.K N System.tab), (922, System.tab.r3886.full
  System.K N System.tab), (923, System.tab.r3884.full System.K N System.tab), (925,
  System.tab.r3347.full System.K N System.tab), (952, System.tab.r3665.full System.K N
  System.tab), (978, System.tab.r3288.full System.K N System.tab), (1027, System.tab.r3787.full
  System.K N System.tab), (1031, System.tab.r3373.full System.K N System.tab), (1034,
  System.tab.r3621.full System.K N System.tab), (1051, System.tab.r3379.full System.K N
  System.tab), (1054, System.tab.r3364.full System.K N System.tab), (1087, System.tab.r3383.full
  System.K N System.tab), (1089, System.tab.r3963.full System.K N System.tab), (1090,
  System.tab.r3296.full System.K N System.tab), (1091, System.tab.r3377.full System.K N
  System.tab), (1095, System.tab.r3316.full System.K N System.tab), (1096, System.tab.r3295.full
  System.K N System.tab), (1097, System.tab.r3293.full System.K N System.tab), (1098,
  System.tab.r3292.full System.K N System.tab), (1101, System.tab.r3944.full System.K N
  System.tab), (1103, System.tab.r3294.full System.K N System.tab), (1136, System.tab.r3718.full
  System.K N System.tab), (1144, System.tab.r3951.full System.K N System.tab), (1149,
  System.tab.r3525.full System.K N System.tab), (1166, System.tab.r3728.full System.K N
  System.tab), (1168, System.tab.r3726.full System.K N System.tab), (1178, System.tab.r3890.full
  System.K N System.tab), (1202, System.tab.r3662.full System.K N System.tab), (1204,
  System.tab.r3755.full System.K N System.tab), (1205, System.tab.r3754.full System.K N
  System.tab), (1209, System.tab.r3477.full System.K N System.tab), (1212, System.tab.r3910.full
  System.K N System.tab), (1240, System.tab.r3230.full System.K N System.tab), (1241,
  System.tab.r3229.full System.K N System.tab), (1244, System.tab.r3227.full System.K N
  System.tab), (1245, System.tab.r3226.full System.K N System.tab), (1266, System.tab.r3499.full
  System.K N System.tab), (1290, System.tab.r3368.full System.K N System.tab), (1291,
  System.tab.r3366.full System.K N System.tab), (1292, System.tab.r3365.full System.K N
  System.tab), (1305, System.tab.r3498.full System.K N System.tab), (1311, System.tab.r3500.full
  System.K N System.tab), (1313, System.tab.r3574.full System.K N System.tab), (1314,
  System.tab.r3608.full System.K N System.tab), (1315, System.tab.r3610.full System.K N
  System.tab), (1316, System.tab.r3602.full System.K N System.tab), (1317, System.tab.r3580.full
  System.K N System.tab), (1318, System.tab.r3601.full System.K N System.tab), (1321,
  System.tab.r3502.full System.K N System.tab), (1326, System.tab.r3492.full System.K N
  System.tab), (1340, System.tab.r3596.full System.K N System.tab), (1341, System.tab.r3595.full
  System.K N System.tab), (1345, System.tab.r3729.full System.K N System.tab), (1358,
  System.tab.r3495.full System.K N System.tab), (1367, System.tab.r3895.full System.K N
  System.tab), (1369, System.tab.r3372.full System.K N System.tab), (1371, System.tab.r3400.full
  System.K N System.tab)]

theorem match7_1_ok : (Nat.beq (bitsOf match7_1) match7_1_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match7_1) = true := by
  decide +kernel

theorem match7_1_vanish : RowsVanish bad System.value match7_1 :=
  ⟨System.r3957_vanishes, System.r3587_vanishes, System.r3599_vanishes, System.r3597_vanishes,
  System.r3791_vanishes, System.r3786_vanishes, System.r3768_vanishes, System.r3721_vanishes,
  System.r3886_vanishes, System.r3884_vanishes, System.r3347_vanishes, System.r3665_vanishes,
  System.r3288_vanishes, System.r3787_vanishes, System.r3373_vanishes, System.r3621_vanishes,
  System.r3379_vanishes, System.r3364_vanishes, System.r3383_vanishes, System.r3963_vanishes,
  System.r3296_vanishes, System.r3377_vanishes, System.r3316_vanishes, System.r3295_vanishes,
  System.r3293_vanishes, System.r3292_vanishes, System.r3944_vanishes, System.r3294_vanishes,
  System.r3718_vanishes, System.r3951_vanishes, System.r3525_vanishes, System.r3728_vanishes,
  System.r3726_vanishes, System.r3890_vanishes, System.r3662_vanishes, System.r3755_vanishes,
  System.r3754_vanishes, System.r3477_vanishes, System.r3910_vanishes, System.r3230_vanishes,
  System.r3229_vanishes, System.r3227_vanishes, System.r3226_vanishes, System.r3499_vanishes,
  System.r3368_vanishes, System.r3366_vanishes, System.r3365_vanishes, System.r3498_vanishes,
  System.r3500_vanishes, System.r3574_vanishes, System.r3608_vanishes, System.r3610_vanishes,
  System.r3602_vanishes, System.r3580_vanishes, System.r3601_vanishes, System.r3502_vanishes,
  System.r3492_vanishes, System.r3596_vanishes, System.r3595_vanishes, System.r3729_vanishes,
  System.r3495_vanishes, System.r3895_vanishes, System.r3372_vanishes, System.r3400_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match7_2`
number_text match7_2_bits "
100000008000000000000000000000000000102042000002000000004000000080010000318002020000000000000000
0000000004023c0000004000002000000044000000022000000000400000000100400006600000100001000001c80000
1e03000000000000000000400001d1060000018000004c90000000000200000010000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match7_2 : List (ℕ × Form) :=
  [(1372, System.tab.r3397.full System.K N System.tab), (1401, System.tab.r3535.full System.K N
  System.tab), (1444, System.tab.r3272.full System.K N System.tab), (1447, System.tab.r3533.full
  System.K N System.tab), (1450, System.tab.r3497.full System.K N System.tab), (1451,
  System.tab.r3494.full System.K N System.tab), (1454, System.tab.r3772.full System.K N
  System.tab), (1479, System.tab.r3666.full System.K N System.tab), (1480, System.tab.r3663.full
  System.K N System.tab), (1505, System.tab.r3349.full System.K N System.tab), (1506,
  System.tab.r3881.full System.K N System.tab), (1512, System.tab.r3348.full System.K N
  System.tab), (1516, System.tab.r3904.full System.K N System.tab), (1518, System.tab.r3900.full
  System.K N System.tab), (1519, System.tab.r3901.full System.K N System.tab), (1520,
  System.tab.r3896.full System.K N System.tab), (1542, System.tab.r3476.full System.K N
  System.tab), (1616, System.tab.r3573.full System.K N System.tab), (1617, System.tab.r3576.full
  System.K N System.tab), (1625, System.tab.r3545.full System.K N System.tab), (1626,
  System.tab.r3517.full System.K N System.tab), (1627, System.tab.r3544.full System.K N
  System.tab), (1628, System.tab.r3530.full System.K N System.tab), (1651, System.tab.r3267.full
  System.K N System.tab), (1654, System.tab.r3893.full System.K N System.tab), (1655,
  System.tab.r3885.full System.K N System.tab), (1656, System.tab.r3883.full System.K N
  System.tab), (1680, System.tab.r3269.full System.K N System.tab), (1700, System.tab.r3902.full
  System.K N System.tab), (1725, System.tab.r3396.full System.K N System.tab), (1726,
  System.tab.r3394.full System.K N System.tab), (1729, System.tab.r3399.full System.K N
  System.tab), (1730, System.tab.r3398.full System.K N System.tab), (1750, System.tab.r3274.full
  System.K N System.tab), (1760, System.tab.r3469.full System.K N System.tab), (1798,
  System.tab.r3504.full System.K N System.tab), (1837, System.tab.r3540.full System.K N
  System.tab), (1841, System.tab.r3536.full System.K N System.tab), (1874, System.tab.r3395.full
  System.K N System.tab), (1878, System.tab.r3393.full System.K N System.tab), (1909,
  System.tab.r3571.full System.K N System.tab), (1934, System.tab.r3730.full System.K N
  System.tab), (1962, System.tab.r3479.full System.K N System.tab), (1963, System.tab.r3465.full
  System.K N System.tab), (1964, System.tab.r3474.full System.K N System.tab), (1965,
  System.tab.r3471.full System.K N System.tab), (1969, System.tab.r3472.full System.K N
  System.tab), (1978, System.tab.r3467.full System.K N System.tab), (2081, System.tab.r3475.full
  System.K N System.tab), (2089, System.tab.r3242.full System.K N System.tab), (2103,
  System.tab.r3539.full System.K N System.tab), (2104, System.tab.r3520.full System.K N
  System.tab), (2108, System.tab.r3777.full System.K N System.tab), (2109, System.tab.r3776.full
  System.K N System.tab), (2128, System.tab.r3732.full System.K N System.tab), (2143,
  System.tab.r3534.full System.K N System.tab), (2174, System.tab.r3478.full System.K N
  System.tab), (2209, System.tab.r3241.full System.K N System.tab), (2233, System.tab.r3661.full
  System.K N System.tab), (2238, System.tab.r3934.full System.K N System.tab), (2245,
  System.tab.r3879.full System.K N System.tab), (2252, System.tab.r3273.full System.K N
  System.tab), (2367, System.tab.r3470.full System.K N System.tab), (2396, System.tab.r3903.full
  System.K N System.tab)]

theorem match7_2_ok : (Nat.beq (bitsOf match7_2) match7_2_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match7_2) = true := by
  decide +kernel

theorem match7_2_vanish : RowsVanish bad System.value match7_2 :=
  ⟨System.r3397_vanishes, System.r3535_vanishes, System.r3272_vanishes, System.r3533_vanishes,
  System.r3497_vanishes, System.r3494_vanishes, System.r3772_vanishes, System.r3666_vanishes,
  System.r3663_vanishes, System.r3349_vanishes, System.r3881_vanishes, System.r3348_vanishes,
  System.r3904_vanishes, System.r3900_vanishes, System.r3901_vanishes, System.r3896_vanishes,
  System.r3476_vanishes, System.r3573_vanishes, System.r3576_vanishes, System.r3545_vanishes,
  System.r3517_vanishes, System.r3544_vanishes, System.r3530_vanishes, System.r3267_vanishes,
  System.r3893_vanishes, System.r3885_vanishes, System.r3883_vanishes, System.r3269_vanishes,
  System.r3902_vanishes, System.r3396_vanishes, System.r3394_vanishes, System.r3399_vanishes,
  System.r3398_vanishes, System.r3274_vanishes, System.r3469_vanishes, System.r3504_vanishes,
  System.r3540_vanishes, System.r3536_vanishes, System.r3395_vanishes, System.r3393_vanishes,
  System.r3571_vanishes, System.r3730_vanishes, System.r3479_vanishes, System.r3465_vanishes,
  System.r3474_vanishes, System.r3471_vanishes, System.r3472_vanishes, System.r3467_vanishes,
  System.r3475_vanishes, System.r3242_vanishes, System.r3539_vanishes, System.r3520_vanishes,
  System.r3777_vanishes, System.r3776_vanishes, System.r3732_vanishes, System.r3534_vanishes,
  System.r3478_vanishes, System.r3241_vanishes, System.r3661_vanishes, System.r3934_vanishes,
  System.r3879_vanishes, System.r3273_vanishes, System.r3470_vanishes, System.r3903_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match7_3`
number_text match7_3_bits "
5ffff8000000020000000000000000000000000010000000000000000000000100000000000000400000000000000204
000000000000000000108000800000080000800000000004000000000100000000000000000000000000000008000000
142009e00001000000000001581400000000200000000000000000000000000000000000800000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match7_3 : List (ℕ × Form) :=
  [(2399, System.tab.r3906.full System.K N System.tab), (2541, System.tab.r3575.full System.K N
  System.tab), (2578, System.tab.r3291.full System.K N System.tab), (2580, System.tab.r3969.full
  System.K N System.tab), (2587, System.tab.r3529.full System.K N System.tab), (2588,
  System.tab.r3521.full System.K N System.tab), (2590, System.tab.r3513.full System.K N
  System.tab), (2592, System.tab.r3519.full System.K N System.tab), (2640, System.tab.r3253.full
  System.K N System.tab), (2661, System.tab.r3531.full System.K N System.tab), (2662,
  System.tab.r3528.full System.K N System.tab), (2663, System.tab.r3720.full System.K N
  System.tab), (2664, System.tab.r3722.full System.K N System.tab), (2667, System.tab.r3538.full
  System.K N System.tab), (2677, System.tab.r3887.full System.K N System.tab), (2682,
  System.tab.r3266.full System.K N System.tab), (2684, System.tab.r3878.full System.K N
  System.tab), (2715, System.tab.r3897.full System.K N System.tab), (2840, System.tab.r3715.full
  System.K N System.tab), (2882, System.tab.r3243.full System.K N System.tab), (2927,
  System.tab.r3516.full System.K N System.tab), (2947, System.tab.r3524.full System.K N
  System.tab), (2975, System.tab.r3894.full System.K N System.tab), (2991, System.tab.r3532.full
  System.K N System.tab), (2996, System.tab.r3523.full System.K N System.tab), (3074,
  System.tab.r3543.full System.K N System.tab), (3081, System.tab.r3514.full System.K N
  System.tab), (3142, System.tab.r3250.full System.K N System.tab), (3200, System.tab.r3584.full
  System.K N System.tab), (3292, System.tab.r3282.full System.K N System.tab), (3401,
  System.tab.r3716.full System.K N System.tab), (3435, System.tab.r3390.full System.K N
  System.tab), (3436, System.tab.r3392.full System.K N System.tab), (3437, System.tab.r3496.full
  System.K N System.tab), (3438, System.tab.r3589.full System.K N System.tab), (3439,
  System.tab.r3590.full System.K N System.tab), (3440, System.tab.r3605.full System.K N
  System.tab), (3441, System.tab.r3731.full System.K N System.tab), (3442, System.tab.r3882.full
  System.K N System.tab), (3443, System.tab.r3888.full System.K N System.tab), (3444,
  System.tab.r3946.full System.K N System.tab), (3445, System.tab.r3947.full System.K N
  System.tab), (3446, System.tab.r3952.full System.K N System.tab), (3447, System.tab.r3953.full
  System.K N System.tab), (3448, System.tab.r3954.full System.K N System.tab), (3449,
  System.tab.r3955.full System.K N System.tab), (3450, System.tab.r3968.full System.K N
  System.tab), (3451, System.tab.r3962.full System.K N System.tab), (3452, System.tab.r3971.full
  System.K N System.tab), (3454, System.tab.r3972.full System.K N System.tab)]

theorem match7_3_ok : (Nat.beq (bitsOf match7_3) match7_3_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match7_3) = true := by
  decide +kernel

theorem match7_3_vanish : RowsVanish bad System.value match7_3 :=
  ⟨System.r3906_vanishes, System.r3575_vanishes, System.r3291_vanishes, System.r3969_vanishes,
  System.r3529_vanishes, System.r3521_vanishes, System.r3513_vanishes, System.r3519_vanishes,
  System.r3253_vanishes, System.r3531_vanishes, System.r3528_vanishes, System.r3720_vanishes,
  System.r3722_vanishes, System.r3538_vanishes, System.r3887_vanishes, System.r3266_vanishes,
  System.r3878_vanishes, System.r3897_vanishes, System.r3715_vanishes, System.r3243_vanishes,
  System.r3516_vanishes, System.r3524_vanishes, System.r3894_vanishes, System.r3532_vanishes,
  System.r3523_vanishes, System.r3543_vanishes, System.r3514_vanishes, System.r3250_vanishes,
  System.r3584_vanishes, System.r3282_vanishes, System.r3716_vanishes, System.r3390_vanishes,
  System.r3392_vanishes, System.r3496_vanishes, System.r3589_vanishes, System.r3590_vanishes,
  System.r3605_vanishes, System.r3731_vanishes, System.r3882_vanishes, System.r3888_vanishes,
  System.r3946_vanishes, System.r3947_vanishes, System.r3952_vanishes, System.r3953_vanishes,
  System.r3954_vanishes, System.r3955_vanishes, System.r3968_vanishes, System.r3962_vanishes,
  System.r3971_vanishes, System.r3972_vanishes, trivial⟩

theorem match7 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match7_0_bits match7_1_bits) (Nat.lor match7_2_bits match7_3_bits)) :=
  (((Bits.of_portion portion1 _ match7_0_ok (match7_0_vanish))).or
    ((Bits.of_portion portion1 _ match7_1_ok (match7_1_vanish)))).or
    (((Bits.of_portion portion1 _ match7_2_ok (match7_2_vanish))).or
    ((Bits.of_portion portion1 _ match7_3_ok (match7_3_vanish))))

end QED.FourLoop.LoopC.NumC.Solution
