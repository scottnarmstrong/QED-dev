/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Vanish1
public import QED.FourLoop.LoopB.NumB.System.SolData
public import QED.FourLoop.LoopB.RenumberText
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 1

The stored forms are those of the certificates of the file `Vanish1` in the new order of the
columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match1_0`
number_text match1_0_bits "
818021806019165c0084c7840008040000000000008000000b30038c006802902000010c2000000000880000000003a0
0000200158000000000000044000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match1_0 : List (ℕ × Form) :=
  [(14, tab.r826.full K N tab), (18, tab.r789.full K N tab), (75, tab.r781.full K N tab), (76,
  tab.r791.full K N tab), (78, tab.r753.full K N tab), (80, tab.r666.full K N tab), (93,
  tab.r648.full K N tab), (117, tab.r693.full K N tab), (119, tab.r580.full K N tab), (120,
  tab.r581.full K N tab), (121, tab.r795.full K N tab), (163, tab.r533.full K N tab), (167,
  tab.r671.full K N tab), (205, tab.r659.full K N tab), (210, tab.r658.full K N tab), (211,
  tab.r562.full K N tab), (216, tab.r618.full K N tab), (237, tab.r491.full K N tab), (244,
  tab.r485.full K N tab), (247, tab.r497.full K N tab), (249, tab.r498.full K N tab), (259,
  tab.r608.full K N tab), (261, tab.r605.full K N tab), (262, tab.r603.full K N tab), (274,
  tab.r843.full K N tab), (275, tab.r839.full K N tab), (279, tab.r817.full K N tab), (280,
  tab.r816.full K N tab), (281, tab.r780.full K N tab), (292, tab.r559.full K N tab), (293,
  tab.r549.full K N tab), (296, tab.r706.full K N tab), (297, tab.r703.full K N tab), (299,
  tab.r547.full K N tab), (327, tab.r721.full K N tab), (378, tab.r655.full K N tab), (387,
  tab.r616.full K N tab), (402, tab.r529.full K N tab), (407, tab.r448.full K N tab), (408,
  tab.r481.full K N tab), (409, tab.r483.full K N tab), (410, tab.r482.full K N tab), (414,
  tab.r500.full K N tab), (415, tab.r499.full K N tab), (418, tab.r613.full K N tab), (423,
  tab.r656.full K N tab), (434, tab.r503.full K N tab), (435, tab.r507.full K N tab), (436,
  tab.r512.full K N tab), (438, tab.r510.full K N tab), (441, tab.r633.full K N tab), (442,
  tab.r635.full K N tab), (444, tab.r769.full K N tab), (448, tab.r733.full K N tab), (451,
  tab.r738.full K N tab), (452, tab.r609.full K N tab), (461, tab.r536.full K N tab), (462,
  tab.r601.full K N tab), (471, tab.r460.full K N tab), (472, tab.r458.full K N tab), (477,
  tab.r768.full K N tab), (487, tab.r751.full K N tab), (488, tab.r511.full K N tab), (495,
  tab.r467.full K N tab)]

theorem match1_0_ok : (Nat.beq (bitsOf match1_0) match1_0_bits &&
    matchAll (renum K solPerm) (sol.f) match1_0) = true := by
  decide +kernel

theorem match1_0_vanish : RowsVanish bad value match1_0 :=
  ⟨r826_vanishes, r789_vanishes, r781_vanishes, r791_vanishes, r753_vanishes, r666_vanishes,
  r648_vanishes, r693_vanishes, r580_vanishes, r581_vanishes, r795_vanishes, r533_vanishes,
  r671_vanishes, r659_vanishes, r658_vanishes, r562_vanishes, r618_vanishes, r491_vanishes,
  r485_vanishes, r497_vanishes, r498_vanishes, r608_vanishes, r605_vanishes, r603_vanishes,
  r843_vanishes, r839_vanishes, r817_vanishes, r816_vanishes, r780_vanishes, r559_vanishes,
  r549_vanishes, r706_vanishes, r703_vanishes, r547_vanishes, r721_vanishes, r655_vanishes,
  r616_vanishes, r529_vanishes, r448_vanishes, r481_vanishes, r483_vanishes, r482_vanishes,
  r500_vanishes, r499_vanishes, r613_vanishes, r656_vanishes, r503_vanishes, r507_vanishes,
  r512_vanishes, r510_vanishes, r633_vanishes, r635_vanishes, r769_vanishes, r733_vanishes,
  r738_vanishes, r609_vanishes, r536_vanishes, r601_vanishes, r460_vanishes, r458_vanishes,
  r768_vanishes, r751_vanishes, r511_vanishes, r467_vanishes, trivial⟩

-- the numbers of the certificates in the list `match1_1`
number_text match1_1_bits "
340c04040040000000803c1000000020600000001201800b04000000000038000000000880105c0200c0400038883401
1004020005000007f0000000700200000000000000000000000000000000000000000000000000000000000000000000
00000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match1_1 : List (ℕ × Form) :=
  [(509, tab.r687.full K N tab), (520, tab.r707.full K N tab), (521, tab.r701.full K N tab), (522,
  tab.r708.full K N tab), (552, tab.r525.full K N tab), (553, tab.r527.full K N tab), (554,
  tab.r515.full K N tab), (555, tab.r461.full K N tab), (556, tab.r720.full K N tab), (557,
  tab.r730.full K N tab), (558, tab.r735.full K N tab), (580, tab.r686.full K N tab), (582,
  tab.r546.full K N tab), (597, tab.r615.full K N tab), (606, tab.r524.full K N tab), (616,
  tab.r731.full K N tab), (620, tab.r833.full K N tab), (630, tab.r590.full K N tab), (632,
  tab.r763.full K N tab), (633, tab.r761.full K N tab), (639, tab.r602.full K N tab), (643,
  tab.r535.full K N tab), (647, tab.r779.full K N tab), (648, tab.r729.full K N tab), (649,
  tab.r725.full K N tab), (666, tab.r606.full K N tab), (674, tab.r456.full K N tab), (675,
  tab.r454.full K N tab), (685, tab.r777.full K N tab), (694, tab.r810.full K N tab), (695,
  tab.r556.full K N tab), (696, tab.r557.full K N tab), (698, tab.r798.full K N tab), (704,
  tab.r638.full K N tab), (715, tab.r508.full K N tab), (719, tab.r555.full K N tab), (759,
  tab.r531.full K N tab), (760, tab.r517.full K N tab), (761, tab.r518.full K N tab), (806,
  tab.r591.full K N tab), (812, tab.r723.full K N tab), (813, tab.r724.full K N tab), (815,
  tab.r588.full K N tab), (827, tab.r778.full K N tab), (828, tab.r774.full K N tab), (837,
  tab.r526.full K N tab), (840, tab.r611.full K N tab), (873, tab.r750.full K N tab), (874,
  tab.r746.full K N tab), (881, tab.r561.full K N tab), (912, tab.r631.full K N tab), (918,
  tab.r698.full K N tab), (919, tab.r711.full K N tab), (920, tab.r704.full K N tab), (921,
  tab.r702.full K N tab), (931, tab.r831.full K N tab), (962, tab.r841.full K N tab), (974,
  tab.r582.full K N tab), (982, tab.r757.full K N tab), (990, tab.r453.full K N tab), (991,
  tab.r812.full K N tab), (998, tab.r597.full K N tab), (1000, tab.r629.full K N tab), (1001,
  tab.r632.full K N tab)]

theorem match1_1_ok : (Nat.beq (bitsOf match1_1) match1_1_bits &&
    matchAll (renum K solPerm) (sol.f) match1_1) = true := by
  decide +kernel

theorem match1_1_vanish : RowsVanish bad value match1_1 :=
  ⟨r687_vanishes, r707_vanishes, r701_vanishes, r708_vanishes, r525_vanishes, r527_vanishes,
  r515_vanishes, r461_vanishes, r720_vanishes, r730_vanishes, r735_vanishes, r686_vanishes,
  r546_vanishes, r615_vanishes, r524_vanishes, r731_vanishes, r833_vanishes, r590_vanishes,
  r763_vanishes, r761_vanishes, r602_vanishes, r535_vanishes, r779_vanishes, r729_vanishes,
  r725_vanishes, r606_vanishes, r456_vanishes, r454_vanishes, r777_vanishes, r810_vanishes,
  r556_vanishes, r557_vanishes, r798_vanishes, r638_vanishes, r508_vanishes, r555_vanishes,
  r531_vanishes, r517_vanishes, r518_vanishes, r591_vanishes, r723_vanishes, r724_vanishes,
  r588_vanishes, r778_vanishes, r774_vanishes, r526_vanishes, r611_vanishes, r750_vanishes,
  r746_vanishes, r561_vanishes, r631_vanishes, r698_vanishes, r711_vanishes, r704_vanishes,
  r702_vanishes, r831_vanishes, r841_vanishes, r582_vanishes, r757_vanishes, r453_vanishes,
  r812_vanishes, r597_vanishes, r629_vanishes, r632_vanishes, trivial⟩

-- the numbers of the certificates in the list `match1_2`
number_text match1_2_bits "
80000000408000008200200021a00e04000000e0dc0100001021f00018100040f6820600000020000005204882000000
580068000000080004000000042002040000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match1_2 : List (ℕ × Form) :=
  [(1002, tab.r679.full K N tab), (1009, tab.r521.full K N tab), (1021, tab.r651.full K N tab),
  (1026, tab.r650.full K N tab), (1058, tab.r832.full K N tab), (1075, tab.r630.full K N tab),
  (1107, tab.r530.full K N tab), (1109, tab.r684.full K N tab), (1110, tab.r683.full K N tab),
  (1123, tab.r813.full K N tab), (1124, tab.r675.full K N tab), (1126, tab.r506.full K N tab),
  (1153, tab.r513.full K N tab), (1159, tab.r747.full K N tab), (1163, tab.r552.full K N tab),
  (1166, tab.r764.full K N tab), (1173, tab.r625.full K N tab), (1176, tab.r842.full K N tab),
  (1178, tab.r838.full K N tab), (1205, tab.r793.full K N tab), (1233, tab.r522.full K N tab),
  (1234, tab.r728.full K N tab), (1241, tab.r532.full K N tab), (1247, tab.r719.full K N tab),
  (1249, tab.r715.full K N tab), (1250, tab.r714.full K N tab), (1252, tab.r674.full K N tab),
  (1253, tab.r756.full K N tab), (1254, tab.r680.full K N tab), (1255, tab.r678.full K N tab),
  (1262, tab.r626.full K N tab), (1276, tab.r669.full K N tab), (1283, tab.r749.full K N tab),
  (1284, tab.r748.full K N tab), (1300, tab.r705.full K N tab), (1301, tab.r775.full K N tab),
  (1302, tab.r709.full K N tab), (1303, tab.r710.full K N tab), (1304, tab.r696.full K N tab),
  (1309, tab.r585.full K N tab), (1316, tab.r676.full K N tab), (1336, tab.r695.full K N tab),
  (1346, tab.r765.full K N tab), (1347, tab.r766.full K N tab), (1348, tab.r726.full K N tab),
  (1350, tab.r589.full K N tab), (1351, tab.r586.full K N tab), (1357, tab.r776.full K N tab),
  (1358, tab.r672.full K N tab), (1359, tab.r716.full K N tab), (1386, tab.r834.full K N tab),
  (1393, tab.r814.full K N tab), (1394, tab.r808.full K N tab), (1395, tab.r811.full K N tab),
  (1405, tab.r550.full K N tab), (1407, tab.r554.full K N tab), (1408, tab.r553.full K N tab),
  (1413, tab.r594.full K N tab), (1429, tab.r824.full K N tab), (1441, tab.r767.full K N tab),
  (1447, tab.r681.full K N tab), (1471, tab.r745.full K N tab), (1478, tab.r773.full K N tab),
  (1511, tab.r743.full K N tab)]

theorem match1_2_ok : (Nat.beq (bitsOf match1_2) match1_2_bits &&
    matchAll (renum K solPerm) (sol.f) match1_2) = true := by
  decide +kernel

theorem match1_2_vanish : RowsVanish bad value match1_2 :=
  ⟨r679_vanishes, r521_vanishes, r651_vanishes, r650_vanishes, r832_vanishes, r630_vanishes,
  r530_vanishes, r684_vanishes, r683_vanishes, r813_vanishes, r675_vanishes, r506_vanishes,
  r513_vanishes, r747_vanishes, r552_vanishes, r764_vanishes, r625_vanishes, r842_vanishes,
  r838_vanishes, r793_vanishes, r522_vanishes, r728_vanishes, r532_vanishes, r719_vanishes,
  r715_vanishes, r714_vanishes, r674_vanishes, r756_vanishes, r680_vanishes, r678_vanishes,
  r626_vanishes, r669_vanishes, r749_vanishes, r748_vanishes, r705_vanishes, r775_vanishes,
  r709_vanishes, r710_vanishes, r696_vanishes, r585_vanishes, r676_vanishes, r695_vanishes,
  r765_vanishes, r766_vanishes, r726_vanishes, r589_vanishes, r586_vanishes, r776_vanishes,
  r672_vanishes, r716_vanishes, r834_vanishes, r814_vanishes, r808_vanishes, r811_vanishes,
  r550_vanishes, r554_vanishes, r553_vanishes, r594_vanishes, r824_vanishes, r767_vanishes,
  r681_vanishes, r745_vanishes, r773_vanishes, r743_vanishes, trivial⟩

-- the numbers of the certificates in the list `match1_3`
number_text match1_3_bits "
201000000000000000000000000000000100000001100000000000000000000000000000000080000000000000040000
000000000000100000000000000000000000000000200000000000000000010000000000000000000000000000000000
000000000000000500000000000000000000000000000000000000000000000000010001003300000000020000000000
0008203000040000000001000000000b8000800200034000004100000201008000300000200280180000000302800a40
083060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0"

/-- Certificates with the numbers of their relations. -/
noncomputable def match1_3 : List (ℕ × Form) :=
  [(1521, tab.r727.full K N tab), (1522, tab.r722.full K N tab), (1528, tab.r762.full K N tab),
  (1529, tab.r758.full K N tab), (1535, tab.r523.full K N tab), (1546, tab.r809.full K N tab),
  (1549, tab.r806.full K N tab), (1551, tab.r688.full K N tab), (1563, tab.r690.full K N tab),
  (1565, tab.r689.full K N tab), (1572, tab.r502.full K N tab), (1573, tab.r772.full K N tab),
  (1607, tab.r759.full K N tab), (1608, tab.r760.full K N tab), (1619, tab.r771.full K N tab),
  (1621, tab.r699.full K N tab), (1633, tab.r595.full K N tab), (1656, tab.r697.full K N tab),
  (1657, tab.r593.full K N tab), (1675, tab.r804.full K N tab), (1684, tab.r520.full K N tab),
  (1693, tab.r572.full K N tab), (1716, tab.r829.full K N tab), (1722, tab.r668.full K N tab),
  (1746, tab.r718.full K N tab), (1748, tab.r670.full K N tab), (1749, tab.r742.full K N tab),
  (1765, tab.r792.full K N tab), (1779, tab.r754.full K N tab), (1795, tab.r803.full K N tab),
  (1796, tab.r801.full K N tab), (1797, tab.r800.full K N tab), (1799, tab.r788.full K N tab),
  (1836, tab.r534.full K N tab), (1878, tab.r639.full K N tab), (1896, tab.r794.full K N tab),
  (1897, tab.r790.full K N tab), (1905, tab.r828.full K N tab), (1911, tab.r830.full K N tab),
  (1965, tab.r677.full K N tab), (2004, tab.r802.full K N tab), (2005, tab.r799.full K N tab),
  (2008, tab.r796.full K N tab), (2009, tab.r744.full K N tab), (2020, tab.r805.full K N tab),
  (2036, tab.r797.full K N tab), (2244, tab.r840.full K N tab), (2246, tab.r600.full K N tab),
  (2444, tab.r691.full K N tab), (2521, tab.r484.full K N tab), (2640, tab.r770.full K N tab),
  (2710, tab.r827.full K N tab), (2771, tab.r700.full K N tab), (2904, tab.r815.full K N tab),
  (2908, tab.r558.full K N tab), (2940, tab.r598.full K N tab), (3064, tab.r459.full K N tab),
  (3073, tab.r462.full K N tab)]

theorem match1_3_ok : (Nat.beq (bitsOf match1_3) match1_3_bits &&
    matchAll (renum K solPerm) (sol.f) match1_3) = true := by
  decide +kernel

theorem match1_3_vanish : RowsVanish bad value match1_3 :=
  ⟨r727_vanishes, r722_vanishes, r762_vanishes, r758_vanishes, r523_vanishes, r809_vanishes,
  r806_vanishes, r688_vanishes, r690_vanishes, r689_vanishes, r502_vanishes, r772_vanishes,
  r759_vanishes, r760_vanishes, r771_vanishes, r699_vanishes, r595_vanishes, r697_vanishes,
  r593_vanishes, r804_vanishes, r520_vanishes, r572_vanishes, r829_vanishes, r668_vanishes,
  r718_vanishes, r670_vanishes, r742_vanishes, r792_vanishes, r754_vanishes, r803_vanishes,
  r801_vanishes, r800_vanishes, r788_vanishes, r534_vanishes, r639_vanishes, r794_vanishes,
  r790_vanishes, r828_vanishes, r830_vanishes, r677_vanishes, r802_vanishes, r799_vanishes,
  r796_vanishes, r744_vanishes, r805_vanishes, r797_vanishes, r840_vanishes, r600_vanishes,
  r691_vanishes, r484_vanishes, r770_vanishes, r827_vanishes, r700_vanishes, r815_vanishes,
  r558_vanishes, r598_vanishes, r459_vanishes, r462_vanishes, trivial⟩

theorem match1 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match1_0_bits match1_1_bits) (Nat.lor match1_2_bits match1_3_bits)) :=
  (((Bits.of_list _ match1_0_ok (match1_0_vanish))).or
    ((Bits.of_list _ match1_1_ok (match1_1_vanish)))).or
    (((Bits.of_list _ match1_2_ok (match1_2_vanish))).or
    ((Bits.of_list _ match1_3_ok (match1_3_vanish))))

end QED.FourLoop.LoopB.NumB.System
