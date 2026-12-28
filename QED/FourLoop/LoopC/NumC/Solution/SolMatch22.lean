/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System6.Vanish0
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion6
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 22

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System6.Vanish0` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match22_0`
number_text match22_0_bits "
400000000000000000000000000000000088008006c020000408002728002000e002080000000000000000000020000a
202400204000000000000000000000000020100400c0813604830000004014f74e36000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match22_0 : List (ℕ × Form) :=
  [(109, System6.tab.r39.full System6.K N System6.tab), (110, System6.tab.r4537.full System6.K N
  System6.tab), (112, System6.tab.r4545.full System6.K N System6.tab), (113,
  System6.tab.r4542.full System6.K N System6.tab), (117, System6.tab.r105.full System6.K N
  System6.tab), (118, System6.tab.r4634.full System6.K N System6.tab), (119, System6.tab.x776.full
  System6.K N System6.tab), (122, System6.tab.r4663.full System6.K N System6.tab), (124,
  System6.tab.r62.full System6.K N System6.tab), (125, System6.tab.r32.full System6.K N
  System6.tab), (126, System6.tab.r4654.full System6.K N System6.tab), (128,
  System6.tab.r4653.full System6.K N System6.tab), (129, System6.tab.r4655.full System6.K N
  System6.tab), (130, System6.tab.r111.full System6.K N System6.tab), (131, System6.tab.r91.full
  System6.K N System6.tab), (134, System6.tab.r4578.full System6.K N System6.tab), (136,
  System6.tab.r4635.full System6.K N System6.tab), (146, System6.tab.r4633.full System6.K N
  System6.tab), (172, System6.tab.r4606.full System6.K N System6.tab), (173, System6.tab.x767.full
  System6.K N System6.tab), (179, System6.tab.r4547.full System6.K N System6.tab), (182,
  System6.tab.x768.full System6.K N System6.tab), (189, System6.tab.r3106.full System6.K N
  System6.tab), (190, System6.tab.x739.full System6.K N System6.tab), (192, System6.tab.r1841.full
  System6.K N System6.tab), (193, System6.tab.r1827.full System6.K N System6.tab), (196,
  System6.tab.r1768.full System6.K N System6.tab), (203, System6.tab.x735.full System6.K N
  System6.tab), (210, System6.tab.r4570.full System6.K N System6.tab), (211,
  System6.tab.r4549.full System6.K N System6.tab), (222, System6.tab.r4614.full System6.K N
  System6.tab), (232, System6.tab.r3635.full System6.K N System6.tab), (241,
  System6.tab.r4524.full System6.K N System6.tab), (346, System6.tab.r3767.full System6.K N
  System6.tab), (353, System6.tab.x747.full System6.K N System6.tab), (366, System6.add.r2898.full
  System6.K N System6.add), (369, System6.tab.r3182.full System6.K N System6.tab), (377,
  System6.tab.r1507.full System6.K N System6.tab), (381, System6.add.r4668.full System6.K N
  System6.add), (383, System6.tab.r3740.full System6.K N System6.tab), (401, System6.tab.x749.full
  System6.K N System6.tab), (487, System6.tab.r4650.full System6.K N System6.tab), (493,
  System6.tab.x750.full System6.K N System6.tab), (505, System6.tab.x771.full System6.K N
  System6.tab), (506, System6.tab.x770.full System6.K N System6.tab), (507, System6.tab.r4479.full
  System6.K N System6.tab), (521, System6.tab.r4059.full System6.K N System6.tab), (535,
  System6.tab.r4666.full System6.K N System6.tab), (537, System6.tab.r4643.full System6.K N
  System6.tab), (540, System6.tab.r4055.full System6.K N System6.tab), (541,
  System6.tab.r4629.full System6.K N System6.tab), (542, System6.tab.r4632.full System6.K N
  System6.tab), (545, System6.tab.r1493.full System6.K N System6.tab), (559, System6.tab.x765.full
  System6.K N System6.tab), (566, System6.tab.x758.full System6.K N System6.tab), (585,
  System6.tab.r3430.full System6.K N System6.tab), (594, System6.tab.r3057.full System6.K N
  System6.tab), (595, System6.tab.r3551.full System6.K N System6.tab), (597,
  System6.tab.r3821.full System6.K N System6.tab), (598, System6.tab.x763.full System6.K N
  System6.tab), (611, System6.big.x773.full System6.K N System6.big), (623, System6.tab.r3522.full
  System6.K N System6.tab), (627, System6.tab.r3679.full System6.K N System6.tab), (762,
  System6.tab.r4619.full System6.K N System6.tab)]

theorem match22_0_ok : (Nat.beq (bitsOf match22_0) match22_0_bits &&
    matchPortion System6.K N K M (digit16 map6) (renum K solPerm)
      (sol.f) match22_0) = true := by
  decide +kernel

theorem match22_0_vanish : RowsVanish bad System6.value match22_0 :=
  ⟨System6.r39_vanishes, System6.r4537_vanishes, System6.r4545_vanishes, System6.r4542_vanishes,
  System6.r105_vanishes, System6.r4634_vanishes, System6.x776_vanishes, System6.r4663_vanishes,
  System6.r62_vanishes, System6.r32_vanishes, System6.r4654_vanishes, System6.r4653_vanishes,
  System6.r4655_vanishes, System6.r111_vanishes, System6.r91_vanishes, System6.r4578_vanishes,
  System6.r4635_vanishes, System6.r4633_vanishes, System6.r4606_vanishes, System6.x767_vanishes,
  System6.r4547_vanishes, System6.x768_vanishes, System6.r3106_vanishes, System6.x739_vanishes,
  System6.r1841_vanishes, System6.r1827_vanishes, System6.r1768_vanishes, System6.x735_vanishes,
  System6.r4570_vanishes, System6.r4549_vanishes, System6.r4614_vanishes, System6.r3635_vanishes,
  System6.r4524_vanishes, System6.r3767_vanishes, System6.x747_vanishes, System6.r2898_vanishes,
  System6.r3182_vanishes, System6.r1507_vanishes, System6.r4668_vanishes, System6.r3740_vanishes,
  System6.x749_vanishes, System6.r4650_vanishes, System6.x750_vanishes, System6.x771_vanishes,
  System6.x770_vanishes, System6.r4479_vanishes, System6.r4059_vanishes, System6.r4666_vanishes,
  System6.r4643_vanishes, System6.r4055_vanishes, System6.r4629_vanishes, System6.r4632_vanishes,
  System6.r1493_vanishes, System6.x765_vanishes, System6.x758_vanishes, System6.r3430_vanishes,
  System6.r3057_vanishes, System6.r3551_vanishes, System6.r3821_vanishes, System6.x763_vanishes,
  System6.x773_vanishes, System6.r3522_vanishes, System6.r3679_vanishes, System6.r4619_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match22_1`
number_text match22_1_bits "
800000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000
000080000000000000000000000000000000000000000000000000800000000000000000000000000000001000000000
000000000000000000000000000000000000000000000000021000000800150000003201800180000000000000000800
00000100000000000000020000005370053573c000000000000008000000000003c00002060000000001000000000018
680ec4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match22_1 : List (ℕ × Form) :=
  [(763, System6.tab.r4642.full System6.K N System6.tab), (766, System6.tab.r3055.full System6.K N
  System6.tab), (770, System6.tab.r4543.full System6.K N System6.tab), (771,
  System6.add.r4631.full System6.K N System6.add), (773, System6.tab.x746.full System6.K N
  System6.tab), (774, System6.add.r3232.full System6.K N System6.add), (775,
  System6.add.r2934.full System6.K N System6.add), (783, System6.tab.r4639.full System6.K N
  System6.tab), (785, System6.add.r4637.full System6.K N System6.add), (786,
  System6.tab.r4630.full System6.K N System6.tab), (791, System6.tab.r4575.full System6.K N
  System6.tab), (792, System6.tab.x754.full System6.K N System6.tab), (836, System6.tab.x757.full
  System6.K N System6.tab), (877, System6.tab.x744.full System6.K N System6.tab), (878,
  System6.tab.x742.full System6.K N System6.tab), (885, System6.tab.x759.full System6.K N
  System6.tab), (906, System6.tab.x764.full System6.K N System6.tab), (907, System6.tab.r4212.full
  System6.K N System6.tab), (908, System6.tab.x772.full System6.K N System6.tab), (909,
  System6.tab.r3466.full System6.K N System6.tab), (959, System6.tab.x751.full System6.K N
  System6.tab), (1018, System6.tab.x753.full System6.K N System6.tab), (1019,
  System6.tab.r3561.full System6.K N System6.tab), (1020, System6.tab.r4590.full System6.K N
  System6.tab), (1021, System6.tab.x741.full System6.K N System6.tab), (1024,
  System6.tab.x762.full System6.K N System6.tab), (1025, System6.tab.x733.full System6.K N
  System6.tab), (1026, System6.tab.x761.full System6.K N System6.tab), (1028,
  System6.tab.x737.full System6.K N System6.tab), (1030, System6.tab.x755.full System6.K N
  System6.tab), (1032, System6.tab.r3560.full System6.K N System6.tab), (1033,
  System6.tab.r4591.full System6.K N System6.tab), (1036, System6.tab.x740.full System6.K N
  System6.tab), (1038, System6.tab.x743.full System6.K N System6.tab), (1048,
  System6.tab.x752.full System6.K N System6.tab), (1049, System6.tab.x756.full System6.K N
  System6.tab), (1050, System6.tab.r3410.full System6.K N System6.tab), (1052,
  System6.tab.r4573.full System6.K N System6.tab), (1053, System6.tab.r4638.full System6.K N
  System6.tab), (1056, System6.tab.x738.full System6.K N System6.tab), (1058,
  System6.tab.x736.full System6.K N System6.tab), (1085, System6.add.r4667.full System6.K N
  System6.add), (1148, System6.tab.x745.full System6.K N System6.tab), (1183,
  System6.tab.r4370.full System6.K N System6.tab), (1251, System6.tab.x769.full System6.K N
  System6.tab), (1252, System6.tab.r3134.full System6.K N System6.tab), (1267,
  System6.tab.r3556.full System6.K N System6.tab), (1268, System6.tab.r3436.full System6.K N
  System6.tab), (1277, System6.tab.r4268.full System6.K N System6.tab), (1280,
  System6.add.r3572.full System6.K N System6.add), (1281, System6.tab.r4512.full System6.K N
  System6.tab), (1308, System6.add.r4636.full System6.K N System6.add), (1310,
  System6.add.r4644.full System6.K N System6.add), (1312, System6.tab.x734.full System6.K N
  System6.tab), (1327, System6.tab.x775.full System6.K N System6.tab), (1352,
  System6.tab.r4645.full System6.K N System6.tab), (1357, System6.tab.r3743.full System6.K N
  System6.tab), (1592, System6.tab.x760.full System6.K N System6.tab), (1723,
  System6.tab.x732.full System6.K N System6.tab), (1923, System6.add.r4554.full System6.K N
  System6.add), (2000, System6.tab.r3076.full System6.K N System6.tab), (3433,
  System6.tab.r3388.full System6.K N System6.tab), (3434, System6.tab.r3389.full System6.K N
  System6.tab), (3475, System6.tab.r8.full System6.K N System6.tab)]

theorem match22_1_ok : (Nat.beq (bitsOf match22_1) match22_1_bits &&
    matchPortion System6.K N K M (digit16 map6) (renum K solPerm)
      (sol.f) match22_1) = true := by
  decide +kernel

theorem match22_1_vanish : RowsVanish bad System6.value match22_1 :=
  ⟨System6.r4642_vanishes, System6.r3055_vanishes, System6.r4543_vanishes, System6.r4631_vanishes,
  System6.x746_vanishes, System6.r3232_vanishes, System6.r2934_vanishes, System6.r4639_vanishes,
  System6.r4637_vanishes, System6.r4630_vanishes, System6.r4575_vanishes, System6.x754_vanishes,
  System6.x757_vanishes, System6.x744_vanishes, System6.x742_vanishes, System6.x759_vanishes,
  System6.x764_vanishes, System6.r4212_vanishes, System6.x772_vanishes, System6.r3466_vanishes,
  System6.x751_vanishes, System6.x753_vanishes, System6.r3561_vanishes, System6.r4590_vanishes,
  System6.x741_vanishes, System6.x762_vanishes, System6.x733_vanishes, System6.x761_vanishes,
  System6.x737_vanishes, System6.x755_vanishes, System6.r3560_vanishes, System6.r4591_vanishes,
  System6.x740_vanishes, System6.x743_vanishes, System6.x752_vanishes, System6.x756_vanishes,
  System6.r3410_vanishes, System6.r4573_vanishes, System6.r4638_vanishes, System6.x738_vanishes,
  System6.x736_vanishes, System6.r4667_vanishes, System6.x745_vanishes, System6.r4370_vanishes,
  System6.x769_vanishes, System6.r3134_vanishes, System6.r3556_vanishes, System6.r3436_vanishes,
  System6.r4268_vanishes, System6.r3572_vanishes, System6.r4512_vanishes, System6.r4636_vanishes,
  System6.r4644_vanishes, System6.x734_vanishes, System6.x775_vanishes, System6.r4645_vanishes,
  System6.r3743_vanishes, System6.x760_vanishes, System6.x732_vanishes, System6.r4554_vanishes,
  System6.r3076_vanishes, System6.r3388_vanishes, System6.r3389_vanishes, System6.r8_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match22_2`
number_text match22_2_bits "
7ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match22_2 : List (ℕ × Form) :=
  [(3476, System6.tab.r132.full System6.K N System6.tab), (3477, System6.tab.r148.full System6.K N
  System6.tab), (3478, System6.tab.r1799.full System6.K N System6.tab), (3479,
  System6.tab.r1791.full System6.K N System6.tab), (3480, System6.tab.r1834.full System6.K N
  System6.tab), (3481, System6.tab.r2904.full System6.K N System6.tab), (3482,
  System6.top.r2939.full System6.K N System6.top), (3483, System6.tab.r4223.full System6.K N
  System6.tab), (3484, System6.tab.r4551.full System6.K N System6.tab), (3485,
  System6.tab.x748.full System6.K N System6.tab), (3486, System6.tab.r4656.full System6.K N
  System6.tab), (3487, System6.tab.r4657.full System6.K N System6.tab), (3488,
  System6.tab.r4658.full System6.K N System6.tab), (3489, System6.tab.r4576.full System6.K N
  System6.tab), (3490, System6.tab.r4553.full System6.K N System6.tab), (3491,
  System6.tab.r4446.full System6.K N System6.tab), (3492, System6.tab.r4445.full System6.K N
  System6.tab), (3493, System6.tab.r4604.full System6.K N System6.tab), (3494,
  System6.tab.x766.full System6.K N System6.tab)]

theorem match22_2_ok : (Nat.beq (bitsOf match22_2) match22_2_bits &&
    matchPortion System6.K N K M (digit16 map6) (renum K solPerm)
      (sol.f) match22_2) = true := by
  decide +kernel

theorem match22_2_vanish : RowsVanish bad System6.value match22_2 :=
  ⟨System6.r132_vanishes, System6.r148_vanishes, System6.r1799_vanishes, System6.r1791_vanishes,
  System6.r1834_vanishes, System6.r2904_vanishes, System6.r2939_vanishes, System6.r4223_vanishes,
  System6.r4551_vanishes, System6.x748_vanishes, System6.r4656_vanishes, System6.r4657_vanishes,
  System6.r4658_vanishes, System6.r4576_vanishes, System6.r4553_vanishes, System6.r4446_vanishes,
  System6.r4445_vanishes, System6.r4604_vanishes, System6.x766_vanishes, trivial⟩

theorem match22 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor match22_0_bits (Nat.lor match22_1_bits match22_2_bits)) :=
  ((Bits.of_portion portion6 _ match22_0_ok (match22_0_vanish))).or
    (((Bits.of_portion portion6 _ match22_1_ok (match22_1_vanish))).or
    ((Bits.of_portion portion6 _ match22_2_ok (match22_2_vanish))))

end QED.FourLoop.LoopC.NumC.Solution
