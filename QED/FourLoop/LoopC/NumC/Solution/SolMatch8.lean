/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System.Vanish8
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion1
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 8

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System.Vanish8` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match8_0`
number_text match8_0_bits "
600000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000
0000000000000000000004001000000000000000000000000000000000000000200000000000000000000bb011800000
000000000000000000000000000001f00000000000000000000000000000000000100000000000080000000080002000
000000000000000090000040000000000000000000000000000000800000000000000000000034100000000c00000000
00000000000000001000000000000000000000000010000000004000000000000000000780000000002000c000400000
2400000000000000608000000000010200051000000000010008000000000000000000000400b0208000000000000000
0000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match8_0 : List (ℕ × Form) :=
  [(151, System.tab.r4042.full System.K N System.tab), (157, System.tab.r4226.full System.K N
  System.tab), (164, System.tab.r4211.full System.K N System.tab), (165, System.tab.r4209.full
  System.K N System.tab), (167, System.tab.r4206.full System.K N System.tab), (178,
  System.tab.r4154.full System.K N System.tab), (267, System.tab.r3978.full System.K N
  System.tab), (280, System.tab.r4251.full System.K N System.tab), (324, System.tab.r4160.full
  System.K N System.tab), (328, System.tab.r4221.full System.K N System.tab), (330,
  System.tab.r4222.full System.K N System.tab), (345, System.tab.r4224.full System.K N
  System.tab), (352, System.tab.r4225.full System.K N System.tab), (399, System.tab.r4162.full
  System.K N System.tab), (405, System.tab.r4030.full System.K N System.tab), (406,
  System.tab.r4038.full System.K N System.tab), (466, System.tab.r4006.full System.K N
  System.tab), (469, System.tab.r4186.full System.K N System.tab), (494, System.tab.r4083.full
  System.K N System.tab), (510, System.tab.r4134.full System.K N System.tab), (511,
  System.tab.r4131.full System.K N System.tab), (525, System.tab.r4170.full System.K N
  System.tab), (567, System.tab.r4200.full System.K N System.tab), (568, System.tab.r4197.full
  System.K N System.tab), (569, System.tab.r4199.full System.K N System.tab), (570,
  System.tab.r4198.full System.K N System.tab), (646, System.tab.r3981.full System.K N
  System.tab), (684, System.tab.r4008.full System.K N System.tab), (788, System.tab.r4009.full
  System.K N System.tab), (890, System.tab.r4159.full System.K N System.tab), (891,
  System.tab.r4158.full System.K N System.tab), (924, System.tab.r4208.full System.K N
  System.tab), (930, System.tab.r4036.full System.K N System.tab), (932, System.tab.x10.full
  System.K N System.tab), (933, System.tab.r4250.full System.K N System.tab), (1023,
  System.tab.r4010.full System.K N System.tab), (1150, System.tab.r4161.full System.K N
  System.tab), (1172, System.tab.r4035.full System.K N System.tab), (1175, System.tab.r4028.full
  System.K N System.tab), (1253, System.tab.r4260.full System.K N System.tab), (1271,
  System.tab.r4041.full System.K N System.tab), (1307, System.tab.r4152.full System.K N
  System.tab), (1356, System.tab.r4169.full System.K N System.tab), (1500, System.tab.r4033.full
  System.K N System.tab), (1501, System.tab.r4032.full System.K N System.tab), (1502,
  System.tab.r4210.full System.K N System.tab), (1503, System.tab.r4207.full System.K N
  System.tab), (1504, System.tab.x11.full System.K N System.tab), (1647, System.tab.r4026.full
  System.K N System.tab), (1648, System.tab.r4025.full System.K N System.tab), (1652,
  System.tab.r4027.full System.K N System.tab), (1660, System.tab.r4058.full System.K N
  System.tab), (1661, System.tab.r4053.full System.K N System.tab), (1663, System.tab.r4052.full
  System.K N System.tab), (1664, System.tab.r4046.full System.K N System.tab), (1665,
  System.tab.r4051.full System.K N System.tab), (1667, System.tab.r4054.full System.K N
  System.tab), (1749, System.tab.r4063.full System.K N System.tab), (1908, System.tab.r4187.full
  System.K N System.tab), (1922, System.tab.r4099.full System.K N System.tab), (2127,
  System.tab.r4168.full System.K N System.tab), (2665, System.tab.x8.full System.K N System.tab),
  (2773, System.tab.x5.full System.K N System.tab), (2774, System.tab.x6.full System.K N
  System.tab)]

theorem match8_0_ok : (Nat.beq (bitsOf match8_0) match8_0_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match8_0) = true := by
  decide +kernel

theorem match8_0_vanish : RowsVanish bad System.value match8_0 :=
  ⟨System.r4042_vanishes, System.r4226_vanishes, System.r4211_vanishes, System.r4209_vanishes,
  System.r4206_vanishes, System.r4154_vanishes, System.r3978_vanishes, System.r4251_vanishes,
  System.r4160_vanishes, System.r4221_vanishes, System.r4222_vanishes, System.r4224_vanishes,
  System.r4225_vanishes, System.r4162_vanishes, System.r4030_vanishes, System.r4038_vanishes,
  System.r4006_vanishes, System.r4186_vanishes, System.r4083_vanishes, System.r4134_vanishes,
  System.r4131_vanishes, System.r4170_vanishes, System.r4200_vanishes, System.r4197_vanishes,
  System.r4199_vanishes, System.r4198_vanishes, System.r3981_vanishes, System.r4008_vanishes,
  System.r4009_vanishes, System.r4159_vanishes, System.r4158_vanishes, System.r4208_vanishes,
  System.r4036_vanishes, System.x10_vanishes, System.r4250_vanishes, System.r4010_vanishes,
  System.r4161_vanishes, System.r4035_vanishes, System.r4028_vanishes, System.r4260_vanishes,
  System.r4041_vanishes, System.r4152_vanishes, System.r4169_vanishes, System.r4033_vanishes,
  System.r4032_vanishes, System.r4210_vanishes, System.r4207_vanishes, System.x11_vanishes,
  System.r4026_vanishes, System.r4025_vanishes, System.r4027_vanishes, System.r4058_vanishes,
  System.r4053_vanishes, System.r4052_vanishes, System.r4046_vanishes, System.r4051_vanishes,
  System.r4054_vanishes, System.r4063_vanishes, System.r4187_vanishes, System.r4099_vanishes,
  System.r4168_vanishes, System.x8_vanishes, System.x5_vanishes, System.x6_vanishes, trivial⟩

-- the numbers of the certificates in the list `match8_1`
number_text match8_1_bits "
ffa000000000000000008000000000000000000000000000002000000040000000000040000000000000000000000008
012008000000000000000000000000000040000000001000000000000000000000000400000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00"

/-- Certificates with the numbers of their relations. -/
noncomputable def match8_1 : List (ℕ × Form) :=
  [(2802, System.tab.x7.full System.K N System.tab), (2900, System.tab.x3.full System.K N
  System.tab), (2942, System.tab.r4048.full System.K N System.tab), (3059, System.tab.x1.full
  System.K N System.tab), (3069, System.top.r504.full System.K N System.top), (3072,
  System.big.r506.full System.K N System.big), (3083, System.tab.x9.full System.K N System.tab),
  (3182, System.tab.x2.full System.K N System.tab), (3230, System.tab.x4.full System.K N
  System.tab), (3261, System.tab.r4024.full System.K N System.tab), (3383, System.tab.x0.full
  System.K N System.tab), (3453, System.tab.r3974.full System.K N System.tab), (3455,
  System.tab.r3975.full System.K N System.tab), (3456, System.tab.r3976.full System.K N
  System.tab), (3457, System.tab.r3980.full System.K N System.tab), (3458, System.tab.r4084.full
  System.K N System.tab), (3459, System.tab.r4085.full System.K N System.tab), (3460,
  System.tab.r4088.full System.K N System.tab), (3461, System.tab.r4089.full System.K N
  System.tab), (3462, System.tab.r4090.full System.K N System.tab), (3463, System.tab.r4257.full
  System.K N System.tab)]

theorem match8_1_ok : (Nat.beq (bitsOf match8_1) match8_1_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match8_1) = true := by
  decide +kernel

theorem match8_1_vanish : RowsVanish bad System.value match8_1 :=
  ⟨System.x7_vanishes, System.x3_vanishes, System.r4048_vanishes, System.x1_vanishes,
  System.r504_vanishes, System.r506_vanishes, System.x9_vanishes, System.x2_vanishes,
  System.x4_vanishes, System.r4024_vanishes, System.x0_vanishes, System.r3974_vanishes,
  System.r3975_vanishes, System.r3976_vanishes, System.r3980_vanishes, System.r4084_vanishes,
  System.r4085_vanishes, System.r4088_vanishes, System.r4089_vanishes, System.r4090_vanishes,
  System.r4257_vanishes, trivial⟩

theorem match8 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor match8_0_bits match8_1_bits) :=
  ((Bits.of_portion portion1 _ match8_0_ok (match8_0_vanish))).or
    ((Bits.of_portion portion1 _ match8_1_ok (match8_1_vanish)))

end QED.FourLoop.LoopC.NumC.Solution
