/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Vanish0
public import QED.FourLoop.LoopB.NumB.System.SolData
public import QED.FourLoop.LoopB.RenumberText
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 0

The stored forms are those of the certificates of the file `Vanish0` in the new order of the
columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match0_0`
number_text match0_0_bits "
2080000000001c0000004000000200000002000001000000000080002808001840000001002028100400000000000000
0100010000000903503c2a8a000100002000040020100000082001000000008023604000000000200078000000030000
0000200400000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match0_0 : List (ℕ × Form) :=
  [(118, tab.r262.full K N tab), (129, tab.r396.full K N tab), (164, tab.r421.full K N tab), (165,
  tab.r417.full K N tab), (199, tab.r409.full K N tab), (200, tab.r234.full K N tab), (201,
  tab.r326.full K N tab), (202, tab.r325.full K N tab), (217, tab.r242.full K N tab), (258,
  tab.r222.full K N tab), (265, tab.r210.full K N tab), (266, tab.r186.full K N tab), (268,
  tab.r178.full K N tab), (269, tab.r437.full K N tab), (273, tab.r369.full K N tab), (283,
  tab.r413.full K N tab), (316, tab.r312.full K N tab), (329, tab.r400.full K N tab), (335,
  tab.r212.full K N tab), (360, tab.r330.full K N tab), (369, tab.r323.full K N tab), (382,
  tab.r418.full K N tab), (401, tab.r420.full K N tab), (420, tab.r273.full K N tab), (437,
  tab.r171.full K N tab), (439, tab.r382.full K N tab), (443, tab.r173.full K N tab), (445,
  tab.r188.full K N tab), (447, tab.r189.full K N tab), (449, tab.r386.full K N tab), (454,
  tab.r291.full K N tab), (455, tab.r288.full K N tab), (456, tab.r266.full K N tab), (457,
  tab.r270.full K N tab), (464, tab.r272.full K N tab), (466, tab.r215.full K N tab), (468,
  tab.r214.full K N tab), (469, tab.r209.full K N tab), (476, tab.r192.full K N tab), (479,
  tab.r269.full K N tab), (508, tab.r289.full K N tab), (524, tab.r230.full K N tab), (590,
  tab.r411.full K N tab), (600, tab.r346.full K N tab), (607, tab.r401.full K N tab), (609,
  tab.r405.full K N tab), (617, tab.r368.full K N tab), (628, tab.r211.full K N tab), (658,
  tab.r265.full K N tab), (663, tab.r190.full K N tab), (664, tab.r267.full K N tab), (679,
  tab.r373.full K N tab), (687, tab.r412.full K N tab), (689, tab.r408.full K N tab), (707,
  tab.r380.full K N tab), (748, tab.r313.full K N tab), (773, tab.r344.full K N tab), (805,
  tab.r379.full K N tab), (834, tab.r385.full K N tab), (862, tab.r381.full K N tab), (863,
  tab.r376.full K N tab), (864, tab.r375.full K N tab), (907, tab.r268.full K N tab), (913,
  tab.r264.full K N tab)]

theorem match0_0_ok : (Nat.beq (bitsOf match0_0) match0_0_bits &&
    matchAll (renum K solPerm) (sol.f) match0_0) = true := by
  decide +kernel

theorem match0_0_vanish : RowsVanish bad value match0_0 :=
  ⟨r262_vanishes, r396_vanishes, r421_vanishes, r417_vanishes, r409_vanishes, r234_vanishes,
  r326_vanishes, r325_vanishes, r242_vanishes, r222_vanishes, r210_vanishes, r186_vanishes,
  r178_vanishes, r437_vanishes, r369_vanishes, r413_vanishes, r312_vanishes, r400_vanishes,
  r212_vanishes, r330_vanishes, r323_vanishes, r418_vanishes, r420_vanishes, r273_vanishes,
  r171_vanishes, r382_vanishes, r173_vanishes, r188_vanishes, r189_vanishes, r386_vanishes,
  r291_vanishes, r288_vanishes, r266_vanishes, r270_vanishes, r272_vanishes, r215_vanishes,
  r214_vanishes, r209_vanishes, r192_vanishes, r269_vanishes, r289_vanishes, r230_vanishes,
  r411_vanishes, r346_vanishes, r401_vanishes, r405_vanishes, r368_vanishes, r211_vanishes,
  r265_vanishes, r190_vanishes, r267_vanishes, r373_vanishes, r412_vanishes, r408_vanishes,
  r380_vanishes, r313_vanishes, r344_vanishes, r379_vanishes, r385_vanishes, r381_vanishes,
  r376_vanishes, r375_vanishes, r268_vanishes, r264_vanishes, trivial⟩

-- the numbers of the certificates in the list `match0_1`
number_text match0_1_bits "
c46000000000000000000000000000000000000000400000000000400000000000001000000000000000040000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000400000000000000000010000000000
000000000000000001000000040002000000000000000000000000000004000000000000000000000000000000004000
000000000000000100040000000000000000100002000000000000000000000000000020000000000000000000000000
060600020000000000000008000000000080000003000000000000000040000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0"

/-- Certificates with the numbers of their relations. -/
noncomputable def match0_1 : List (ℕ × Form) :=
  [(922, tab.r229.full K N tab), (988, tab.r366.full K N tab), (989, tab.r362.full K N tab),
  (1019, tab.r372.full K N tab), (1063, tab.r404.full K N tab), (1125, tab.r384.full K N tab),
  (1141, tab.r370.full K N tab), (1142, tab.r371.full K N tab), (1149, tab.r402.full K N tab),
  (1150, tab.r403.full K N tab), (1257, tab.r271.full K N tab), (1373, tab.r311.full K N tab),
  (1392, tab.r367.full K N tab), (1462, tab.r365.full K N tab), (1476, tab.r364.full K N tab),
  (1554, tab.r406.full K N tab), (1686, tab.r363.full K N tab), (1805, tab.r383.full K N tab),
  (1822, tab.r345.full K N tab), (1852, tab.r216.full K N tab), (1964, tab.r377.full K N tab),
  (2042, tab.r246.full K N tab), (2734, tab.r374.full K N tab), (2800, tab.r378.full K N tab),
  (2858, tab.r407.full K N tab), (2906, tab.r290.full K N tab), (3065, tab.r198.full K N tab),
  (3066, tab.r425.full K N tab), (3070, tab.r414.full K N tab), (3074, tab.r410.full K N tab),
  (3075, tab.r415.full K N tab)]

theorem match0_1_ok : (Nat.beq (bitsOf match0_1) match0_1_bits &&
    matchAll (renum K solPerm) (sol.f) match0_1) = true := by
  decide +kernel

theorem match0_1_vanish : RowsVanish bad value match0_1 :=
  ⟨r229_vanishes, r366_vanishes, r362_vanishes, r372_vanishes, r404_vanishes, r384_vanishes,
  r370_vanishes, r371_vanishes, r402_vanishes, r403_vanishes, r271_vanishes, r311_vanishes,
  r367_vanishes, r365_vanishes, r364_vanishes, r406_vanishes, r363_vanishes, r383_vanishes,
  r345_vanishes, r216_vanishes, r377_vanishes, r246_vanishes, r374_vanishes, r378_vanishes,
  r407_vanishes, r290_vanishes, r198_vanishes, r425_vanishes, r414_vanishes, r410_vanishes,
  r415_vanishes, trivial⟩

theorem match0 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor match0_0_bits match0_1_bits) :=
  ((Bits.of_list _ match0_0_ok (match0_0_vanish))).or
    ((Bits.of_list _ match0_1_ok (match0_1_vanish)))

end QED.FourLoop.LoopB.NumB.System
