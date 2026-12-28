/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System3.Vanish0
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion3
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 12

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System3.Vanish0` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match12_0`
number_text match12_0_bits "
400242000001180000008008000000040000004200800000800120000000100000000000000000000025000000000000
00000008000000006400000004000780000000000000040400000020008084010000000100020000002000000c000004
00004a0000000000000000207002443802c7180800"

/-- Certificates with the numbers of their relations. -/
noncomputable def match12_0 : List (ℕ × Form) :=
  [(11, System3.tab.r1505.full System3.K N System3.tab), (19, System3.tab.r1200.full System3.K N
  System3.tab), (20, System3.tab.r635.full System3.K N System3.tab), (24, System3.tab.r977.full
  System3.K N System3.tab), (25, System3.tab.r978.full System3.K N System3.tab), (26,
  System3.tab.r1013.full System3.K N System3.tab), (30, System3.tab.r1520.full System3.K N
  System3.tab), (31, System3.tab.r1183.full System3.K N System3.tab), (33, System3.tab.r458.full
  System3.K N System3.tab), (43, System3.tab.r1022.full System3.K N System3.tab), (44,
  System3.tab.r1458.full System3.K N System3.tab), (45, System3.tab.r1021.full System3.K N
  System3.tab), (50, System3.tab.r1207.full System3.K N System3.tab), (54, System3.tab.r1031.full
  System3.K N System3.tab), (57, System3.tab.r1009.full System3.K N System3.tab), (68,
  System3.tab.r970.full System3.K N System3.tab), (69, System3.tab.r1020.full System3.K N
  System3.tab), (70, System3.tab.r1500.full System3.K N System3.tab), (77, System3.tab.r1411.full
  System3.K N System3.tab), (145, System3.tab.r1967.full System3.K N System3.tab), (147,
  System3.tab.r2018.full System3.K N System3.tab), (150, System3.tab.r1587.full System3.K N
  System3.tab), (170, System3.tab.r1828.full System3.K N System3.tab), (194, System3.tab.r568.full
  System3.K N System3.tab), (195, System3.tab.r567.full System3.K N System3.tab), (221,
  System3.tab.r1922.full System3.K N System3.tab), (249, System3.tab.r865.full System3.K N
  System3.tab), (264, System3.tab.r576.full System3.K N System3.tab), (296, System3.tab.r964.full
  System3.K N System3.tab), (306, System3.tab.r462.full System3.K N System3.tab), (311,
  System3.tab.r660.full System3.K N System3.tab), (319, System3.tab.r1163.full System3.K N
  System3.tab), (333, System3.tab.r258.full System3.K N System3.tab), (362, System3.tab.r1713.full
  System3.K N System3.tab), (370, System3.tab.r386.full System3.K N System3.tab), (431,
  System3.tab.r548.full System3.K N System3.tab), (432, System3.tab.r539.full System3.K N
  System3.tab), (433, System3.tab.r546.full System3.K N System3.tab), (434, System3.tab.r538.full
  System3.K N System3.tab), (450, System3.tab.r1264.full System3.K N System3.tab), (482,
  System3.tab.r1144.full System3.K N System3.tab), (485, System3.tab.r356.full System3.K N
  System3.tab), (486, System3.tab.r1635.full System3.K N System3.tab), (523,
  System3.tab.r1547.full System3.K N System3.tab), (600, System3.tab.r656.full System3.K N
  System3.tab), (602, System3.tab.r408.full System3.K N System3.tab), (605, System3.tab.r1308.full
  System3.K N System3.tab), (692, System3.tab.r1474.full System3.K N System3.tab), (725,
  System3.tab.r1103.full System3.K N System3.tab), (728, System3.tab.r1687.full System3.K N
  System3.tab), (743, System3.tab.r1502.full System3.K N System3.tab), (767,
  System3.tab.r1306.full System3.K N System3.tab), (777, System3.tab.r1108.full System3.K N
  System3.tab), (782, System3.tab.r1546.full System3.K N System3.tab), (810,
  System3.tab.r1033.full System3.K N System3.tab), (843, System3.tab.r1427.full System3.K N
  System3.tab), (855, System3.tab.r368.full System3.K N System3.tab), (883, System3.tab.r1481.full
  System3.K N System3.tab), (884, System3.tab.r1523.full System3.K N System3.tab), (888,
  System3.tab.r697.full System3.K N System3.tab), (913, System3.tab.r1407.full System3.K N
  System3.tab), (918, System3.tab.r1544.full System3.K N System3.tab), (921,
  System3.tab.r1583.full System3.K N System3.tab), (934, System3.tab.r876.full System3.K N
  System3.tab)]

theorem match12_0_ok : (Nat.beq (bitsOf match12_0) match12_0_bits &&
    matchPortion System3.K N K M (digit16 map3) (renum K solPerm)
      (sol.f) match12_0) = true := by
  decide +kernel

theorem match12_0_vanish : RowsVanish bad System3.value match12_0 :=
  ⟨System3.r1505_vanishes, System3.r1200_vanishes, System3.r635_vanishes, System3.r977_vanishes,
  System3.r978_vanishes, System3.r1013_vanishes, System3.r1520_vanishes, System3.r1183_vanishes,
  System3.r458_vanishes, System3.r1022_vanishes, System3.r1458_vanishes, System3.r1021_vanishes,
  System3.r1207_vanishes, System3.r1031_vanishes, System3.r1009_vanishes, System3.r970_vanishes,
  System3.r1020_vanishes, System3.r1500_vanishes, System3.r1411_vanishes, System3.r1967_vanishes,
  System3.r2018_vanishes, System3.r1587_vanishes, System3.r1828_vanishes, System3.r568_vanishes,
  System3.r567_vanishes, System3.r1922_vanishes, System3.r865_vanishes, System3.r576_vanishes,
  System3.r964_vanishes, System3.r462_vanishes, System3.r660_vanishes, System3.r1163_vanishes,
  System3.r258_vanishes, System3.r1713_vanishes, System3.r386_vanishes, System3.r548_vanishes,
  System3.r539_vanishes, System3.r546_vanishes, System3.r538_vanishes, System3.r1264_vanishes,
  System3.r1144_vanishes, System3.r356_vanishes, System3.r1635_vanishes, System3.r1547_vanishes,
  System3.r656_vanishes, System3.r408_vanishes, System3.r1308_vanishes, System3.r1474_vanishes,
  System3.r1103_vanishes, System3.r1687_vanishes, System3.r1502_vanishes, System3.r1306_vanishes,
  System3.r1108_vanishes, System3.r1546_vanishes, System3.r1033_vanishes, System3.r1427_vanishes,
  System3.r368_vanishes, System3.r1481_vanishes, System3.r1523_vanishes, System3.r697_vanishes,
  System3.r1407_vanishes, System3.r1544_vanishes, System3.r1583_vanishes, System3.r876_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match12_1`
number_text match12_1_bits "
180004000200000004040000000000003020040002000020041002800000002500010031400020000000005000400001
80000000002000000028004000008000000000080000000000040020000030000800200a000000000000000080000000
200000000800000000000610040802120210000000000010040000020000000000000000040400000400000800000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match12_1 : List (ℕ × Form) :=
  [(951, System3.tab.r299.full System3.K N System3.tab), (974, System3.tab.r1139.full System3.K N
  System3.tab), (998, System3.tab.r536.full System3.K N System3.tab), (1006,
  System3.tab.r1989.full System3.K N System3.tab), (1077, System3.tab.r1222.full System3.K N
  System3.tab), (1102, System3.tab.r1840.full System3.K N System3.tab), (1112,
  System3.tab.r1410.full System3.K N System3.tab), (1160, System3.tab.r1337.full System3.K N
  System3.tab), (1165, System3.tab.r990.full System3.K N System3.tab), (1173,
  System3.tab.r1545.full System3.K N System3.tab), (1176, System3.tab.r1584.full System3.K N
  System3.tab), (1181, System3.tab.r1537.full System3.K N System3.tab), (1191,
  System3.tab.r1328.full System3.K N System3.tab), (1198, System3.tab.r486.full System3.K N
  System3.tab), (1208, System3.tab.r1429.full System3.K N System3.tab), (1213,
  System3.tab.r298.full System3.K N System3.tab), (1214, System3.tab.r404.full System3.K N
  System3.tab), (1263, System3.tab.r658.full System3.K N System3.tab), (1297,
  System3.tab.r999.full System3.K N System3.tab), (1331, System3.tab.r1931.full System3.K N
  System3.tab), (1397, System3.tab.r1010.full System3.K N System3.tab), (1399,
  System3.tab.r1415.full System3.K N System3.tab), (1409, System3.tab.r1235.full System3.K N
  System3.tab), (1423, System3.tab.r1239.full System3.K N System3.tab), (1440,
  System3.tab.r1859.full System3.K N System3.tab), (1441, System3.tab.r1940.full System3.K N
  System3.tab), (1465, System3.tab.r1627.full System3.K N System3.tab), (1478,
  System3.tab.r491.full System3.K N System3.tab), (1527, System3.tab.r1536.full System3.K N
  System3.tab), (1571, System3.tab.r595.full System3.K N System3.tab), (1594,
  System3.tab.r1981.full System3.K N System3.tab), (1607, System3.tab.r654.full System3.K N
  System3.tab), (1609, System3.tab.r685.full System3.K N System3.tab), (1641,
  System3.tab.r1303.full System3.K N System3.tab), (1683, System3.tab.r1548.full System3.K N
  System3.tab), (1684, System3.tab.r1032.full System3.K N System3.tab), (1706,
  System3.tab.r1219.full System3.K N System3.tab), (1720, System3.tab.r1302.full System3.K N
  System3.tab), (1722, System3.tab.r991.full System3.K N System3.tab), (1761,
  System3.tab.r1863.full System3.K N System3.tab), (1778, System3.tab.r1911.full System3.K N
  System3.tab), (1780, System3.tab.r1237.full System3.K N System3.tab), (1784,
  System3.tab.r968.full System3.K N System3.tab), (1785, System3.tab.r1045.full System3.K N
  System3.tab), (1796, System3.tab.r1115.full System3.K N System3.tab), (1812,
  System3.tab.r1595.full System3.K N System3.tab), (1814, System3.tab.r1935.full System3.K N
  System3.tab), (1817, System3.tab.r391.full System3.K N System3.tab), (1851,
  System3.tab.r1959.full System3.K N System3.tab), (1853, System3.tab.r1386.full System3.K N
  System3.tab), (1864, System3.tab.r1106.full System3.K N System3.tab), (1870,
  System3.tab.r953.full System3.K N System3.tab), (1881, System3.tab.r1085.full System3.K N
  System3.tab), (1901, System3.tab.r1625.full System3.K N System3.tab), (1918,
  System3.tab.r1014.full System3.K N System3.tab), (1929, System3.tab.r1202.full System3.K N
  System3.tab), (1936, System3.tab.r1414.full System3.K N System3.tab), (1937,
  System3.tab.r1206.full System3.K N System3.tab), (1990, System3.tab.r454.full System3.K N
  System3.tab), (1998, System3.tab.r600.full System3.K N System3.tab), (2029,
  System3.tab.r1758.full System3.K N System3.tab), (2046, System3.tab.r1312.full System3.K N
  System3.tab), (2063, System3.tab.r1285.full System3.K N System3.tab), (2064,
  System3.tab.r1452.full System3.K N System3.tab)]

theorem match12_1_ok : (Nat.beq (bitsOf match12_1) match12_1_bits &&
    matchPortion System3.K N K M (digit16 map3) (renum K solPerm)
      (sol.f) match12_1) = true := by
  decide +kernel

theorem match12_1_vanish : RowsVanish bad System3.value match12_1 :=
  ⟨System3.r299_vanishes, System3.r1139_vanishes, System3.r536_vanishes, System3.r1989_vanishes,
  System3.r1222_vanishes, System3.r1840_vanishes, System3.r1410_vanishes, System3.r1337_vanishes,
  System3.r990_vanishes, System3.r1545_vanishes, System3.r1584_vanishes, System3.r1537_vanishes,
  System3.r1328_vanishes, System3.r486_vanishes, System3.r1429_vanishes, System3.r298_vanishes,
  System3.r404_vanishes, System3.r658_vanishes, System3.r999_vanishes, System3.r1931_vanishes,
  System3.r1010_vanishes, System3.r1415_vanishes, System3.r1235_vanishes, System3.r1239_vanishes,
  System3.r1859_vanishes, System3.r1940_vanishes, System3.r1627_vanishes, System3.r491_vanishes,
  System3.r1536_vanishes, System3.r595_vanishes, System3.r1981_vanishes, System3.r654_vanishes,
  System3.r685_vanishes, System3.r1303_vanishes, System3.r1548_vanishes, System3.r1032_vanishes,
  System3.r1219_vanishes, System3.r1302_vanishes, System3.r991_vanishes, System3.r1863_vanishes,
  System3.r1911_vanishes, System3.r1237_vanishes, System3.r968_vanishes, System3.r1045_vanishes,
  System3.r1115_vanishes, System3.r1595_vanishes, System3.r1935_vanishes, System3.r391_vanishes,
  System3.r1959_vanishes, System3.r1386_vanishes, System3.r1106_vanishes, System3.r953_vanishes,
  System3.r1085_vanishes, System3.r1625_vanishes, System3.r1014_vanishes, System3.r1202_vanishes,
  System3.r1414_vanishes, System3.r1206_vanishes, System3.r454_vanishes, System3.r600_vanishes,
  System3.r1758_vanishes, System3.r1312_vanishes, System3.r1285_vanishes, System3.r1452_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match12_2`
number_text match12_2_bits "
182044000001000000003c40610000000110040230000000000028010900090000200000500000400008400000200018
080800086000820e505000006004e00400400000002200001200a0000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match12_2 : List (ℕ × Form) :=
  [(2065, System3.tab.r1533.full System3.K N System3.tab), (2067, System3.tab.r674.full System3.K
  N System3.tab), (2077, System3.tab.r1602.full System3.K N System3.tab), (2080,
  System3.tab.r1314.full System3.K N System3.tab), (2101, System3.tab.r1280.full System3.K N
  System3.tab), (2105, System3.tab.r1296.full System3.K N System3.tab), (2138,
  System3.tab.r1040.full System3.K N System3.tab), (2150, System3.tab.r885.full System3.K N
  System3.tab), (2161, System3.tab.r1788.full System3.K N System3.tab), (2162,
  System3.tab.r1460.full System3.K N System3.tab), (2163, System3.tab.r1459.full System3.K N
  System3.tab), (2166, System3.tab.r1214.full System3.K N System3.tab), (2177,
  System3.tab.r1204.full System3.K N System3.tab), (2178, System3.tab.r1217.full System3.K N
  System3.tab), (2200, System3.tab.r1517.full System3.K N System3.tab), (2202,
  System3.tab.r1179.full System3.K N System3.tab), (2208, System3.tab.r1012.full System3.K N
  System3.tab), (2210, System3.tab.r1156.full System3.K N System3.tab), (2213,
  System3.tab.r1881.full System3.K N System3.tab), (2214, System3.tab.r691.full System3.K N
  System3.tab), (2215, System3.tab.r1190.full System3.K N System3.tab), (2221,
  System3.tab.r948.full System3.K N System3.tab), (2227, System3.tab.r655.full System3.K N
  System3.tab), (2241, System3.tab.r1290.full System3.K N System3.tab), (2242,
  System3.tab.r1297.full System3.K N System3.tab), (2247, System3.tab.r1284.full System3.K N
  System3.tab), (2263, System3.tab.r692.full System3.K N System3.tab), (2271,
  System3.tab.r1162.full System3.K N System3.tab), (2279, System3.tab.r1075.full System3.K N
  System3.tab), (2280, System3.tab.r1073.full System3.K N System3.tab), (2297,
  System3.tab.r1354.full System3.K N System3.tab), (2322, System3.tab.r661.full System3.K N
  System3.tab), (2327, System3.tab.r1756.full System3.K N System3.tab), (2346,
  System3.tab.r1436.full System3.K N System3.tab), (2368, System3.tab.r1243.full System3.K N
  System3.tab), (2370, System3.tab.r273.full System3.K N System3.tab), (2393,
  System3.tab.r1552.full System3.K N System3.tab), (2412, System3.tab.r1154.full System3.K N
  System3.tab), (2415, System3.tab.r1164.full System3.K N System3.tab), (2428,
  System3.tab.r1195.full System3.K N System3.tab), (2431, System3.tab.r1004.full System3.K N
  System3.tab), (2436, System3.tab.r1176.full System3.K N System3.tab), (2447,
  System3.tab.r1125.full System3.K N System3.tab), (2449, System3.tab.r1104.full System3.K N
  System3.tab), (2496, System3.tab.r1063.full System3.K N System3.tab), (2497,
  System3.tab.r1084.full System3.K N System3.tab), (2501, System3.tab.r1288.full System3.K N
  System3.tab), (2510, System3.tab.r1445.full System3.K N System3.tab), (2520,
  System3.tab.r1244.full System3.K N System3.tab), (2524, System3.tab.r1868.full System3.K N
  System3.tab), (2556, System3.tab.r869.full System3.K N System3.tab), (2561,
  System3.tab.r1196.full System3.K N System3.tab), (2562, System3.tab.r1158.full System3.K N
  System3.tab), (2570, System3.tab.r1126.full System3.K N System3.tab), (2574,
  System3.tab.r1304.full System3.K N System3.tab), (2575, System3.tab.r959.full System3.K N
  System3.tab), (2576, System3.tab.r1129.full System3.K N System3.tab), (2577,
  System3.tab.r1131.full System3.K N System3.tab), (2612, System3.tab.r316.full System3.K N
  System3.tab), (2638, System3.tab.r695.full System3.K N System3.tab), (2642,
  System3.tab.r601.full System3.K N System3.tab), (2649, System3.tab.r578.full System3.K N
  System3.tab), (2655, System3.tab.r1078.full System3.K N System3.tab), (2656,
  System3.tab.r689.full System3.K N System3.tab)]

theorem match12_2_ok : (Nat.beq (bitsOf match12_2) match12_2_bits &&
    matchPortion System3.K N K M (digit16 map3) (renum K solPerm)
      (sol.f) match12_2) = true := by
  decide +kernel

theorem match12_2_vanish : RowsVanish bad System3.value match12_2 :=
  ⟨System3.r1533_vanishes, System3.r674_vanishes, System3.r1602_vanishes, System3.r1314_vanishes,
  System3.r1280_vanishes, System3.r1296_vanishes, System3.r1040_vanishes, System3.r885_vanishes,
  System3.r1788_vanishes, System3.r1460_vanishes, System3.r1459_vanishes, System3.r1214_vanishes,
  System3.r1204_vanishes, System3.r1217_vanishes, System3.r1517_vanishes, System3.r1179_vanishes,
  System3.r1012_vanishes, System3.r1156_vanishes, System3.r1881_vanishes, System3.r691_vanishes,
  System3.r1190_vanishes, System3.r948_vanishes, System3.r655_vanishes, System3.r1290_vanishes,
  System3.r1297_vanishes, System3.r1284_vanishes, System3.r692_vanishes, System3.r1162_vanishes,
  System3.r1075_vanishes, System3.r1073_vanishes, System3.r1354_vanishes, System3.r661_vanishes,
  System3.r1756_vanishes, System3.r1436_vanishes, System3.r1243_vanishes, System3.r273_vanishes,
  System3.r1552_vanishes, System3.r1154_vanishes, System3.r1164_vanishes, System3.r1195_vanishes,
  System3.r1004_vanishes, System3.r1176_vanishes, System3.r1125_vanishes, System3.r1104_vanishes,
  System3.r1063_vanishes, System3.r1084_vanishes, System3.r1288_vanishes, System3.r1445_vanishes,
  System3.r1244_vanishes, System3.r1868_vanishes, System3.r869_vanishes, System3.r1196_vanishes,
  System3.r1158_vanishes, System3.r1126_vanishes, System3.r1304_vanishes, System3.r959_vanishes,
  System3.r1129_vanishes, System3.r1131_vanishes, System3.r316_vanishes, System3.r695_vanishes,
  System3.r601_vanishes, System3.r578_vanishes, System3.r1078_vanishes, System3.r689_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match12_3`
number_text match12_3_bits "
20000000000000000000c0000a0000000180000000080000000000000200080000800000010000001000000000040000
0004400001000000e400000000104020003000000880420000800028010020a010008100000000000008180000000000
000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match12_3 : List (ℕ × Form) :=
  [(2680, System3.tab.r1074.full System3.K N System3.tab), (2743, System3.tab.r350.full System3.K
  N System3.tab), (2744, System3.tab.r346.full System3.K N System3.tab), (2751,
  System3.tab.r1076.full System3.K N System3.tab), (2804, System3.tab.r675.full System3.K N
  System3.tab), (2811, System3.tab.r1082.full System3.K N System3.tab), (2824,
  System3.tab.r1294.full System3.K N System3.tab), (2833, System3.tab.r1383.full System3.K N
  System3.tab), (2835, System3.tab.r1326.full System3.K N System3.tab), (2841,
  System3.tab.r1443.full System3.K N System3.tab), (2852, System3.tab.r440.full System3.K N
  System3.tab), (2863, System3.tab.r1305.full System3.K N System3.tab), (2865,
  System3.tab.r1283.full System3.K N System3.tab), (2883, System3.tab.r1510.full System3.K N
  System3.tab), (2901, System3.tab.r617.full System3.K N System3.tab), (2906,
  System3.tab.r1327.full System3.K N System3.tab), (2915, System3.tab.r1059.full System3.K N
  System3.tab), (2919, System3.tab.r1434.full System3.K N System3.tab), (2944,
  System3.tab.r1535.full System3.K N System3.tab), (2945, System3.tab.r1002.full System3.K N
  System3.tab), (2961, System3.tab.r1215.full System3.K N System3.tab), (2970,
  System3.tab.r379.full System3.K N System3.tab), (2976, System3.tab.r1549.full System3.K N
  System3.tab), (3014, System3.tab.r1553.full System3.K N System3.tab), (3017,
  System3.tab.r1079.full System3.K N System3.tab), (3018, System3.tab.r1509.full System3.K N
  System3.tab), (3019, System3.tab.r281.full System3.K N System3.tab), (3044,
  System3.tab.r1077.full System3.K N System3.tab), (3066, System3.tab.r1370.full System3.K N
  System3.tab), (3070, System3.tab.r556.full System3.K N System3.tab), (3102,
  System3.tab.r361.full System3.K N System3.tab), (3144, System3.tab.r1534.full System3.K N
  System3.tab), (3172, System3.tab.r1512.full System3.K N System3.tab), (3203,
  System3.tab.r242.full System3.K N System3.tab), (3223, System3.tab.r378.full System3.K N
  System3.tab), (3237, System3.tab.r426.full System3.K N System3.tab), (3295,
  System3.tab.r302.full System3.K N System3.tab), (3331, System3.tab.r1287.full System3.K N
  System3.tab), (3332, System3.tab.r1435.full System3.K N System3.tab), (3365,
  System3.tab.r300.full System3.K N System3.tab), (3367, System3.tab.r398.full System3.K N
  System3.tab), (3386, System3.tab.r427.full System3.K N System3.tab), (3387,
  System3.tab.r421.full System3.K N System3.tab), (3465, System3.tab.r577.full System3.K N
  System3.tab)]

theorem match12_3_ok : (Nat.beq (bitsOf match12_3) match12_3_bits &&
    matchPortion System3.K N K M (digit16 map3) (renum K solPerm)
      (sol.f) match12_3) = true := by
  decide +kernel

theorem match12_3_vanish : RowsVanish bad System3.value match12_3 :=
  ⟨System3.r1074_vanishes, System3.r350_vanishes, System3.r346_vanishes, System3.r1076_vanishes,
  System3.r675_vanishes, System3.r1082_vanishes, System3.r1294_vanishes, System3.r1383_vanishes,
  System3.r1326_vanishes, System3.r1443_vanishes, System3.r440_vanishes, System3.r1305_vanishes,
  System3.r1283_vanishes, System3.r1510_vanishes, System3.r617_vanishes, System3.r1327_vanishes,
  System3.r1059_vanishes, System3.r1434_vanishes, System3.r1535_vanishes, System3.r1002_vanishes,
  System3.r1215_vanishes, System3.r379_vanishes, System3.r1549_vanishes, System3.r1553_vanishes,
  System3.r1079_vanishes, System3.r1509_vanishes, System3.r281_vanishes, System3.r1077_vanishes,
  System3.r1370_vanishes, System3.r556_vanishes, System3.r361_vanishes, System3.r1534_vanishes,
  System3.r1512_vanishes, System3.r242_vanishes, System3.r378_vanishes, System3.r426_vanishes,
  System3.r302_vanishes, System3.r1287_vanishes, System3.r1435_vanishes, System3.r300_vanishes,
  System3.r398_vanishes, System3.r427_vanishes, System3.r421_vanishes, System3.r577_vanishes,
  trivial⟩

theorem match12 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match12_0_bits match12_1_bits) (Nat.lor match12_2_bits match12_3_bits)) :=
  (((Bits.of_portion portion3 _ match12_0_ok (match12_0_vanish))).or
    ((Bits.of_portion portion3 _ match12_1_ok (match12_1_vanish)))).or
    (((Bits.of_portion portion3 _ match12_2_ok (match12_2_vanish))).or
    ((Bits.of_portion portion3 _ match12_3_ok (match12_3_vanish))))

end QED.FourLoop.LoopC.NumC.Solution
