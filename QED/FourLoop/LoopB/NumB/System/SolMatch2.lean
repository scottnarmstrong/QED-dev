/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Vanish2
public import QED.FourLoop.LoopB.NumB.System.SolData
public import QED.FourLoop.LoopB.RenumberText
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 2

The stored forms are those of the certificates of the file `Vanish2` in the new order of the
columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match2_0`
number_text match2_0_bits "
2e1122000000000100000000000020080000000040000251005000008000084002000800000000800800000002610040
080001001f210000081000100004000800000044000000700000cc0700004001c0000000000000004080040000000000
00000000020000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match2_0 : List (ℕ × Form) :=
  [(41, tab.r1198.full K N tab), (122, tab.r1019.full K N tab), (135, tab.r1206.full K N tab),
  (142, tab.r1208.full K N tab), (206, tab.r1003.full K N tab), (207, tab.r1001.full K N tab),
  (208, tab.r1005.full K N tab), (222, tab.r850.full K N tab), (240, tab.r856.full K N tab), (241,
  tab.r858.full K N tab), (242, tab.r854.full K N tab), (250, tab.r1195.full K N tab), (251,
  tab.r1193.full K N tab), (254, tab.r1221.full K N tab), (255, tab.r853.full K N tab), (276,
  tab.r890.full K N tab), (277, tab.r886.full K N tab), (278, tab.r892.full K N tab), (306,
  tab.r1046.full K N tab), (310, tab.r1024.full K N tab), (339, tab.r870.full K N tab), (354,
  tab.r966.full K N tab), (372, tab.r1000.full K N tab), (388, tab.r1147.full K N tab), (395,
  tab.r844.full K N tab), (416, tab.r1148.full K N tab), (421, tab.r1056.full K N tab), (424,
  tab.r1150.full K N tab), (425, tab.r1113.full K N tab), (426, tab.r1054.full K N tab), (427,
  tab.r1224.full K N tab), (428, tab.r1223.full K N tab), (440, tab.r1071.full K N tab), (459,
  tab.r971.full K N tab), (470, tab.r1007.full K N tab), (480, tab.r941.full K N tab), (485,
  tab.r845.full K N tab), (486, tab.r1080.full K N tab), (489, tab.r891.full K N tab), (523,
  tab.r991.full K N tab), (535, tab.r1025.full K N tab), (571, tab.r1126.full K N tab), (585,
  tab.r1161.full K N tab), (598, tab.r900.full K N tab), (603, tab.r848.full K N tab), (623,
  tab.r967.full K N tab), (644, tab.r948.full K N tab), (646, tab.r1016.full K N tab), (656,
  tab.r1053.full K N tab), (660, tab.r860.full K N tab), (662, tab.r861.full K N tab), (665,
  tab.r1015.full K N tab), (686, tab.r887.full K N tab), (723, tab.r1052.full K N tab), (733,
  tab.r1030.full K N tab), (784, tab.r1018.full K N tab), (825, tab.r945.full K N tab), (829,
  tab.r1217.full K N tab), (832, tab.r909.full K N tab), (836, tab.r1112.full K N tab), (841,
  tab.r911.full K N tab), (842, tab.r931.full K N tab), (843, tab.r940.full K N tab), (845,
  tab.r923.full K N tab)]

theorem match2_0_ok : (Nat.beq (bitsOf match2_0) match2_0_bits &&
    matchAll (renum K solPerm) (sol.f) match2_0) = true := by
  decide +kernel

theorem match2_0_vanish : RowsVanish bad value match2_0 :=
  ⟨r1198_vanishes, r1019_vanishes, r1206_vanishes, r1208_vanishes, r1003_vanishes, r1001_vanishes,
  r1005_vanishes, r850_vanishes, r856_vanishes, r858_vanishes, r854_vanishes, r1195_vanishes,
  r1193_vanishes, r1221_vanishes, r853_vanishes, r890_vanishes, r886_vanishes, r892_vanishes,
  r1046_vanishes, r1024_vanishes, r870_vanishes, r966_vanishes, r1000_vanishes, r1147_vanishes,
  r844_vanishes, r1148_vanishes, r1056_vanishes, r1150_vanishes, r1113_vanishes, r1054_vanishes,
  r1224_vanishes, r1223_vanishes, r1071_vanishes, r971_vanishes, r1007_vanishes, r941_vanishes,
  r845_vanishes, r1080_vanishes, r891_vanishes, r991_vanishes, r1025_vanishes, r1126_vanishes,
  r1161_vanishes, r900_vanishes, r848_vanishes, r967_vanishes, r948_vanishes, r1016_vanishes,
  r1053_vanishes, r860_vanishes, r861_vanishes, r1015_vanishes, r887_vanishes, r1052_vanishes,
  r1030_vanishes, r1018_vanishes, r945_vanishes, r1217_vanishes, r909_vanishes, r1112_vanishes,
  r911_vanishes, r931_vanishes, r940_vanishes, r923_vanishes, trivial⟩

-- the numbers of the certificates in the list `match2_1`
number_text match2_1_bits "
9c40200200000000000058400005200003c002000020800002082000082027c00828000000080003a400000080001f01
50000041002000020201c0405c0000008000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match2_1 : List (ℕ × Form) :=
  [(867, tab.r885.full K N tab), (894, tab.r904.full K N tab), (895, tab.r864.full K N tab), (896,
  tab.r1013.full K N tab), (898, tab.r1010.full K N tab), (906, tab.r1008.full K N tab), (914,
  tab.r1149.full K N tab), (915, tab.r1145.full K N tab), (916, tab.r1190.full K N tab), (925,
  tab.r873.full K N tab), (933, tab.r999.full K N tab), (953, tab.r1029.full K N tab), (964,
  tab.r1181.full K N tab), (970, tab.r953.full K N tab), (992, tab.r959.full K N tab), (994,
  tab.r944.full K N tab), (996, tab.r1225.full K N tab), (1004, tab.r1014.full K N tab), (1005,
  tab.r1108.full K N tab), (1006, tab.r1012.full K N tab), (1007, tab.r961.full K N tab), (1008,
  tab.r947.full K N tab), (1027, tab.r889.full K N tab), (1054, tab.r1098.full K N tab), (1057,
  tab.r1160.full K N tab), (1059, tab.r1137.full K N tab), (1060, tab.r1134.full K N tab), (1061,
  tab.r1132.full K N tab), (1079, tab.r998.full K N tab), (1111, tab.r918.full K N tab), (1113,
  tab.r1226.full K N tab), (1119, tab.r964.full K N tab), (1130, tab.r914.full K N tab), (1131,
  tab.r938.full K N tab), (1132, tab.r958.full K N tab), (1133, tab.r946.full K N tab), (1134,
  tab.r951.full K N tab), (1137, tab.r929.full K N tab), (1145, tab.r1049.full K N tab), (1151,
  tab.r880.full K N tab), (1169, tab.r1105.full K N tab), (1175, tab.r1155.full K N tab), (1181,
  tab.r1216.full K N tab), (1203, tab.r862.full K N tab), (1209, tab.r1121.full K N tab), (1229,
  tab.r1078.full K N tab), (1242, tab.r1222.full K N tab), (1243, tab.r1220.full K N tab), (1244,
  tab.r1219.full K N tab), (1245, tab.r851.full K N tab), (1265, tab.r950.full K N tab), (1268,
  tab.r930.full K N tab), (1270, tab.r927.full K N tab), (1290, tab.r906.full K N tab), (1295,
  tab.r1075.full K N tab), (1296, tab.r1068.full K N tab), (1298, tab.r1051.full K N tab), (1349,
  tab.r942.full K N tab), (1361, tab.r883.full K N tab), (1370, tab.r915.full K N tab), (1374,
  tab.r939.full K N tab), (1375, tab.r928.full K N tab), (1376, tab.r925.full K N tab), (1379,
  tab.r943.full K N tab)]

theorem match2_1_ok : (Nat.beq (bitsOf match2_1) match2_1_bits &&
    matchAll (renum K solPerm) (sol.f) match2_1) = true := by
  decide +kernel

theorem match2_1_vanish : RowsVanish bad value match2_1 :=
  ⟨r885_vanishes, r904_vanishes, r864_vanishes, r1013_vanishes, r1010_vanishes, r1008_vanishes,
  r1149_vanishes, r1145_vanishes, r1190_vanishes, r873_vanishes, r999_vanishes, r1029_vanishes,
  r1181_vanishes, r953_vanishes, r959_vanishes, r944_vanishes, r1225_vanishes, r1014_vanishes,
  r1108_vanishes, r1012_vanishes, r961_vanishes, r947_vanishes, r889_vanishes, r1098_vanishes,
  r1160_vanishes, r1137_vanishes, r1134_vanishes, r1132_vanishes, r998_vanishes, r918_vanishes,
  r1226_vanishes, r964_vanishes, r914_vanishes, r938_vanishes, r958_vanishes, r946_vanishes,
  r951_vanishes, r929_vanishes, r1049_vanishes, r880_vanishes, r1105_vanishes, r1155_vanishes,
  r1216_vanishes, r862_vanishes, r1121_vanishes, r1078_vanishes, r1222_vanishes, r1220_vanishes,
  r1219_vanishes, r851_vanishes, r950_vanishes, r930_vanishes, r927_vanishes, r906_vanishes,
  r1075_vanishes, r1068_vanishes, r1051_vanishes, r942_vanishes, r883_vanishes, r915_vanishes,
  r939_vanishes, r928_vanishes, r925_vanishes, r943_vanishes, trivial⟩

-- the numbers of the certificates in the list `match2_2`
number_text match2_2_bits "
a000000100010a020007b34080080000000020080901200002c08000004000c8001840008a1031100020310000200016
220216080000100014011008000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match2_2 : List (ℕ × Form) :=
  [(1387, tab.r1218.full K N tab), (1396, tab.r847.full K N tab), (1400, tab.r896.full K N tab),
  (1410, tab.r1140.full K N tab), (1412, tab.r1131.full K N tab), (1428, tab.r1011.full K N tab),
  (1451, tab.r917.full K N tab), (1457, tab.r913.full K N tab), (1458, tab.r912.full K N tab),
  (1460, tab.r949.full K N tab), (1465, tab.r884.full K N tab), (1473, tab.r1188.full K N tab),
  (1477, tab.r1076.full K N tab), (1481, tab.r1179.full K N tab), (1482, tab.r1180.full K N tab),
  (1484, tab.r1154.full K N tab), (1501, tab.r1047.full K N tab), (1520, tab.r937.full K N tab),
  (1524, tab.r903.full K N tab), (1525, tab.r902.full K N tab), (1533, tab.r952.full K N tab),
  (1548, tab.r1109.full K N tab), (1552, tab.r1189.full K N tab), (1556, tab.r1186.full K N tab),
  (1557, tab.r1095.full K N tab), (1564, tab.r990.full K N tab), (1569, tab.r1185.full K N tab),
  (1571, tab.r1182.full K N tab), (1575, tab.r1048.full K N tab), (1590, tab.r997.full K N tab),
  (1595, tab.r1123.full K N tab), (1596, tab.r1050.full K N tab), (1611, tab.r1120.full K N tab),
  (1614, tab.r882.full K N tab), (1615, tab.r881.full K N tab), (1630, tab.r1191.full K N tab),
  (1655, tab.r1168.full K N tab), (1662, tab.r1107.full K N tab), (1663, tab.r1096.full K N tab),
  (1665, tab.r910.full K N tab), (1685, tab.r1106.full K N tab), (1688, tab.r1006.full K N tab),
  (1696, tab.r908.full K N tab), (1699, tab.r1215.full K N tab), (1707, tab.r1097.full K N tab),
  (1717, tab.r996.full K N tab), (1755, tab.r1077.full K N tab), (1767, tab.r869.full K N tab),
  (1774, tab.r1117.full K N tab), (1776, tab.r1102.full K N tab), (1777, tab.r1104.full K N tab),
  (1780, tab.r1092.full K N tab), (1781, tab.r1085.full K N tab), (1783, tab.r846.full K N tab),
  (1784, tab.r1103.full K N tab), (1785, tab.r1100.full K N tab), (1786, tab.r1101.full K N tab),
  (1801, tab.r1177.full K N tab), (1809, tab.r934.full K N tab), (1811, tab.r933.full K N tab),
  (1816, tab.r1184.full K N tab), (1832, tab.r956.full K N tab), (1861, tab.r1093.full K N tab),
  (1863, tab.r1091.full K N tab)]

theorem match2_2_ok : (Nat.beq (bitsOf match2_2) match2_2_bits &&
    matchAll (renum K solPerm) (sol.f) match2_2) = true := by
  decide +kernel

theorem match2_2_vanish : RowsVanish bad value match2_2 :=
  ⟨r1218_vanishes, r847_vanishes, r896_vanishes, r1140_vanishes, r1131_vanishes, r1011_vanishes,
  r917_vanishes, r913_vanishes, r912_vanishes, r949_vanishes, r884_vanishes, r1188_vanishes,
  r1076_vanishes, r1179_vanishes, r1180_vanishes, r1154_vanishes, r1047_vanishes, r937_vanishes,
  r903_vanishes, r902_vanishes, r952_vanishes, r1109_vanishes, r1189_vanishes, r1186_vanishes,
  r1095_vanishes, r990_vanishes, r1185_vanishes, r1182_vanishes, r1048_vanishes, r997_vanishes,
  r1123_vanishes, r1050_vanishes, r1120_vanishes, r882_vanishes, r881_vanishes, r1191_vanishes,
  r1168_vanishes, r1107_vanishes, r1096_vanishes, r910_vanishes, r1106_vanishes, r1006_vanishes,
  r908_vanishes, r1215_vanishes, r1097_vanishes, r996_vanishes, r1077_vanishes, r869_vanishes,
  r1117_vanishes, r1102_vanishes, r1104_vanishes, r1092_vanishes, r1085_vanishes, r846_vanishes,
  r1103_vanishes, r1100_vanishes, r1101_vanishes, r1177_vanishes, r934_vanishes, r933_vanishes,
  r1184_vanishes, r956_vanishes, r1093_vanishes, r1091_vanishes, trivial⟩

-- the numbers of the certificates in the list `match2_3`
number_text match2_3_bits "
1883201000008000200000000000000000c0000000000000000000000000000000000000400120000000000000000000
000000000000000000001008000000004000000000000000000000800000000000804000000000000008000000000000
0000000000000000040000000602100000000007000000400000248230000400022004020c0003000000000f00000000
00004000802a00f000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0"

/-- Certificates with the numbers of their relations. -/
noncomputable def match2_3 : List (ℕ × Form) :=
  [(1864, tab.r1082.full K N tab), (1865, tab.r1086.full K N tab), (1866, tab.r1084.full K N tab),
  (1867, tab.r1081.full K N tab), (1877, tab.r1158.full K N tab), (1879, tab.r863.full K N tab),
  (1881, tab.r1099.full K N tab), (1891, tab.r1156.full K N tab), (1906, tab.r1067.full K N tab),
  (1956, tab.r1094.full K N tab), (1957, tab.r1089.full K N tab), (1958, tab.r1088.full K N tab),
  (1959, tab.r1073.full K N tab), (1996, tab.r877.full K N tab), (1997, tab.r878.full K N tab),
  (2014, tab.r905.full K N tab), (2015, tab.r879.full K N tab), (2021, tab.r875.full K N tab),
  (2030, tab.r871.full K N tab), (2041, tab.r1087.full K N tab), (2045, tab.r1074.full K N tab),
  (2062, tab.r849.full K N tab), (2080, tab.r1178.full K N tab), (2081, tab.r1169.full K N tab),
  (2085, tab.r874.full K N tab), (2091, tab.r1167.full K N tab), (2094, tab.r973.full K N tab),
  (2097, tab.r872.full K N tab), (2122, tab.r865.full K N tab), (2148, tab.r1072.full K N tab),
  (2149, tab.r1062.full K N tab), (2150, tab.r1066.full K N tab), (2192, tab.r936.full K N tab),
  (2197, tab.r924.full K N tab), (2205, tab.r1163.full K N tab), (2206, tab.r866.full K N tab),
  (2238, tab.r1069.full K N tab), (2359, tab.r1090.full K N tab), (2418, tab.r1175.full K N tab),
  (2427, tab.r1173.full K N tab), (2475, tab.r1172.full K N tab), (2562, tab.r1170.full K N tab),
  (2599, tab.r1174.full K N tab), (2608, tab.r1166.full K N tab), (2769, tab.r868.full K N tab),
  (2772, tab.r926.full K N tab), (2786, tab.r1171.full K N tab), (2938, tab.r1164.full K N tab),
  (2939, tab.r1187.full K N tab), (3009, tab.r1176.full K N tab), (3027, tab.r1183.full K N tab),
  (3048, tab.r876.full K N tab), (3057, tab.r1200.full K N tab), (3060, tab.r1201.full K N tab),
  (3061, tab.r1203.full K N tab), (3067, tab.r1023.full K N tab), (3071, tab.r1204.full K N tab),
  (3072, tab.r1205.full K N tab)]

theorem match2_3_ok : (Nat.beq (bitsOf match2_3) match2_3_bits &&
    matchAll (renum K solPerm) (sol.f) match2_3) = true := by
  decide +kernel

theorem match2_3_vanish : RowsVanish bad value match2_3 :=
  ⟨r1082_vanishes, r1086_vanishes, r1084_vanishes, r1081_vanishes, r1158_vanishes, r863_vanishes,
  r1099_vanishes, r1156_vanishes, r1067_vanishes, r1094_vanishes, r1089_vanishes, r1088_vanishes,
  r1073_vanishes, r877_vanishes, r878_vanishes, r905_vanishes, r879_vanishes, r875_vanishes,
  r871_vanishes, r1087_vanishes, r1074_vanishes, r849_vanishes, r1178_vanishes, r1169_vanishes,
  r874_vanishes, r1167_vanishes, r973_vanishes, r872_vanishes, r865_vanishes, r1072_vanishes,
  r1062_vanishes, r1066_vanishes, r936_vanishes, r924_vanishes, r1163_vanishes, r866_vanishes,
  r1069_vanishes, r1090_vanishes, r1175_vanishes, r1173_vanishes, r1172_vanishes, r1170_vanishes,
  r1174_vanishes, r1166_vanishes, r868_vanishes, r926_vanishes, r1171_vanishes, r1164_vanishes,
  r1187_vanishes, r1176_vanishes, r1183_vanishes, r876_vanishes, r1200_vanishes, r1201_vanishes,
  r1203_vanishes, r1023_vanishes, r1204_vanishes, r1205_vanishes, trivial⟩

theorem match2 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match2_0_bits match2_1_bits) (Nat.lor match2_2_bits match2_3_bits)) :=
  (((Bits.of_list _ match2_0_ok (match2_0_vanish))).or
    ((Bits.of_list _ match2_1_ok (match2_1_vanish)))).or
    (((Bits.of_list _ match2_2_ok (match2_2_vanish))).or
    ((Bits.of_list _ match2_3_ok (match2_3_vanish))))

end QED.FourLoop.LoopB.NumB.System
