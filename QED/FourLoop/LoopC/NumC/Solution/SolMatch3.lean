/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System.Vanish3
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion1
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 3

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System.Vanish3` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match3_0`
number_text match3_0_bits "
c20000000800000000b0020000042040000000000000000000800000000000011008018003e008000200000102e00000
000000000000020000080000000000000000000000000000021e20000000008100000000000020000000000000000000
0000020000000001ae000000000000040000000000000000000000000000000000000000000014010000000008000010
580000000000000000000000000000000010000000000000000000000000000000000010000000000100000100000000
00000000000000000000000000000000000000000000000000000000000040120400000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match3_0 : List (ℕ × Form) :=
  [(22, System.tab.r1360.full System.K N System.tab), (29, System.tab.r1318.full System.K N
  System.tab), (32, System.tab.r1317.full System.K N System.tab), (42, System.tab.r1325.full
  System.K N System.tab), (316, System.tab.r1669.full System.K N System.tab), (340,
  System.tab.r1542.full System.K N System.tab), (384, System.tab.r1654.full System.K N
  System.tab), (528, System.tab.r1661.full System.K N System.tab), (663, System.tab.r1560.full
  System.K N System.tab), (664, System.tab.r1541.full System.K N System.tab), (666,
  System.tab.r1543.full System.K N System.tab), (672, System.tab.r1586.full System.K N
  System.tab), (695, System.tab.r1514.full System.K N System.tab), (732, System.tab.r1667.full
  System.K N System.tab), (742, System.tab.r1664.full System.K N System.tab), (744,
  System.tab.r1501.full System.K N System.tab), (926, System.tab.r1574.full System.K N
  System.tab), (981, System.tab.r1683.full System.K N System.tab), (982, System.tab.r1682.full
  System.K N System.tab), (983, System.tab.r1684.full System.K N System.tab), (985,
  System.tab.r1657.full System.K N System.tab), (987, System.tab.r1659.full System.K N
  System.tab), (988, System.tab.r1686.full System.K N System.tab), (1029, System.tab.r1647.full
  System.K N System.tab), (1129, System.tab.r1638.full System.K N System.tab), (1180,
  System.tab.r1585.full System.K N System.tab), (1187, System.tab.r1406.full System.K N
  System.tab), (1225, System.tab.r1160.full System.K N System.tab), (1229, System.tab.r1665.full
  System.K N System.tab), (1230, System.tab.r1688.full System.K N System.tab), (1231,
  System.tab.r1681.full System.K N System.tab), (1232, System.tab.r1666.full System.K N
  System.tab), (1237, System.tab.r1660.full System.K N System.tab), (1359, System.tab.r1641.full
  System.K N System.tab), (1381, System.tab.r1425.full System.K N System.tab), (1457,
  System.tab.r1673.full System.K N System.tab), (1458, System.tab.r1671.full System.K N
  System.tab), (1459, System.tab.r1672.full System.K N System.tab), (1461, System.tab.r1530.full
  System.K N System.tab), (1468, System.tab.r1612.full System.K N System.tab), (1493,
  System.tab.r1212.full System.K N System.tab), (1511, System.tab.r1578.full System.K N
  System.tab), (1521, System.tab.r1581.full System.K N System.tab), (1522, System.tab.r1575.full
  System.K N System.tab), (1523, System.tab.r1563.full System.K N System.tab), (1524,
  System.tab.r1572.full System.K N System.tab), (1525, System.tab.r1562.full System.K N
  System.tab), (1539, System.tab.r1464.full System.K N System.tab), (1540, System.tab.r1430.full
  System.K N System.tab), (1551, System.tab.r1576.full System.K N System.tab), (1560,
  System.tab.r1463.full System.K N System.tab), (1564, System.tab.r1424.full System.K N
  System.tab), (1619, System.tab.r1606.full System.K N System.tab), (1698, System.tab.r1313.full
  System.K N System.tab), (1705, System.tab.r1201.full System.K N System.tab), (1710,
  System.tab.r1320.full System.K N System.tab), (1733, System.tab.r1228.full System.K N
  System.tab), (1744, System.tab.r1580.full System.K N System.tab), (1745, System.tab.r1579.full
  System.K N System.tab), (1747, System.tab.r1557.full System.K N System.tab), (1783,
  System.tab.r1211.full System.K N System.tab), (1813, System.tab.r1630.full System.K N
  System.tab), (1818, System.tab.r1652.full System.K N System.tab), (1819, System.tab.r1611.full
  System.K N System.tab)]

theorem match3_0_ok : (Nat.beq (bitsOf match3_0) match3_0_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match3_0) = true := by
  decide +kernel

theorem match3_0_vanish : RowsVanish bad System.value match3_0 :=
  ⟨System.r1360_vanishes, System.r1318_vanishes, System.r1317_vanishes, System.r1325_vanishes,
  System.r1669_vanishes, System.r1542_vanishes, System.r1654_vanishes, System.r1661_vanishes,
  System.r1560_vanishes, System.r1541_vanishes, System.r1543_vanishes, System.r1586_vanishes,
  System.r1514_vanishes, System.r1667_vanishes, System.r1664_vanishes, System.r1501_vanishes,
  System.r1574_vanishes, System.r1683_vanishes, System.r1682_vanishes, System.r1684_vanishes,
  System.r1657_vanishes, System.r1659_vanishes, System.r1686_vanishes, System.r1647_vanishes,
  System.r1638_vanishes, System.r1585_vanishes, System.r1406_vanishes, System.r1160_vanishes,
  System.r1665_vanishes, System.r1688_vanishes, System.r1681_vanishes, System.r1666_vanishes,
  System.r1660_vanishes, System.r1641_vanishes, System.r1425_vanishes, System.r1673_vanishes,
  System.r1671_vanishes, System.r1672_vanishes, System.r1530_vanishes, System.r1612_vanishes,
  System.r1212_vanishes, System.r1578_vanishes, System.r1581_vanishes, System.r1575_vanishes,
  System.r1563_vanishes, System.r1572_vanishes, System.r1562_vanishes, System.r1464_vanishes,
  System.r1430_vanishes, System.r1576_vanishes, System.r1463_vanishes, System.r1424_vanishes,
  System.r1606_vanishes, System.r1313_vanishes, System.r1201_vanishes, System.r1320_vanishes,
  System.r1228_vanishes, System.r1580_vanishes, System.r1579_vanishes, System.r1557_vanishes,
  System.r1211_vanishes, System.r1630_vanishes, System.r1652_vanishes, System.r1611_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match3_1`
number_text match3_1_bits "
8380e20e440002000010040004909000000800308100100000100500409d204000010040002000020080003000200008
08300000000000000000000605020001093041c000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match3_1 : List (ℕ × Form) :=
  [(1834, System.tab.r1569.full System.K N System.tab), (1835, System.tab.r1566.full System.K N
  System.tab), (1836, System.tab.r1564.full System.K N System.tab), (1842, System.tab.r1573.full
  System.K N System.tab), (1848, System.tab.r1395.full System.K N System.tab), (1849,
  System.tab.r1448.full System.K N System.tab), (1852, System.tab.r1550.full System.K N
  System.tab), (1855, System.tab.r1358.full System.K N System.tab), (1860, System.tab.r1319.full
  System.K N System.tab), (1877, System.tab.r1227.full System.K N System.tab), (1884,
  System.tab.r1185.full System.K N System.tab), (1886, System.tab.r1232.full System.K N
  System.tab), (1893, System.tab.r1382.full System.K N System.tab), (1894, System.tab.r1491.full
  System.K N System.tab), (1976, System.tab.r1311.full System.K N System.tab), (1977,
  System.tab.r1310.full System.K N System.tab), (1983, System.tab.r1399.full System.K N
  System.tab), (1991, System.tab.r1197.full System.K N System.tab), (2009, System.tab.r1431.full
  System.K N System.tab), (2024, System.tab.r1478.full System.K N System.tab), (2025,
  System.tab.r1475.full System.K N System.tab), (2043, System.tab.r1456.full System.K N
  System.tab), (2053, System.tab.r1565.full System.K N System.tab), (2073, System.tab.r1364.full
  System.K N System.tab), (2090, System.tab.r1571.full System.K N System.tab), (2100,
  System.tab.r1298.full System.K N System.tab), (2122, System.tab.r1447.full System.K N
  System.tab), (2129, System.tab.r1605.full System.K N System.tab), (2132, System.tab.r1260.full
  System.K N System.tab), (2134, System.tab.r1262.full System.K N System.tab), (2135,
  System.tab.r1257.full System.K N System.tab), (2136, System.tab.r1256.full System.K N
  System.tab), (2139, System.tab.r1299.full System.K N System.tab), (2146, System.tab.r1186.full
  System.K N System.tab), (2156, System.tab.r1350.full System.K N System.tab), (2158,
  System.tab.r1316.full System.K N System.tab), (2168, System.tab.r1450.full System.K N
  System.tab), (2192, System.tab.r1582.full System.K N System.tab), (2204, System.tab.r1261.full
  System.K N System.tab), (2211, System.tab.r1567.full System.K N System.tab), (2216,
  System.tab.r1253.full System.K N System.tab), (2217, System.tab.r1506.full System.K N
  System.tab), (2231, System.tab.r1255.full System.K N System.tab), (2256, System.tab.r1349.full
  System.K N System.tab), (2259, System.tab.r1366.full System.K N System.tab), (2264,
  System.tab.r1189.full System.K N System.tab), (2267, System.tab.r1381.full System.K N
  System.tab), (2270, System.tab.r1570.full System.K N System.tab), (2286, System.tab.r1187.full
  System.K N System.tab), (2296, System.tab.r1646.full System.K N System.tab), (2317,
  System.tab.r1224.full System.K N System.tab), (2334, System.tab.r1620.full System.K N
  System.tab), (2338, System.tab.r1619.full System.K N System.tab), (2341, System.tab.r1629.full
  System.K N System.tab), (2342, System.tab.r1643.full System.K N System.tab), (2343,
  System.tab.r1628.full System.K N System.tab), (2349, System.tab.r1353.full System.K N
  System.tab), (2353, System.tab.r1422.full System.K N System.tab), (2354, System.tab.r1420.full
  System.K N System.tab), (2355, System.tab.r1419.full System.K N System.tab), (2363,
  System.tab.r1597.full System.K N System.tab), (2364, System.tab.r1642.full System.K N
  System.tab), (2365, System.tab.r1598.full System.K N System.tab), (2371, System.tab.r1286.full
  System.K N System.tab)]

theorem match3_1_ok : (Nat.beq (bitsOf match3_1) match3_1_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match3_1) = true := by
  decide +kernel

theorem match3_1_vanish : RowsVanish bad System.value match3_1 :=
  ⟨System.r1569_vanishes, System.r1566_vanishes, System.r1564_vanishes, System.r1573_vanishes,
  System.r1395_vanishes, System.r1448_vanishes, System.r1550_vanishes, System.r1358_vanishes,
  System.r1319_vanishes, System.r1227_vanishes, System.r1185_vanishes, System.r1232_vanishes,
  System.r1382_vanishes, System.r1491_vanishes, System.r1311_vanishes, System.r1310_vanishes,
  System.r1399_vanishes, System.r1197_vanishes, System.r1431_vanishes, System.r1478_vanishes,
  System.r1475_vanishes, System.r1456_vanishes, System.r1565_vanishes, System.r1364_vanishes,
  System.r1571_vanishes, System.r1298_vanishes, System.r1447_vanishes, System.r1605_vanishes,
  System.r1260_vanishes, System.r1262_vanishes, System.r1257_vanishes, System.r1256_vanishes,
  System.r1299_vanishes, System.r1186_vanishes, System.r1350_vanishes, System.r1316_vanishes,
  System.r1450_vanishes, System.r1582_vanishes, System.r1261_vanishes, System.r1567_vanishes,
  System.r1253_vanishes, System.r1506_vanishes, System.r1255_vanishes, System.r1349_vanishes,
  System.r1366_vanishes, System.r1189_vanishes, System.r1381_vanishes, System.r1570_vanishes,
  System.r1187_vanishes, System.r1646_vanishes, System.r1224_vanishes, System.r1620_vanishes,
  System.r1619_vanishes, System.r1629_vanishes, System.r1643_vanishes, System.r1628_vanishes,
  System.r1353_vanishes, System.r1422_vanishes, System.r1420_vanishes, System.r1419_vanishes,
  System.r1597_vanishes, System.r1642_vanishes, System.r1598_vanishes, System.r1286_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match3_2`
number_text match3_2_bits "
2c00300ad02000100004640040a004204050000180002e0001100010110840000000000000840cc00184804000000010
0000200000009001a8800010000000090000008580000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match3_2 : List (ℕ × Form) :=
  [(2383, System.tab.r1636.full System.K N System.tab), (2384, System.tab.r1637.full System.K N
  System.tab), (2386, System.tab.r1184.full System.K N System.tab), (2391, System.tab.r1461.full
  System.K N System.tab), (2416, System.tab.r1594.full System.K N System.tab), (2419,
  System.tab.r1295.full System.K N System.tab), (2452, System.tab.r1631.full System.K N
  System.tab), (2471, System.tab.r1614.full System.K N System.tab), (2475, System.tab.r1368.full
  System.K N System.tab), (2477, System.tab.r1462.full System.K N System.tab), (2479,
  System.tab.r1289.full System.K N System.tab), (2480, System.tab.r1376.full System.K N
  System.tab), (2492, System.tab.r1568.full System.K N System.tab), (2495, System.tab.r1278.full
  System.K N System.tab), (2525, System.tab.r1194.full System.K N System.tab), (2548,
  System.tab.r1340.full System.K N System.tab), (2582, System.tab.r1351.full System.K N
  System.tab), (2591, System.tab.r1554.full System.K N System.tab), (2594, System.tab.r1438.full
  System.K N System.tab), (2599, System.tab.r1393.full System.K N System.tab), (2600,
  System.tab.r1203.full System.K N System.tab), (2614, System.tab.r1639.full System.K N
  System.tab), (2615, System.tab.r1590.full System.K N System.tab), (2618, System.tab.r1640.full
  System.K N System.tab), (2619, System.tab.r1589.full System.K N System.tab), (2626,
  System.tab.r1644.full System.K N System.tab), (2631, System.tab.r1476.full System.K N
  System.tab), (2686, System.tab.r1356.full System.K N System.tab), (2691, System.tab.r1397.full
  System.K N System.tab), (2696, System.tab.r1391.full System.K N System.tab), (2700,
  System.tab.r1191.full System.K N System.tab), (2708, System.tab.r1617.full System.K N
  System.tab), (2724, System.tab.r1519.full System.K N System.tab), (2728, System.tab.r1182.full
  System.K N System.tab), (2745, System.tab.r1621.full System.K N System.tab), (2746,
  System.tab.r1291.full System.K N System.tab), (2747, System.tab.r1626.full System.K N
  System.tab), (2749, System.tab.r1615.full System.K N System.tab), (2767, System.tab.r1416.full
  System.K N System.tab), (2768, System.tab.r1527.full System.K N System.tab), (2788,
  System.tab.r1277.full System.K N System.tab), (2790, System.tab.r1293.full System.K N
  System.tab), (2798, System.tab.r1532.full System.K N System.tab), (2805, System.tab.r1539.full
  System.K N System.tab), (2810, System.tab.r1593.full System.K N System.tab), (2821,
  System.tab.r1618.full System.K N System.tab), (2823, System.tab.r1591.full System.K N
  System.tab), (2830, System.tab.r1324.full System.K N System.tab), (2842, System.tab.r1180.full
  System.K N System.tab), (2845, System.tab.r1276.full System.K N System.tab), (2846,
  System.tab.r1178.full System.K N System.tab), (2850, System.tab.r1292.full System.K N
  System.tab), (2868, System.tab.r1689.full System.K N System.tab), (2885, System.tab.r1592.full
  System.K N System.tab), (2892, System.tab.r1198.full System.K N System.tab), (2894,
  System.tab.r1193.full System.K N System.tab), (2895, System.tab.r1192.full System.K N
  System.tab), (2897, System.tab.r1246.full System.K N System.tab), (2899, System.tab.r1199.full
  System.K N System.tab), (2908, System.tab.r1367.full System.K N System.tab), (2909,
  System.tab.r1388.full System.K N System.tab), (2922, System.tab.r1273.full System.K N
  System.tab), (2923, System.tab.r1540.full System.K N System.tab), (2925, System.tab.r1254.full
  System.K N System.tab)]

theorem match3_2_ok : (Nat.beq (bitsOf match3_2) match3_2_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match3_2) = true := by
  decide +kernel

theorem match3_2_vanish : RowsVanish bad System.value match3_2 :=
  ⟨System.r1636_vanishes, System.r1637_vanishes, System.r1184_vanishes, System.r1461_vanishes,
  System.r1594_vanishes, System.r1295_vanishes, System.r1631_vanishes, System.r1614_vanishes,
  System.r1368_vanishes, System.r1462_vanishes, System.r1289_vanishes, System.r1376_vanishes,
  System.r1568_vanishes, System.r1278_vanishes, System.r1194_vanishes, System.r1340_vanishes,
  System.r1351_vanishes, System.r1554_vanishes, System.r1438_vanishes, System.r1393_vanishes,
  System.r1203_vanishes, System.r1639_vanishes, System.r1590_vanishes, System.r1640_vanishes,
  System.r1589_vanishes, System.r1644_vanishes, System.r1476_vanishes, System.r1356_vanishes,
  System.r1397_vanishes, System.r1391_vanishes, System.r1191_vanishes, System.r1617_vanishes,
  System.r1519_vanishes, System.r1182_vanishes, System.r1621_vanishes, System.r1291_vanishes,
  System.r1626_vanishes, System.r1615_vanishes, System.r1416_vanishes, System.r1527_vanishes,
  System.r1277_vanishes, System.r1293_vanishes, System.r1532_vanishes, System.r1539_vanishes,
  System.r1593_vanishes, System.r1618_vanishes, System.r1591_vanishes, System.r1324_vanishes,
  System.r1180_vanishes, System.r1276_vanishes, System.r1178_vanishes, System.r1292_vanishes,
  System.r1689_vanishes, System.r1592_vanishes, System.r1198_vanishes, System.r1193_vanishes,
  System.r1192_vanishes, System.r1246_vanishes, System.r1199_vanishes, System.r1367_vanishes,
  System.r1388_vanishes, System.r1273_vanishes, System.r1540_vanishes, System.r1254_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match3_3`
number_text match3_3_bits "
410400000000000000000c0080004216707129e1001010000210010101800000000b0811040000000800008001200001
4402000081c1a02002000020000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match3_3 : List (ℕ × Form) :=
  [(2937, System.tab.r1279.full System.K N System.tab), (2957, System.tab.r1268.full System.K N
  System.tab), (2969, System.tab.r1181.full System.K N System.tab), (2977, System.tab.r1402.full
  System.K N System.tab), (2979, System.tab.r1396.full System.K N System.tab), (2980,
  System.tab.r1400.full System.K N System.tab), (2986, System.tab.r1365.full System.K N
  System.tab), (2987, System.tab.r1362.full System.K N System.tab), (2988, System.tab.r1361.full
  System.K N System.tab), (2995, System.tab.r1275.full System.K N System.tab), (3013,
  System.tab.r1555.full System.K N System.tab), (3022, System.tab.r1177.full System.K N
  System.tab), (3026, System.tab.r1455.full System.K N System.tab), (3028, System.tab.r1449.full
  System.K N System.tab), (3049, System.tab.r1524.full System.K N System.tab), (3052,
  System.tab.r1252.full System.K N System.tab), (3067, System.tab.r1404.full System.K N
  System.tab), (3087, System.tab.r1556.full System.K N System.tab), (3118, System.tab.r1394.full
  System.K N System.tab), (3124, System.tab.r1408.full System.K N System.tab), (3128,
  System.tab.r1403.full System.K N System.tab), (3135, System.tab.r1338.full System.K N
  System.tab), (3140, System.tab.r1359.full System.K N System.tab), (3141, System.tab.r1398.full
  System.K N System.tab), (3143, System.tab.r1522.full System.K N System.tab), (3179,
  System.tab.r1392.full System.K N System.tab), (3180, System.tab.r1387.full System.K N
  System.tab), (3188, System.tab.r1389.full System.K N System.tab), (3196, System.tab.r1390.full
  System.K N System.tab), (3208, System.tab.r1250.full System.K N System.tab), (3213,
  System.tab.r1334.full System.K N System.tab), (3232, System.tab.r1247.full System.K N
  System.tab), (3240, System.tab.r1248.full System.K N System.tab), (3252, System.tab.r1355.full
  System.K N System.tab), (3257, System.tab.r1348.full System.K N System.tab), (3258,
  System.tab.r1336.full System.K N System.tab), (3259, System.tab.r1342.full System.K N
  System.tab), (3260, System.tab.r1339.full System.K N System.tab), (3263, System.tab.r1372.full
  System.K N System.tab), (3265, System.tab.r1405.full System.K N System.tab), (3268,
  System.tab.r1518.full System.K N System.tab), (3272, System.tab.r1384.full System.K N
  System.tab), (3273, System.tab.r1272.full System.K N System.tab), (3274, System.tab.r1346.full
  System.K N System.tab), (3280, System.tab.r1513.full System.K N System.tab), (3281,
  System.tab.r1385.full System.K N System.tab), (3282, System.tab.r1309.full System.K N
  System.tab), (3285, System.tab.r1401.full System.K N System.tab), (3286, System.tab.r1335.full
  System.K N System.tab), (3288, System.tab.r1380.full System.K N System.tab), (3293,
  System.tab.r1347.full System.K N System.tab), (3298, System.tab.r1344.full System.K N
  System.tab), (3315, System.tab.r1516.full System.K N System.tab), (3326, System.tab.r1525.full
  System.K N System.tab), (3327, System.tab.r1343.full System.K N System.tab), (3398,
  System.tab.r1599.full System.K N System.tab), (3404, System.tab.r1251.full System.K N
  System.tab), (3410, System.tab.r1662.full System.K N System.tab)]

theorem match3_3_ok : (Nat.beq (bitsOf match3_3) match3_3_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match3_3) = true := by
  decide +kernel

theorem match3_3_vanish : RowsVanish bad System.value match3_3 :=
  ⟨System.r1279_vanishes, System.r1268_vanishes, System.r1181_vanishes, System.r1402_vanishes,
  System.r1396_vanishes, System.r1400_vanishes, System.r1365_vanishes, System.r1362_vanishes,
  System.r1361_vanishes, System.r1275_vanishes, System.r1555_vanishes, System.r1177_vanishes,
  System.r1455_vanishes, System.r1449_vanishes, System.r1524_vanishes, System.r1252_vanishes,
  System.r1404_vanishes, System.r1556_vanishes, System.r1394_vanishes, System.r1408_vanishes,
  System.r1403_vanishes, System.r1338_vanishes, System.r1359_vanishes, System.r1398_vanishes,
  System.r1522_vanishes, System.r1392_vanishes, System.r1387_vanishes, System.r1389_vanishes,
  System.r1390_vanishes, System.r1250_vanishes, System.r1334_vanishes, System.r1247_vanishes,
  System.r1248_vanishes, System.r1355_vanishes, System.r1348_vanishes, System.r1336_vanishes,
  System.r1342_vanishes, System.r1339_vanishes, System.r1372_vanishes, System.r1405_vanishes,
  System.r1518_vanishes, System.r1384_vanishes, System.r1272_vanishes, System.r1346_vanishes,
  System.r1513_vanishes, System.r1385_vanishes, System.r1309_vanishes, System.r1401_vanishes,
  System.r1335_vanishes, System.r1380_vanishes, System.r1347_vanishes, System.r1344_vanishes,
  System.r1516_vanishes, System.r1525_vanishes, System.r1343_vanishes, System.r1599_vanishes,
  System.r1251_vanishes, System.r1662_vanishes, trivial⟩

theorem match3 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match3_0_bits match3_1_bits) (Nat.lor match3_2_bits match3_3_bits)) :=
  (((Bits.of_portion portion1 _ match3_0_ok (match3_0_vanish))).or
    ((Bits.of_portion portion1 _ match3_1_ok (match3_1_vanish)))).or
    (((Bits.of_portion portion1 _ match3_2_ok (match3_2_vanish))).or
    ((Bits.of_portion portion1 _ match3_3_ok (match3_3_vanish))))

end QED.FourLoop.LoopC.NumC.Solution
