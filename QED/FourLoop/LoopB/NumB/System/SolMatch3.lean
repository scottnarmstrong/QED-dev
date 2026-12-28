/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Vanish3
public import QED.FourLoop.LoopB.NumB.System.SolData
public import QED.FourLoop.LoopB.RenumberText
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 3

The stored forms are those of the certificates of the file `Vanish3` in the new order of the
columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match3_0`
number_text match3_0_bits "
1a8020000020208008000002002508000008080000200000061190000008001000100000000078000008000000000000
0000c404800d000000000400800000007400400000000b79b88000000000000000003000400020000000000000000000
40000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match3_0 : List (ℕ × Form) :=
  [(30, tab.r1255.full K N tab), (109, tab.r1540.full K N tab), (126, tab.r1264.full K N tab),
  (140, tab.r1248.full K N tab), (141, tab.r1461.full K N tab), (215, tab.r1563.full K N tab),
  (219, tab.r1311.full K N tab), (220, tab.r1249.full K N tab), (221, tab.r1247.full K N tab),
  (223, tab.r1246.full K N tab), (224, tab.r1498.full K N tab), (227, tab.r1588.full K N tab),
  (228, tab.r1571.full K N tab), (229, tab.r1581.full K N tab), (230, tab.r1580.full K N tab),
  (232, tab.r1576.full K N tab), (233, tab.r1587.full K N tab), (235, tab.r1560.full K N tab),
  (270, tab.r1584.full K N tab), (282, tab.r1453.full K N tab), (284, tab.r1442.full K N tab),
  (285, tab.r1440.full K N tab), (286, tab.r1449.full K N tab), (319, tab.r1308.full K N tab),
  (330, tab.r1539.full K N tab), (368, tab.r1646.full K N tab), (370, tab.r1360.full K N tab),
  (371, tab.r1232.full K N tab), (383, tab.r1565.full K N tab), (386, tab.r1612.full K N tab),
  (394, tab.r1310.full K N tab), (398, tab.r1575.full K N tab), (399, tab.r1569.full K N tab),
  (467, tab.r1411.full K N tab), (491, tab.r1452.full K N tab), (492, tab.r1451.full K N tab),
  (493, tab.r1445.full K N tab), (494, tab.r1444.full K N tab), (532, tab.r1278.full K N tab),
  (548, tab.r1307.full K N tab), (563, tab.r1244.full K N tab), (588, tab.r1381.full K N tab),
  (591, tab.r1555.full K N tab), (592, tab.r1634.full K N tab), (596, tab.r1649.full K N tab),
  (601, tab.r1482.full K N tab), (602, tab.r1456.full K N tab), (629, tab.r1228.full K N tab),
  (651, tab.r1454.full K N tab), (659, tab.r1229.full K N tab), (683, tab.r1513.full K N tab),
  (688, tab.r1557.full K N tab), (690, tab.r1441.full K N tab), (693, tab.r1443.full K N tab),
  (705, tab.r1543.full K N tab), (731, tab.r1590.full K N tab), (743, tab.r1325.full K N tab),
  (749, tab.r1306.full K N tab), (757, tab.r1293.full K N tab), (781, tab.r1647.full K N tab),
  (791, tab.r1640.full K N tab), (793, tab.r1623.full K N tab), (795, tab.r1545.full K N tab),
  (796, tab.r1624.full K N tab)]

theorem match3_0_ok : (Nat.beq (bitsOf match3_0) match3_0_bits &&
    matchAll (renum K solPerm) (sol.f) match3_0) = true := by
  decide +kernel

theorem match3_0_vanish : RowsVanish bad value match3_0 :=
  ⟨r1255_vanishes, r1540_vanishes, r1264_vanishes, r1248_vanishes, r1461_vanishes, r1563_vanishes,
  r1311_vanishes, r1249_vanishes, r1247_vanishes, r1246_vanishes, r1498_vanishes, r1588_vanishes,
  r1571_vanishes, r1581_vanishes, r1580_vanishes, r1576_vanishes, r1587_vanishes, r1560_vanishes,
  r1584_vanishes, r1453_vanishes, r1442_vanishes, r1440_vanishes, r1449_vanishes, r1308_vanishes,
  r1539_vanishes, r1646_vanishes, r1360_vanishes, r1232_vanishes, r1565_vanishes, r1612_vanishes,
  r1310_vanishes, r1575_vanishes, r1569_vanishes, r1411_vanishes, r1452_vanishes, r1451_vanishes,
  r1445_vanishes, r1444_vanishes, r1278_vanishes, r1307_vanishes, r1244_vanishes, r1381_vanishes,
  r1555_vanishes, r1634_vanishes, r1649_vanishes, r1482_vanishes, r1456_vanishes, r1228_vanishes,
  r1454_vanishes, r1229_vanishes, r1513_vanishes, r1557_vanishes, r1441_vanishes, r1443_vanishes,
  r1543_vanishes, r1590_vanishes, r1325_vanishes, r1306_vanishes, r1293_vanishes, r1647_vanishes,
  r1640_vanishes, r1623_vanishes, r1545_vanishes, r1624_vanishes, trivial⟩

-- the numbers of the certificates in the list `match3_1`
number_text match3_1_bits "
840000040393801024570020003fe317bc08000020098021700601c00002001400004218008000000006000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match3_1 : List (ℕ × Form) :=
  [(809, tab.r1617.full K N tab), (810, tab.r1605.full K N tab), (847, tab.r1499.full K N tab),
  (859, tab.r1503.full K N tab), (860, tab.r1402.full K N tab), (865, tab.r1550.full K N tab),
  (870, tab.r1431.full K N tab), (890, tab.r1323.full K N tab), (892, tab.r1329.full K N tab),
  (905, tab.r1407.full K N tab), (926, tab.r1591.full K N tab), (927, tab.r1642.full K N tab),
  (928, tab.r1615.full K N tab), (937, tab.r1356.full K N tab), (938, tab.r1355.full K N tab),
  (948, tab.r1327.full K N tab), (949, tab.r1324.full K N tab), (950, tab.r1330.full K N tab),
  (952, tab.r1290.full K N tab), (957, tab.r1538.full K N tab), (967, tab.r1635.full K N tab),
  (968, tab.r1352.full K N tab), (971, tab.r1604.full K N tab), (981, tab.r1416.full K N tab),
  (1003, tab.r1414.full K N tab), (1010, tab.r1627.full K N tab), (1011, tab.r1532.full K N tab),
  (1012, tab.r1536.full K N tab), (1013, tab.r1501.full K N tab), (1015, tab.r1500.full K N tab),
  (1016, tab.r1485.full K N tab), (1017, tab.r1484.full K N tab), (1018, tab.r1406.full K N tab),
  (1020, tab.r1476.full K N tab), (1024, tab.r1354.full K N tab), (1025, tab.r1353.full K N tab),
  (1029, tab.r1428.full K N tab), (1030, tab.r1439.full K N tab), (1031, tab.r1433.full K N tab),
  (1032, tab.r1434.full K N tab), (1033, tab.r1430.full K N tab), (1034, tab.r1429.full K N tab),
  (1035, tab.r1432.full K N tab), (1036, tab.r1427.full K N tab), (1037, tab.r1423.full K N tab),
  (1053, tab.r1410.full K N tab), (1064, tab.r1641.full K N tab), (1065, tab.r1607.full K N tab),
  (1066, tab.r1609.full K N tab), (1068, tab.r1481.full K N tab), (1070, tab.r1648.full K N tab),
  (1074, tab.r1620.full K N tab), (1077, tab.r1522.full K N tab), (1084, tab.r1371.full K N tab),
  (1095, tab.r1328.full K N tab), (1096, tab.r1321.full K N tab), (1097, tab.r1305.full K N tab),
  (1100, tab.r1326.full K N tab), (1103, tab.r1514.full K N tab), (1104, tab.r1505.full K N tab),
  (1105, tab.r1638.full K N tab), (1114, tab.r1448.full K N tab), (1138, tab.r1533.full K N tab),
  (1143, tab.r1401.full K N tab)]

theorem match3_1_ok : (Nat.beq (bitsOf match3_1) match3_1_bits &&
    matchAll (renum K solPerm) (sol.f) match3_1) = true := by
  decide +kernel

theorem match3_1_vanish : RowsVanish bad value match3_1 :=
  ⟨r1617_vanishes, r1605_vanishes, r1499_vanishes, r1503_vanishes, r1402_vanishes, r1550_vanishes,
  r1431_vanishes, r1323_vanishes, r1329_vanishes, r1407_vanishes, r1591_vanishes, r1642_vanishes,
  r1615_vanishes, r1356_vanishes, r1355_vanishes, r1327_vanishes, r1324_vanishes, r1330_vanishes,
  r1290_vanishes, r1538_vanishes, r1635_vanishes, r1352_vanishes, r1604_vanishes, r1416_vanishes,
  r1414_vanishes, r1627_vanishes, r1532_vanishes, r1536_vanishes, r1501_vanishes, r1500_vanishes,
  r1485_vanishes, r1484_vanishes, r1406_vanishes, r1476_vanishes, r1354_vanishes, r1353_vanishes,
  r1428_vanishes, r1439_vanishes, r1433_vanishes, r1434_vanishes, r1430_vanishes, r1429_vanishes,
  r1432_vanishes, r1427_vanishes, r1423_vanishes, r1410_vanishes, r1641_vanishes, r1607_vanishes,
  r1609_vanishes, r1481_vanishes, r1648_vanishes, r1620_vanishes, r1522_vanishes, r1371_vanishes,
  r1328_vanishes, r1321_vanishes, r1305_vanishes, r1326_vanishes, r1514_vanishes, r1505_vanishes,
  r1638_vanishes, r1448_vanishes, r1533_vanishes, r1401_vanishes, trivial⟩

-- the numbers of the certificates in the list `match3_2`
number_text match3_2_bits "
2000048500000008003000000000c9c1000071a0030000080008100001b0000802000000002a000061040e2000004008
400001c0a1bd880000250400000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match3_2 : List (ℕ × Form) :=
  [(1146, tab.r1373.full K N tab), (1152, tab.r1450.full K N tab), (1154, tab.r1447.full K N tab),
  (1157, tab.r1438.full K N tab), (1179, tab.r1403.full K N tab), (1183, tab.r1551.full K N tab),
  (1184, tab.r1553.full K N tab), (1186, tab.r1548.full K N tab), (1187, tab.r1547.full K N tab),
  (1188, tab.r1546.full K N tab), (1189, tab.r1639.full K N tab), (1191, tab.r1633.full K N tab),
  (1192, tab.r1632.full K N tab), (1197, tab.r1594.full K N tab), (1199, tab.r1603.full K N tab),
  (1206, tab.r1480.full K N tab), (1207, tab.r1598.full K N tab), (1208, tab.r1374.full K N tab),
  (1230, tab.r1524.full K N tab), (1235, tab.r1537.full K N tab), (1246, tab.r1412.full K N tab),
  (1269, tab.r1637.full K N tab), (1273, tab.r1491.full K N tab), (1274, tab.r1509.full K N tab),
  (1275, tab.r1516.full K N tab), (1282, tab.r1425.full K N tab), (1288, tab.r1534.full K N tab),
  (1293, tab.r1227.full K N tab), (1294, tab.r1405.full K N tab), (1313, tab.r1544.full K N tab),
  (1315, tab.r1616.full K N tab), (1317, tab.r1636.full K N tab), (1353, tab.r1630.full K N tab),
  (1363, tab.r1413.full K N tab), (1380, tab.r1504.full K N tab), (1381, tab.r1525.full K N tab),
  (1383, tab.r1497.full K N tab), (1384, tab.r1490.full K N tab), (1404, tab.r1409.full K N tab),
  (1411, tab.r1457.full K N tab), (1427, tab.r1541.full K N tab), (1448, tab.r1493.full K N tab),
  (1449, tab.r1535.full K N tab), (1461, tab.r1489.full K N tab), (1463, tab.r1472.full K N tab),
  (1464, tab.r1468.full K N tab), (1468, tab.r1424.full K N tab), (1469, tab.r1437.full K N tab),
  (1470, tab.r1436.full K N tab), (1488, tab.r1602.full K N tab), (1494, tab.r1629.full K N tab),
  (1495, tab.r1606.full K N tab), (1496, tab.r1600.full K N tab), (1499, tab.r1614.full K N tab),
  (1502, tab.r1394.full K N tab), (1503, tab.r1596.full K N tab), (1540, tab.r1458.full K N tab),
  (1541, tab.r1467.full K N tab), (1555, tab.r1531.full K N tab), (1584, tab.r1595.full K N tab),
  (1586, tab.r1611.full K N tab), (1591, tab.r1593.full K N tab), (1594, tab.r1494.full K N tab),
  (1613, tab.r1527.full K N tab)]

theorem match3_2_ok : (Nat.beq (bitsOf match3_2) match3_2_bits &&
    matchAll (renum K solPerm) (sol.f) match3_2) = true := by
  decide +kernel

theorem match3_2_vanish : RowsVanish bad value match3_2 :=
  ⟨r1373_vanishes, r1450_vanishes, r1447_vanishes, r1438_vanishes, r1403_vanishes, r1551_vanishes,
  r1553_vanishes, r1548_vanishes, r1547_vanishes, r1546_vanishes, r1639_vanishes, r1633_vanishes,
  r1632_vanishes, r1594_vanishes, r1603_vanishes, r1480_vanishes, r1598_vanishes, r1374_vanishes,
  r1524_vanishes, r1537_vanishes, r1412_vanishes, r1637_vanishes, r1491_vanishes, r1509_vanishes,
  r1516_vanishes, r1425_vanishes, r1534_vanishes, r1227_vanishes, r1405_vanishes, r1544_vanishes,
  r1616_vanishes, r1636_vanishes, r1630_vanishes, r1413_vanishes, r1504_vanishes, r1525_vanishes,
  r1497_vanishes, r1490_vanishes, r1409_vanishes, r1457_vanishes, r1541_vanishes, r1493_vanishes,
  r1535_vanishes, r1489_vanishes, r1472_vanishes, r1468_vanishes, r1424_vanishes, r1437_vanishes,
  r1436_vanishes, r1602_vanishes, r1629_vanishes, r1606_vanishes, r1600_vanishes, r1614_vanishes,
  r1394_vanishes, r1596_vanishes, r1458_vanishes, r1467_vanishes, r1531_vanishes, r1595_vanishes,
  r1611_vanishes, r1593_vanishes, r1494_vanishes, r1527_vanishes, trivial⟩

-- the numbers of the certificates in the list `match3_3`
number_text match3_3_bits "
40000a000000000000000000000000000000000400001000000000010000000000080000000020200100000000000000
000000000000204000100000000000000000000000000090000000000000110000000000000000000000000000000000
000000400002000880200000000200000000000000000000000000000000000100000000000224eec001800100000101
900000000008004020118000000200400000000000000200000000800010180000088002000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match3_3 : List (ℕ × Form) :=
  [(1617, tab.r1529.full K N tab), (1631, tab.r1601.full K N tab), (1635, tab.r1618.full K N tab),
  (1659, tab.r1435.full K N tab), (1660, tab.r1415.full K N tab), (1668, tab.r1530.full K N tab),
  (1687, tab.r1395.full K N tab), (1721, tab.r1351.full K N tab), (1782, tab.r1483.full K N tab),
  (1793, tab.r1470.full K N tab), (1823, tab.r1528.full K N tab), (1824, tab.r1512.full K N tab),
  (1828, tab.r1508.full K N tab), (1837, tab.r1526.full K N tab), (1846, tab.r1597.full K N tab),
  (1859, tab.r1421.full K N tab), (1900, tab.r1519.full K N tab), (1903, tab.r1393.full K N tab),
  (1904, tab.r1392.full K N tab), (1912, tab.r1599.full K N tab), (1936, tab.r1463.full K N tab),
  (1951, tab.r1396.full K N tab), (1952, tab.r1473.full K N tab), (1966, tab.r1474.full K N tab),
  (1967, tab.r1515.full K N tab), (1969, tab.r1511.full K N tab), (1970, tab.r1521.full K N tab),
  (1971, tab.r1495.full K N tab), (1973, tab.r1510.full K N tab), (1974, tab.r1523.full K N tab),
  (1975, tab.r1520.full K N tab), (1978, tab.r1507.full K N tab), (1981, tab.r1506.full K N tab),
  (1985, tab.r1488.full K N tab), (2032, tab.r1397.full K N tab), (2177, tab.r1518.full K N tab),
  (2213, tab.r1619.full K N tab), (2223, tab.r1487.full K N tab), (2227, tab.r1469.full K N tab),
  (2241, tab.r1391.full K N tab), (2262, tab.r1398.full K N tab), (2424, tab.r1542.full K N tab),
  (2428, tab.r1465.full K N tab), (2484, tab.r1552.full K N tab), (2487, tab.r1479.full K N tab),
  (2596, tab.r1420.full K N tab), (2614, tab.r1478.full K N tab), (2621, tab.r1446.full K N tab),
  (2728, tab.r1464.full K N tab), (2741, tab.r1549.full K N tab), (2749, tab.r1466.full K N tab),
  (2787, tab.r1626.full K N tab), (2832, tab.r1608.full K N tab), (2876, tab.r1496.full K N tab),
  (2898, tab.r1558.full K N tab), (3033, tab.r1554.full K N tab), (3035, tab.r1622.full K N tab),
  (3054, tab.r1556.full K N tab)]

theorem match3_3_ok : (Nat.beq (bitsOf match3_3) match3_3_bits &&
    matchAll (renum K solPerm) (sol.f) match3_3) = true := by
  decide +kernel

theorem match3_3_vanish : RowsVanish bad value match3_3 :=
  ⟨r1529_vanishes, r1601_vanishes, r1618_vanishes, r1435_vanishes, r1415_vanishes, r1530_vanishes,
  r1395_vanishes, r1351_vanishes, r1483_vanishes, r1470_vanishes, r1528_vanishes, r1512_vanishes,
  r1508_vanishes, r1526_vanishes, r1597_vanishes, r1421_vanishes, r1519_vanishes, r1393_vanishes,
  r1392_vanishes, r1599_vanishes, r1463_vanishes, r1396_vanishes, r1473_vanishes, r1474_vanishes,
  r1515_vanishes, r1511_vanishes, r1521_vanishes, r1495_vanishes, r1510_vanishes, r1523_vanishes,
  r1520_vanishes, r1507_vanishes, r1506_vanishes, r1488_vanishes, r1397_vanishes, r1518_vanishes,
  r1619_vanishes, r1487_vanishes, r1469_vanishes, r1391_vanishes, r1398_vanishes, r1542_vanishes,
  r1465_vanishes, r1552_vanishes, r1479_vanishes, r1420_vanishes, r1478_vanishes, r1446_vanishes,
  r1464_vanishes, r1549_vanishes, r1466_vanishes, r1626_vanishes, r1608_vanishes, r1496_vanishes,
  r1558_vanishes, r1554_vanishes, r1622_vanishes, r1556_vanishes, trivial⟩

theorem match3 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match3_0_bits match3_1_bits) (Nat.lor match3_2_bits match3_3_bits)) :=
  (((Bits.of_list _ match3_0_ok (match3_0_vanish))).or
    ((Bits.of_list _ match3_1_ok (match3_1_vanish)))).or
    (((Bits.of_list _ match3_2_ok (match3_2_vanish))).or
    ((Bits.of_list _ match3_3_ok (match3_3_vanish))))

end QED.FourLoop.LoopB.NumB.System
