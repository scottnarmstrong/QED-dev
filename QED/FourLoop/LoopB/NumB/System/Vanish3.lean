/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Ready
public import QED.FourLoop.LoopB.NumB.System.Rows6
public import QED.FourLoop.LoopB.NumB.System.Rows7
public import QED.FourLoop.LoopB.NumB.System.Rows8

/-!
# The relations of the certificates at `d = 4`, part 3

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

theorem r1227_vanishes : (tab.r1227.full K N tab).Vanishes bad value :=
  r1227_ok.vanishes tab_ready (by decide +kernel)

theorem r1228_vanishes : (tab.r1228.full K N tab).Vanishes bad value :=
  r1228_ok.vanishes tab_ready (by decide +kernel)

theorem r1229_vanishes : (tab.r1229.full K N tab).Vanishes bad value :=
  r1229_ok.vanishes tab_ready (by decide +kernel)

theorem r1232_vanishes : (tab.r1232.full K N tab).Vanishes bad value :=
  r1232_ok.vanishes tab_ready (by decide +kernel)

theorem r1244_vanishes : (tab.r1244.full K N tab).Vanishes bad value :=
  r1244_ok.vanishes tab_ready (by decide +kernel)

theorem r1246_vanishes : (tab.r1246.full K N tab).Vanishes bad value :=
  r1246_ok.vanishes tab_ready (by decide +kernel)

theorem r1247_vanishes : (tab.r1247.full K N tab).Vanishes bad value :=
  r1247_ok.vanishes tab_ready (by decide +kernel)

theorem r1248_vanishes : (tab.r1248.full K N tab).Vanishes bad value :=
  r1248_ok.vanishes tab_ready (by decide +kernel)

theorem r1249_vanishes : (tab.r1249.full K N tab).Vanishes bad value :=
  r1249_ok.vanishes tab_ready (by decide +kernel)

theorem r1255_vanishes : (tab.r1255.full K N tab).Vanishes bad value :=
  r1255_ok.vanishes tab_ready (by decide +kernel)

theorem r1264_vanishes : (tab.r1264.full K N tab).Vanishes bad value :=
  r1264_ok.vanishes tab_ready (by decide +kernel)

theorem r1278_vanishes : (tab.r1278.full K N tab).Vanishes bad value :=
  r1278_ok.vanishes tab_ready (by decide +kernel)

theorem r1290_vanishes : (tab.r1290.full K N tab).Vanishes bad value :=
  r1290_ok.vanishes tab_ready (by decide +kernel)

theorem r1293_vanishes : (tab.r1293.full K N tab).Vanishes bad value :=
  r1293_ok.vanishes tab_ready (by decide +kernel)

theorem r1305_vanishes : (tab.r1305.full K N tab).Vanishes bad value :=
  r1305_ok.vanishes tab_ready (by decide +kernel)

theorem r1306_vanishes : (tab.r1306.full K N tab).Vanishes bad value :=
  r1306_ok.vanishes tab_ready (by decide +kernel)

theorem r1307_vanishes : (tab.r1307.full K N tab).Vanishes bad value :=
  r1307_ok.vanishes tab_ready (by decide +kernel)

theorem r1308_vanishes : (tab.r1308.full K N tab).Vanishes bad value :=
  r1308_ok.vanishes tab_ready (by decide +kernel)

theorem r1310_vanishes : (tab.r1310.full K N tab).Vanishes bad value :=
  r1310_ok.vanishes tab_ready (by decide +kernel)

theorem r1311_vanishes : (tab.r1311.full K N tab).Vanishes bad value :=
  r1311_ok.vanishes tab_ready (by decide +kernel)

theorem r1321_vanishes : (tab.r1321.full K N tab).Vanishes bad value :=
  r1321_ok.vanishes tab_ready (by decide +kernel)

theorem r1323_vanishes : (tab.r1323.full K N tab).Vanishes bad value :=
  r1323_ok.vanishes tab_ready (by decide +kernel)

theorem r1324_vanishes : (tab.r1324.full K N tab).Vanishes bad value :=
  r1324_ok.vanishes tab_ready (by decide +kernel)

theorem r1325_vanishes : (tab.r1325.full K N tab).Vanishes bad value :=
  r1325_ok.vanishes tab_ready (by decide +kernel)

theorem r1326_vanishes : (tab.r1326.full K N tab).Vanishes bad value :=
  r1326_ok.vanishes tab_ready (by decide +kernel)

theorem r1327_vanishes : (tab.r1327.full K N tab).Vanishes bad value :=
  r1327_ok.vanishes tab_ready (by decide +kernel)

theorem r1328_vanishes : (tab.r1328.full K N tab).Vanishes bad value :=
  r1328_ok.vanishes tab_ready (by decide +kernel)

theorem r1329_vanishes : (tab.r1329.full K N tab).Vanishes bad value :=
  r1329_ok.vanishes tab_ready (by decide +kernel)

theorem r1330_vanishes : (tab.r1330.full K N tab).Vanishes bad value :=
  r1330_ok.vanishes tab_ready (by decide +kernel)

theorem r1351_vanishes : (tab.r1351.full K N tab).Vanishes bad value :=
  r1351_ok.vanishes tab_ready (by decide +kernel)

theorem r1352_vanishes : (tab.r1352.full K N tab).Vanishes bad value :=
  r1352_ok.vanishes tab_ready (by decide +kernel)

theorem r1353_vanishes : (tab.r1353.full K N tab).Vanishes bad value :=
  r1353_ok.vanishes tab_ready (by decide +kernel)

theorem r1354_vanishes : (tab.r1354.full K N tab).Vanishes bad value :=
  r1354_ok.vanishes tab_ready (by decide +kernel)

theorem r1355_vanishes : (tab.r1355.full K N tab).Vanishes bad value :=
  r1355_ok.vanishes tab_ready (by decide +kernel)

theorem r1356_vanishes : (tab.r1356.full K N tab).Vanishes bad value :=
  r1356_ok.vanishes tab_ready (by decide +kernel)

theorem r1360_vanishes : (tab.r1360.full K N tab).Vanishes bad value :=
  r1360_ok.vanishes tab_ready (by decide +kernel)

theorem r1371_vanishes : (tab.r1371.full K N tab).Vanishes bad value :=
  r1371_ok.vanishes tab_ready (by decide +kernel)

theorem r1373_vanishes : (tab.r1373.full K N tab).Vanishes bad value :=
  r1373_ok.vanishes tab_ready (by decide +kernel)

theorem r1374_vanishes : (tab.r1374.full K N tab).Vanishes bad value :=
  r1374_ok.vanishes tab_ready (by decide +kernel)

theorem r1381_vanishes : (tab.r1381.full K N tab).Vanishes bad value :=
  r1381_ok.vanishes tab_ready (by decide +kernel)

theorem r1391_vanishes : (tab.r1391.full K N tab).Vanishes bad value :=
  r1391_ok.vanishes tab_ready (by decide +kernel)

theorem r1392_vanishes : (tab.r1392.full K N tab).Vanishes bad value :=
  r1392_ok.vanishes tab_ready (by decide +kernel)

theorem r1393_vanishes : (tab.r1393.full K N tab).Vanishes bad value :=
  r1393_ok.vanishes tab_ready (by decide +kernel)

theorem r1394_vanishes : (tab.r1394.full K N tab).Vanishes bad value :=
  r1394_ok.vanishes tab_ready (by decide +kernel)

theorem r1395_vanishes : (tab.r1395.full K N tab).Vanishes bad value :=
  r1395_ok.vanishes tab_ready (by decide +kernel)

theorem r1396_vanishes : (tab.r1396.full K N tab).Vanishes bad value :=
  r1396_ok.vanishes tab_ready (by decide +kernel)

theorem r1397_vanishes : (tab.r1397.full K N tab).Vanishes bad value :=
  r1397_ok.vanishes tab_ready (by decide +kernel)

theorem r1398_vanishes : (tab.r1398.full K N tab).Vanishes bad value :=
  r1398_ok.vanishes tab_ready (by decide +kernel)

theorem r1401_vanishes : (tab.r1401.full K N tab).Vanishes bad value :=
  r1401_ok.vanishes tab_ready (by decide +kernel)

theorem r1402_vanishes : (tab.r1402.full K N tab).Vanishes bad value :=
  r1402_ok.vanishes tab_ready (by decide +kernel)

theorem r1403_vanishes : (tab.r1403.full K N tab).Vanishes bad value :=
  r1403_ok.vanishes tab_ready (by decide +kernel)

theorem r1405_vanishes : (tab.r1405.full K N tab).Vanishes bad value :=
  r1405_ok.vanishes tab_ready (by decide +kernel)

theorem r1406_vanishes : (tab.r1406.full K N tab).Vanishes bad value :=
  r1406_ok.vanishes tab_ready (by decide +kernel)

theorem r1407_vanishes : (tab.r1407.full K N tab).Vanishes bad value :=
  r1407_ok.vanishes tab_ready (by decide +kernel)

theorem r1409_vanishes : (tab.r1409.full K N tab).Vanishes bad value :=
  r1409_ok.vanishes tab_ready (by decide +kernel)

theorem r1410_vanishes : (tab.r1410.full K N tab).Vanishes bad value :=
  r1410_ok.vanishes tab_ready (by decide +kernel)

theorem r1411_vanishes : (tab.r1411.full K N tab).Vanishes bad value :=
  r1411_ok.vanishes tab_ready (by decide +kernel)

theorem r1412_vanishes : (tab.r1412.full K N tab).Vanishes bad value :=
  r1412_ok.vanishes tab_ready (by decide +kernel)

theorem r1413_vanishes : (tab.r1413.full K N tab).Vanishes bad value :=
  r1413_ok.vanishes tab_ready (by decide +kernel)

theorem r1414_vanishes : (tab.r1414.full K N tab).Vanishes bad value :=
  r1414_ok.vanishes tab_ready (by decide +kernel)

theorem r1415_vanishes : (tab.r1415.full K N tab).Vanishes bad value :=
  r1415_ok.vanishes tab_ready (by decide +kernel)

theorem r1416_vanishes : (tab.r1416.full K N tab).Vanishes bad value :=
  r1416_ok.vanishes tab_ready (by decide +kernel)

theorem r1420_vanishes : (tab.r1420.full K N tab).Vanishes bad value :=
  r1420_ok.vanishes tab_ready (by decide +kernel)

theorem r1421_vanishes : (tab.r1421.full K N tab).Vanishes bad value :=
  r1421_ok.vanishes tab_ready (by decide +kernel)

theorem r1423_vanishes : (tab.r1423.full K N tab).Vanishes bad value :=
  r1423_ok.vanishes tab_ready (by decide +kernel)

theorem r1424_vanishes : (tab.r1424.full K N tab).Vanishes bad value :=
  r1424_ok.vanishes tab_ready (by decide +kernel)

theorem r1425_vanishes : (tab.r1425.full K N tab).Vanishes bad value :=
  r1425_ok.vanishes tab_ready (by decide +kernel)

theorem r1427_vanishes : (tab.r1427.full K N tab).Vanishes bad value :=
  r1427_ok.vanishes tab_ready (by decide +kernel)

theorem r1428_vanishes : (tab.r1428.full K N tab).Vanishes bad value :=
  r1428_ok.vanishes tab_ready (by decide +kernel)

theorem r1429_vanishes : (tab.r1429.full K N tab).Vanishes bad value :=
  r1429_ok.vanishes tab_ready (by decide +kernel)

theorem r1430_vanishes : (tab.r1430.full K N tab).Vanishes bad value :=
  r1430_ok.vanishes tab_ready (by decide +kernel)

theorem r1431_vanishes : (tab.r1431.full K N tab).Vanishes bad value :=
  r1431_ok.vanishes tab_ready (by decide +kernel)

theorem r1432_vanishes : (tab.r1432.full K N tab).Vanishes bad value :=
  r1432_ok.vanishes tab_ready (by decide +kernel)

theorem r1433_vanishes : (tab.r1433.full K N tab).Vanishes bad value :=
  r1433_ok.vanishes tab_ready (by decide +kernel)

theorem r1434_vanishes : (tab.r1434.full K N tab).Vanishes bad value :=
  r1434_ok.vanishes tab_ready (by decide +kernel)

theorem r1435_vanishes : (tab.r1435.full K N tab).Vanishes bad value :=
  r1435_ok.vanishes tab_ready (by decide +kernel)

theorem r1436_vanishes : (tab.r1436.full K N tab).Vanishes bad value :=
  r1436_ok.vanishes tab_ready (by decide +kernel)

theorem r1437_vanishes : (tab.r1437.full K N tab).Vanishes bad value :=
  r1437_ok.vanishes tab_ready (by decide +kernel)

theorem r1438_vanishes : (tab.r1438.full K N tab).Vanishes bad value :=
  r1438_ok.vanishes tab_ready (by decide +kernel)

theorem r1439_vanishes : (tab.r1439.full K N tab).Vanishes bad value :=
  r1439_ok.vanishes tab_ready (by decide +kernel)

theorem r1440_vanishes : (tab.r1440.full K N tab).Vanishes bad value :=
  r1440_ok.vanishes tab_ready (by decide +kernel)

theorem r1441_vanishes : (tab.r1441.full K N tab).Vanishes bad value :=
  r1441_ok.vanishes tab_ready (by decide +kernel)

theorem r1442_vanishes : (tab.r1442.full K N tab).Vanishes bad value :=
  r1442_ok.vanishes tab_ready (by decide +kernel)

theorem r1443_vanishes : (tab.r1443.full K N tab).Vanishes bad value :=
  r1443_ok.vanishes tab_ready (by decide +kernel)

theorem r1444_vanishes : (tab.r1444.full K N tab).Vanishes bad value :=
  r1444_ok.vanishes tab_ready (by decide +kernel)

theorem r1445_vanishes : (tab.r1445.full K N tab).Vanishes bad value :=
  r1445_ok.vanishes tab_ready (by decide +kernel)

theorem r1446_vanishes : (tab.r1446.full K N tab).Vanishes bad value :=
  r1446_ok.vanishes tab_ready (by decide +kernel)

theorem r1447_vanishes : (tab.r1447.full K N tab).Vanishes bad value :=
  r1447_ok.vanishes tab_ready (by decide +kernel)

theorem r1448_vanishes : (tab.r1448.full K N tab).Vanishes bad value :=
  r1448_ok.vanishes tab_ready (by decide +kernel)

theorem r1449_vanishes : (tab.r1449.full K N tab).Vanishes bad value :=
  r1449_ok.vanishes tab_ready (by decide +kernel)

theorem r1450_vanishes : (tab.r1450.full K N tab).Vanishes bad value :=
  r1450_ok.vanishes tab_ready (by decide +kernel)

theorem r1451_vanishes : (tab.r1451.full K N tab).Vanishes bad value :=
  r1451_ok.vanishes tab_ready (by decide +kernel)

theorem r1452_vanishes : (tab.r1452.full K N tab).Vanishes bad value :=
  r1452_ok.vanishes tab_ready (by decide +kernel)

theorem r1453_vanishes : (tab.r1453.full K N tab).Vanishes bad value :=
  r1453_ok.vanishes tab_ready (by decide +kernel)

theorem r1454_vanishes : (tab.r1454.full K N tab).Vanishes bad value :=
  r1454_ok.vanishes tab_ready (by decide +kernel)

theorem r1456_vanishes : (tab.r1456.full K N tab).Vanishes bad value :=
  r1456_ok.vanishes tab_ready (by decide +kernel)

theorem r1457_vanishes : (tab.r1457.full K N tab).Vanishes bad value :=
  r1457_ok.vanishes tab_ready (by decide +kernel)

theorem r1458_vanishes : (tab.r1458.full K N tab).Vanishes bad value :=
  r1458_ok.vanishes tab_ready (by decide +kernel)

theorem r1461_vanishes : (tab.r1461.full K N tab).Vanishes bad value :=
  r1461_ok.vanishes tab_ready (by decide +kernel)

theorem r1463_vanishes : (tab.r1463.full K N tab).Vanishes bad value :=
  r1463_ok.vanishes tab_ready (by decide +kernel)

theorem r1464_vanishes : (tab.r1464.full K N tab).Vanishes bad value :=
  r1464_ok.vanishes tab_ready (by decide +kernel)

theorem r1465_vanishes : (tab.r1465.full K N tab).Vanishes bad value :=
  r1465_ok.vanishes tab_ready (by decide +kernel)

theorem r1466_vanishes : (tab.r1466.full K N tab).Vanishes bad value :=
  r1466_ok.vanishes tab_ready (by decide +kernel)

theorem r1467_vanishes : (tab.r1467.full K N tab).Vanishes bad value :=
  r1467_ok.vanishes tab_ready (by decide +kernel)

theorem r1468_vanishes : (tab.r1468.full K N tab).Vanishes bad value :=
  r1468_ok.vanishes tab_ready (by decide +kernel)

theorem r1469_vanishes : (tab.r1469.full K N tab).Vanishes bad value :=
  r1469_ok.vanishes tab_ready (by decide +kernel)

theorem r1470_vanishes : (tab.r1470.full K N tab).Vanishes bad value :=
  r1470_ok.vanishes tab_ready (by decide +kernel)

theorem r1472_vanishes : (tab.r1472.full K N tab).Vanishes bad value :=
  r1472_ok.vanishes tab_ready (by decide +kernel)

theorem r1473_vanishes : (tab.r1473.full K N tab).Vanishes bad value :=
  r1473_ok.vanishes tab_ready (by decide +kernel)

theorem r1474_vanishes : (tab.r1474.full K N tab).Vanishes bad value :=
  r1474_ok.vanishes tab_ready (by decide +kernel)

theorem r1476_vanishes : (tab.r1476.full K N tab).Vanishes bad value :=
  r1476_ok.vanishes tab_ready (by decide +kernel)

theorem r1478_vanishes : (tab.r1478.full K N tab).Vanishes bad value :=
  r1478_ok.vanishes tab_ready (by decide +kernel)

theorem r1479_vanishes : (tab.r1479.full K N tab).Vanishes bad value :=
  r1479_ok.vanishes tab_ready (by decide +kernel)

theorem r1480_vanishes : (tab.r1480.full K N tab).Vanishes bad value :=
  r1480_ok.vanishes tab_ready (by decide +kernel)

theorem r1481_vanishes : (tab.r1481.full K N tab).Vanishes bad value :=
  r1481_ok.vanishes tab_ready (by decide +kernel)

theorem r1482_vanishes : (tab.r1482.full K N tab).Vanishes bad value :=
  r1482_ok.vanishes tab_ready (by decide +kernel)

theorem r1483_vanishes : (tab.r1483.full K N tab).Vanishes bad value :=
  r1483_ok.vanishes tab_ready (by decide +kernel)

theorem r1484_vanishes : (tab.r1484.full K N tab).Vanishes bad value :=
  r1484_ok.vanishes tab_ready (by decide +kernel)

theorem r1485_vanishes : (tab.r1485.full K N tab).Vanishes bad value :=
  r1485_ok.vanishes tab_ready (by decide +kernel)

theorem r1487_vanishes : (tab.r1487.full K N tab).Vanishes bad value :=
  r1487_ok.vanishes tab_ready (by decide +kernel)

theorem r1488_vanishes : (tab.r1488.full K N tab).Vanishes bad value :=
  r1488_ok.vanishes tab_ready (by decide +kernel)

theorem r1489_vanishes : (tab.r1489.full K N tab).Vanishes bad value :=
  r1489_ok.vanishes tab_ready (by decide +kernel)

theorem r1490_vanishes : (tab.r1490.full K N tab).Vanishes bad value :=
  r1490_ok.vanishes tab_ready (by decide +kernel)

theorem r1491_vanishes : (tab.r1491.full K N tab).Vanishes bad value :=
  r1491_ok.vanishes tab_ready (by decide +kernel)

theorem r1493_vanishes : (tab.r1493.full K N tab).Vanishes bad value :=
  r1493_ok.vanishes tab_ready (by decide +kernel)

theorem r1494_vanishes : (tab.r1494.full K N tab).Vanishes bad value :=
  r1494_ok.vanishes tab_ready (by decide +kernel)

theorem r1495_vanishes : (tab.r1495.full K N tab).Vanishes bad value :=
  r1495_ok.vanishes tab_ready (by decide +kernel)

theorem r1496_vanishes : (tab.r1496.full K N tab).Vanishes bad value :=
  r1496_ok.vanishes tab_ready (by decide +kernel)

theorem r1497_vanishes : (tab.r1497.full K N tab).Vanishes bad value :=
  r1497_ok.vanishes tab_ready (by decide +kernel)

theorem r1498_vanishes : (tab.r1498.full K N tab).Vanishes bad value :=
  r1498_ok.vanishes tab_ready (by decide +kernel)

theorem r1499_vanishes : (tab.r1499.full K N tab).Vanishes bad value :=
  r1499_ok.vanishes tab_ready (by decide +kernel)

theorem r1500_vanishes : (tab.r1500.full K N tab).Vanishes bad value :=
  r1500_ok.vanishes tab_ready (by decide +kernel)

theorem r1501_vanishes : (tab.r1501.full K N tab).Vanishes bad value :=
  r1501_ok.vanishes tab_ready (by decide +kernel)

theorem r1503_vanishes : (tab.r1503.full K N tab).Vanishes bad value :=
  r1503_ok.vanishes tab_ready (by decide +kernel)

theorem r1504_vanishes : (tab.r1504.full K N tab).Vanishes bad value :=
  r1504_ok.vanishes tab_ready (by decide +kernel)

theorem r1505_vanishes : (tab.r1505.full K N tab).Vanishes bad value :=
  r1505_ok.vanishes tab_ready (by decide +kernel)

theorem r1506_vanishes : (tab.r1506.full K N tab).Vanishes bad value :=
  r1506_ok.vanishes tab_ready (by decide +kernel)

theorem r1507_vanishes : (tab.r1507.full K N tab).Vanishes bad value :=
  r1507_ok.vanishes tab_ready (by decide +kernel)

theorem r1508_vanishes : (tab.r1508.full K N tab).Vanishes bad value :=
  r1508_ok.vanishes tab_ready (by decide +kernel)

theorem r1509_vanishes : (tab.r1509.full K N tab).Vanishes bad value :=
  r1509_ok.vanishes tab_ready (by decide +kernel)

theorem r1510_vanishes : (tab.r1510.full K N tab).Vanishes bad value :=
  r1510_ok.vanishes tab_ready (by decide +kernel)

theorem r1511_vanishes : (tab.r1511.full K N tab).Vanishes bad value :=
  r1511_ok.vanishes tab_ready (by decide +kernel)

theorem r1512_vanishes : (tab.r1512.full K N tab).Vanishes bad value :=
  r1512_ok.vanishes tab_ready (by decide +kernel)

theorem r1513_vanishes : (tab.r1513.full K N tab).Vanishes bad value :=
  r1513_ok.vanishes tab_ready (by decide +kernel)

theorem r1514_vanishes : (tab.r1514.full K N tab).Vanishes bad value :=
  r1514_ok.vanishes tab_ready (by decide +kernel)

theorem r1515_vanishes : (tab.r1515.full K N tab).Vanishes bad value :=
  r1515_ok.vanishes tab_ready (by decide +kernel)

theorem r1516_vanishes : (tab.r1516.full K N tab).Vanishes bad value :=
  r1516_ok.vanishes tab_ready (by decide +kernel)

theorem r1518_vanishes : (tab.r1518.full K N tab).Vanishes bad value :=
  r1518_ok.vanishes tab_ready (by decide +kernel)

theorem r1519_vanishes : (tab.r1519.full K N tab).Vanishes bad value :=
  r1519_ok.vanishes tab_ready (by decide +kernel)

theorem r1520_vanishes : (tab.r1520.full K N tab).Vanishes bad value :=
  r1520_ok.vanishes tab_ready (by decide +kernel)

theorem r1521_vanishes : (tab.r1521.full K N tab).Vanishes bad value :=
  r1521_ok.vanishes tab_ready (by decide +kernel)

theorem r1522_vanishes : (tab.r1522.full K N tab).Vanishes bad value :=
  r1522_ok.vanishes tab_ready (by decide +kernel)

theorem r1523_vanishes : (tab.r1523.full K N tab).Vanishes bad value :=
  r1523_ok.vanishes tab_ready (by decide +kernel)

theorem r1524_vanishes : (tab.r1524.full K N tab).Vanishes bad value :=
  r1524_ok.vanishes tab_ready (by decide +kernel)

theorem r1525_vanishes : (tab.r1525.full K N tab).Vanishes bad value :=
  r1525_ok.vanishes tab_ready (by decide +kernel)

theorem r1526_vanishes : (tab.r1526.full K N tab).Vanishes bad value :=
  r1526_ok.vanishes tab_ready (by decide +kernel)

theorem r1527_vanishes : (tab.r1527.full K N tab).Vanishes bad value :=
  r1527_ok.vanishes tab_ready (by decide +kernel)

theorem r1528_vanishes : (tab.r1528.full K N tab).Vanishes bad value :=
  r1528_ok.vanishes tab_ready (by decide +kernel)

theorem r1529_vanishes : (tab.r1529.full K N tab).Vanishes bad value :=
  r1529_ok.vanishes tab_ready (by decide +kernel)

theorem r1530_vanishes : (tab.r1530.full K N tab).Vanishes bad value :=
  r1530_ok.vanishes tab_ready (by decide +kernel)

theorem r1531_vanishes : (tab.r1531.full K N tab).Vanishes bad value :=
  r1531_ok.vanishes tab_ready (by decide +kernel)

theorem r1532_vanishes : (tab.r1532.full K N tab).Vanishes bad value :=
  r1532_ok.vanishes tab_ready (by decide +kernel)

theorem r1533_vanishes : (tab.r1533.full K N tab).Vanishes bad value :=
  r1533_ok.vanishes tab_ready (by decide +kernel)

theorem r1534_vanishes : (tab.r1534.full K N tab).Vanishes bad value :=
  r1534_ok.vanishes tab_ready (by decide +kernel)

theorem r1535_vanishes : (tab.r1535.full K N tab).Vanishes bad value :=
  r1535_ok.vanishes tab_ready (by decide +kernel)

theorem r1536_vanishes : (tab.r1536.full K N tab).Vanishes bad value :=
  r1536_ok.vanishes tab_ready (by decide +kernel)

theorem r1537_vanishes : (tab.r1537.full K N tab).Vanishes bad value :=
  r1537_ok.vanishes tab_ready (by decide +kernel)

theorem r1538_vanishes : (tab.r1538.full K N tab).Vanishes bad value :=
  r1538_ok.vanishes tab_ready (by decide +kernel)

theorem r1539_vanishes : (tab.r1539.full K N tab).Vanishes bad value :=
  r1539_ok.vanishes tab_ready (by decide +kernel)

theorem r1540_vanishes : (tab.r1540.full K N tab).Vanishes bad value :=
  r1540_ok.vanishes tab_ready (by decide +kernel)

theorem r1541_vanishes : (tab.r1541.full K N tab).Vanishes bad value :=
  r1541_ok.vanishes tab_ready (by decide +kernel)

theorem r1542_vanishes : (tab.r1542.full K N tab).Vanishes bad value :=
  r1542_ok.vanishes tab_ready (by decide +kernel)

theorem r1543_vanishes : (tab.r1543.full K N tab).Vanishes bad value :=
  r1543_ok.vanishes tab_ready (by decide +kernel)

theorem r1544_vanishes : (tab.r1544.full K N tab).Vanishes bad value :=
  r1544_ok.vanishes tab_ready (by decide +kernel)

theorem r1545_vanishes : (tab.r1545.full K N tab).Vanishes bad value :=
  r1545_ok.vanishes tab_ready (by decide +kernel)

theorem r1546_vanishes : (tab.r1546.full K N tab).Vanishes bad value :=
  r1546_ok.vanishes tab_ready (by decide +kernel)

theorem r1547_vanishes : (tab.r1547.full K N tab).Vanishes bad value :=
  r1547_ok.vanishes tab_ready (by decide +kernel)

theorem r1548_vanishes : (tab.r1548.full K N tab).Vanishes bad value :=
  r1548_ok.vanishes tab_ready (by decide +kernel)

theorem r1549_vanishes : (tab.r1549.full K N tab).Vanishes bad value :=
  r1549_ok.vanishes tab_ready (by decide +kernel)

theorem r1550_vanishes : (tab.r1550.full K N tab).Vanishes bad value :=
  r1550_ok.vanishes tab_ready (by decide +kernel)

theorem r1551_vanishes : (tab.r1551.full K N tab).Vanishes bad value :=
  r1551_ok.vanishes tab_ready (by decide +kernel)

theorem r1552_vanishes : (tab.r1552.full K N tab).Vanishes bad value :=
  r1552_ok.vanishes tab_ready (by decide +kernel)

theorem r1553_vanishes : (tab.r1553.full K N tab).Vanishes bad value :=
  r1553_ok.vanishes tab_ready (by decide +kernel)

theorem r1554_vanishes : (tab.r1554.full K N tab).Vanishes bad value :=
  r1554_ok.vanishes tab_ready (by decide +kernel)

theorem r1555_vanishes : (tab.r1555.full K N tab).Vanishes bad value :=
  r1555_ok.vanishes tab_ready (by decide +kernel)

theorem r1556_vanishes : (tab.r1556.full K N tab).Vanishes bad value :=
  r1556_ok.vanishes tab_ready (by decide +kernel)

theorem r1557_vanishes : (tab.r1557.full K N tab).Vanishes bad value :=
  r1557_ok.vanishes tab_ready (by decide +kernel)

theorem r1558_vanishes : (tab.r1558.full K N tab).Vanishes bad value :=
  r1558_ok.vanishes tab_ready (by decide +kernel)

theorem r1560_vanishes : (tab.r1560.full K N tab).Vanishes bad value :=
  r1560_ok.vanishes tab_ready (by decide +kernel)

theorem r1563_vanishes : (tab.r1563.full K N tab).Vanishes bad value :=
  r1563_ok.vanishes tab_ready (by decide +kernel)

theorem r1565_vanishes : (tab.r1565.full K N tab).Vanishes bad value :=
  r1565_ok.vanishes tab_ready (by decide +kernel)

theorem r1569_vanishes : (tab.r1569.full K N tab).Vanishes bad value :=
  r1569_ok.vanishes tab_ready (by decide +kernel)

theorem r1571_vanishes : (tab.r1571.full K N tab).Vanishes bad value :=
  r1571_ok.vanishes tab_ready (by decide +kernel)

theorem r1575_vanishes : (tab.r1575.full K N tab).Vanishes bad value :=
  r1575_ok.vanishes tab_ready (by decide +kernel)

theorem r1576_vanishes : (tab.r1576.full K N tab).Vanishes bad value :=
  r1576_ok.vanishes tab_ready (by decide +kernel)

theorem r1580_vanishes : (tab.r1580.full K N tab).Vanishes bad value :=
  r1580_ok.vanishes tab_ready (by decide +kernel)

theorem r1581_vanishes : (tab.r1581.full K N tab).Vanishes bad value :=
  r1581_ok.vanishes tab_ready (by decide +kernel)

theorem r1584_vanishes : (tab.r1584.full K N tab).Vanishes bad value :=
  r1584_ok.vanishes tab_ready (by decide +kernel)

theorem r1587_vanishes : (tab.r1587.full K N tab).Vanishes bad value :=
  r1587_ok.vanishes tab_ready (by decide +kernel)

theorem r1588_vanishes : (tab.r1588.full K N tab).Vanishes bad value :=
  r1588_ok.vanishes tab_ready (by decide +kernel)

theorem r1590_vanishes : (tab.r1590.full K N tab).Vanishes bad value :=
  r1590_ok.vanishes tab_ready (by decide +kernel)

theorem r1591_vanishes : (tab.r1591.full K N tab).Vanishes bad value :=
  r1591_ok.vanishes tab_ready (by decide +kernel)

theorem r1593_vanishes : (tab.r1593.full K N tab).Vanishes bad value :=
  r1593_ok.vanishes tab_ready (by decide +kernel)

theorem r1594_vanishes : (tab.r1594.full K N tab).Vanishes bad value :=
  r1594_ok.vanishes tab_ready (by decide +kernel)

theorem r1595_vanishes : (tab.r1595.full K N tab).Vanishes bad value :=
  r1595_ok.vanishes tab_ready (by decide +kernel)

theorem r1596_vanishes : (tab.r1596.full K N tab).Vanishes bad value :=
  r1596_ok.vanishes tab_ready (by decide +kernel)

theorem r1597_vanishes : (tab.r1597.full K N tab).Vanishes bad value :=
  r1597_ok.vanishes tab_ready (by decide +kernel)

theorem r1598_vanishes : (tab.r1598.full K N tab).Vanishes bad value :=
  r1598_ok.vanishes tab_ready (by decide +kernel)

theorem r1599_vanishes : (tab.r1599.full K N tab).Vanishes bad value :=
  r1599_ok.vanishes tab_ready (by decide +kernel)

theorem r1600_vanishes : (tab.r1600.full K N tab).Vanishes bad value :=
  r1600_ok.vanishes tab_ready (by decide +kernel)

theorem r1601_vanishes : (tab.r1601.full K N tab).Vanishes bad value :=
  r1601_ok.vanishes tab_ready (by decide +kernel)

theorem r1602_vanishes : (tab.r1602.full K N tab).Vanishes bad value :=
  r1602_ok.vanishes tab_ready (by decide +kernel)

theorem r1603_vanishes : (tab.r1603.full K N tab).Vanishes bad value :=
  r1603_ok.vanishes tab_ready (by decide +kernel)

theorem r1604_vanishes : (tab.r1604.full K N tab).Vanishes bad value :=
  r1604_ok.vanishes tab_ready (by decide +kernel)

theorem r1605_vanishes : (tab.r1605.full K N tab).Vanishes bad value :=
  r1605_ok.vanishes tab_ready (by decide +kernel)

theorem r1606_vanishes : (tab.r1606.full K N tab).Vanishes bad value :=
  r1606_ok.vanishes tab_ready (by decide +kernel)

theorem r1607_vanishes : (tab.r1607.full K N tab).Vanishes bad value :=
  r1607_ok.vanishes tab_ready (by decide +kernel)

theorem r1608_vanishes : (tab.r1608.full K N tab).Vanishes bad value :=
  r1608_ok.vanishes tab_ready (by decide +kernel)

theorem r1609_vanishes : (tab.r1609.full K N tab).Vanishes bad value :=
  r1609_ok.vanishes tab_ready (by decide +kernel)

theorem r1611_vanishes : (tab.r1611.full K N tab).Vanishes bad value :=
  r1611_ok.vanishes tab_ready (by decide +kernel)

theorem r1612_vanishes : (tab.r1612.full K N tab).Vanishes bad value :=
  r1612_ok.vanishes tab_ready (by decide +kernel)

theorem r1614_vanishes : (tab.r1614.full K N tab).Vanishes bad value :=
  r1614_ok.vanishes tab_ready (by decide +kernel)

theorem r1615_vanishes : (tab.r1615.full K N tab).Vanishes bad value :=
  r1615_ok.vanishes tab_ready (by decide +kernel)

theorem r1616_vanishes : (tab.r1616.full K N tab).Vanishes bad value :=
  r1616_ok.vanishes tab_ready (by decide +kernel)

theorem r1617_vanishes : (tab.r1617.full K N tab).Vanishes bad value :=
  r1617_ok.vanishes tab_ready (by decide +kernel)

theorem r1618_vanishes : (tab.r1618.full K N tab).Vanishes bad value :=
  r1618_ok.vanishes tab_ready (by decide +kernel)

theorem r1619_vanishes : (tab.r1619.full K N tab).Vanishes bad value :=
  r1619_ok.vanishes tab_ready (by decide +kernel)

theorem r1620_vanishes : (tab.r1620.full K N tab).Vanishes bad value :=
  r1620_ok.vanishes tab_ready (by decide +kernel)

theorem r1622_vanishes : (tab.r1622.full K N tab).Vanishes bad value :=
  r1622_ok.vanishes tab_ready (by decide +kernel)

theorem r1623_vanishes : (tab.r1623.full K N tab).Vanishes bad value :=
  r1623_ok.vanishes tab_ready (by decide +kernel)

theorem r1624_vanishes : (tab.r1624.full K N tab).Vanishes bad value :=
  r1624_ok.vanishes tab_ready (by decide +kernel)

theorem r1626_vanishes : (tab.r1626.full K N tab).Vanishes bad value :=
  r1626_ok.vanishes tab_ready (by decide +kernel)

theorem r1627_vanishes : (tab.r1627.full K N tab).Vanishes bad value :=
  r1627_ok.vanishes tab_ready (by decide +kernel)

theorem r1629_vanishes : (tab.r1629.full K N tab).Vanishes bad value :=
  r1629_ok.vanishes tab_ready (by decide +kernel)

theorem r1630_vanishes : (tab.r1630.full K N tab).Vanishes bad value :=
  r1630_ok.vanishes tab_ready (by decide +kernel)

theorem r1632_vanishes : (tab.r1632.full K N tab).Vanishes bad value :=
  r1632_ok.vanishes tab_ready (by decide +kernel)

theorem r1633_vanishes : (tab.r1633.full K N tab).Vanishes bad value :=
  r1633_ok.vanishes tab_ready (by decide +kernel)

theorem r1634_vanishes : (tab.r1634.full K N tab).Vanishes bad value :=
  r1634_ok.vanishes tab_ready (by decide +kernel)

theorem r1635_vanishes : (tab.r1635.full K N tab).Vanishes bad value :=
  r1635_ok.vanishes tab_ready (by decide +kernel)

theorem r1636_vanishes : (tab.r1636.full K N tab).Vanishes bad value :=
  r1636_ok.vanishes tab_ready (by decide +kernel)

theorem r1637_vanishes : (tab.r1637.full K N tab).Vanishes bad value :=
  r1637_ok.vanishes tab_ready (by decide +kernel)

theorem r1638_vanishes : (tab.r1638.full K N tab).Vanishes bad value :=
  r1638_ok.vanishes tab_ready (by decide +kernel)

theorem r1639_vanishes : (tab.r1639.full K N tab).Vanishes bad value :=
  r1639_ok.vanishes tab_ready (by decide +kernel)

theorem r1640_vanishes : (tab.r1640.full K N tab).Vanishes bad value :=
  r1640_ok.vanishes tab_ready (by decide +kernel)

theorem r1641_vanishes : (tab.r1641.full K N tab).Vanishes bad value :=
  r1641_ok.vanishes tab_ready (by decide +kernel)

theorem r1642_vanishes : (tab.r1642.full K N tab).Vanishes bad value :=
  r1642_ok.vanishes tab_ready (by decide +kernel)

theorem r1646_vanishes : (tab.r1646.full K N tab).Vanishes bad value :=
  r1646_ok.vanishes tab_ready (by decide +kernel)

theorem r1647_vanishes : (tab.r1647.full K N tab).Vanishes bad value :=
  r1647_ok.vanishes tab_ready (by decide +kernel)

theorem r1648_vanishes : (tab.r1648.full K N tab).Vanishes bad value :=
  r1648_ok.vanishes tab_ready (by decide +kernel)

theorem r1649_vanishes : (tab.r1649.full K N tab).Vanishes bad value :=
  r1649_ok.vanishes tab_ready (by decide +kernel)

end QED.FourLoop.LoopB.NumB.System
