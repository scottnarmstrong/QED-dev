/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System.Ready
public import QED.FourLoop.LoopC.NumC.System.Rows6
public import QED.FourLoop.LoopC.NumC.System.Rows7
public import QED.FourLoop.LoopC.NumC.System.Rows8

/-!
# The relations of the certificates at `d = 4`, part 3

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC.System

variable {bad : Finset ℝ}

theorem r1160_vanishes :
    (tab.r1160.full K N tab).Vanishes bad value :=
  r1160_ok.vanishes tab_ready (by decide +kernel)

theorem r1177_vanishes :
    (tab.r1177.full K N tab).Vanishes bad value :=
  r1177_ok.vanishes tab_ready (by decide +kernel)

theorem r1178_vanishes :
    (tab.r1178.full K N tab).Vanishes bad value :=
  r1178_ok.vanishes tab_ready (by decide +kernel)

theorem r1180_vanishes :
    (tab.r1180.full K N tab).Vanishes bad value :=
  r1180_ok.vanishes tab_ready (by decide +kernel)

theorem r1181_vanishes :
    (tab.r1181.full K N tab).Vanishes bad value :=
  r1181_ok.vanishes tab_ready (by decide +kernel)

theorem r1182_vanishes :
    (tab.r1182.full K N tab).Vanishes bad value :=
  r1182_ok.vanishes tab_ready (by decide +kernel)

theorem r1184_vanishes :
    (tab.r1184.full K N tab).Vanishes bad value :=
  r1184_ok.vanishes tab_ready (by decide +kernel)

theorem r1185_vanishes :
    (tab.r1185.full K N tab).Vanishes bad value :=
  r1185_ok.vanishes tab_ready (by decide +kernel)

theorem r1186_vanishes :
    (tab.r1186.full K N tab).Vanishes bad value :=
  r1186_ok.vanishes tab_ready (by decide +kernel)

theorem r1187_vanishes :
    (tab.r1187.full K N tab).Vanishes bad value :=
  r1187_ok.vanishes tab_ready (by decide +kernel)

theorem r1189_vanishes :
    (tab.r1189.full K N tab).Vanishes bad value :=
  r1189_ok.vanishes tab_ready (by decide +kernel)

theorem r1191_vanishes :
    (tab.r1191.full K N tab).Vanishes bad value :=
  r1191_ok.vanishes tab_ready (by decide +kernel)

theorem r1192_vanishes :
    (tab.r1192.full K N tab).Vanishes bad value :=
  r1192_ok.vanishes tab_ready (by decide +kernel)

theorem r1193_vanishes :
    (tab.r1193.full K N tab).Vanishes bad value :=
  r1193_ok.vanishes tab_ready (by decide +kernel)

theorem r1194_vanishes :
    (tab.r1194.full K N tab).Vanishes bad value :=
  r1194_ok.vanishes tab_ready (by decide +kernel)

theorem r1197_vanishes :
    (tab.r1197.full K N tab).Vanishes bad value :=
  r1197_ok.vanishes tab_ready (by decide +kernel)

theorem r1198_vanishes :
    (tab.r1198.full K N tab).Vanishes bad value :=
  r1198_ok.vanishes tab_ready (by decide +kernel)

theorem r1199_vanishes :
    (tab.r1199.full K N tab).Vanishes bad value :=
  r1199_ok.vanishes tab_ready (by decide +kernel)

theorem r1201_vanishes :
    (tab.r1201.full K N tab).Vanishes bad value :=
  r1201_ok.vanishes tab_ready (by decide +kernel)

theorem r1203_vanishes :
    (tab.r1203.full K N tab).Vanishes bad value :=
  r1203_ok.vanishes tab_ready (by decide +kernel)

theorem r1211_vanishes :
    (tab.r1211.full K N tab).Vanishes bad value :=
  r1211_ok.vanishes tab_ready (by decide +kernel)

theorem r1212_vanishes :
    (tab.r1212.full K N tab).Vanishes bad value :=
  r1212_ok.vanishes tab_ready (by decide +kernel)

theorem r1224_vanishes :
    (tab.r1224.full K N tab).Vanishes bad value :=
  r1224_ok.vanishes tab_ready (by decide +kernel)

theorem r1227_vanishes :
    (tab.r1227.full K N tab).Vanishes bad value :=
  r1227_ok.vanishes tab_ready (by decide +kernel)

theorem r1228_vanishes :
    (tab.r1228.full K N tab).Vanishes bad value :=
  r1228_ok.vanishes tab_ready (by decide +kernel)

theorem r1232_vanishes :
    (tab.r1232.full K N tab).Vanishes bad value :=
  r1232_ok.vanishes tab_ready (by decide +kernel)

theorem r1246_vanishes :
    (tab.r1246.full K N tab).Vanishes bad value :=
  r1246_ok.vanishes tab_ready (by decide +kernel)

theorem r1247_vanishes :
    (tab.r1247.full K N tab).Vanishes bad value :=
  r1247_ok.vanishes tab_ready (by decide +kernel)

theorem r1248_vanishes :
    (tab.r1248.full K N tab).Vanishes bad value :=
  r1248_ok.vanishes tab_ready (by decide +kernel)

theorem r1250_vanishes :
    (tab.r1250.full K N tab).Vanishes bad value :=
  r1250_ok.vanishes tab_ready (by decide +kernel)

theorem r1251_vanishes :
    (tab.r1251.full K N tab).Vanishes bad value :=
  r1251_ok.vanishes tab_ready (by decide +kernel)

theorem r1252_vanishes :
    (tab.r1252.full K N tab).Vanishes bad value :=
  r1252_ok.vanishes tab_ready (by decide +kernel)

theorem r1253_vanishes :
    (tab.r1253.full K N tab).Vanishes bad value :=
  r1253_ok.vanishes tab_ready (by decide +kernel)

theorem r1254_vanishes :
    (tab.r1254.full K N tab).Vanishes bad value :=
  r1254_ok.vanishes tab_ready (by decide +kernel)

theorem r1255_vanishes :
    (tab.r1255.full K N tab).Vanishes bad value :=
  r1255_ok.vanishes tab_ready (by decide +kernel)

theorem r1256_vanishes :
    (tab.r1256.full K N tab).Vanishes bad value :=
  r1256_ok.vanishes tab_ready (by decide +kernel)

theorem r1257_vanishes :
    (tab.r1257.full K N tab).Vanishes bad value :=
  r1257_ok.vanishes tab_ready (by decide +kernel)

theorem r1260_vanishes :
    (tab.r1260.full K N tab).Vanishes bad value :=
  r1260_ok.vanishes tab_ready (by decide +kernel)

theorem r1261_vanishes :
    (tab.r1261.full K N tab).Vanishes bad value :=
  r1261_ok.vanishes tab_ready (by decide +kernel)

theorem r1262_vanishes :
    (tab.r1262.full K N tab).Vanishes bad value :=
  r1262_ok.vanishes tab_ready (by decide +kernel)

theorem r1268_vanishes :
    (tab.r1268.full K N tab).Vanishes bad value :=
  r1268_ok.vanishes tab_ready (by decide +kernel)

theorem r1272_vanishes :
    (tab.r1272.full K N tab).Vanishes bad value :=
  r1272_ok.vanishes tab_ready (by decide +kernel)

theorem r1273_vanishes :
    (tab.r1273.full K N tab).Vanishes bad value :=
  r1273_ok.vanishes tab_ready (by decide +kernel)

theorem r1275_vanishes :
    (tab.r1275.full K N tab).Vanishes bad value :=
  r1275_ok.vanishes tab_ready (by decide +kernel)

theorem r1276_vanishes :
    (tab.r1276.full K N tab).Vanishes bad value :=
  r1276_ok.vanishes tab_ready (by decide +kernel)

theorem r1277_vanishes :
    (tab.r1277.full K N tab).Vanishes bad value :=
  r1277_ok.vanishes tab_ready (by decide +kernel)

theorem r1278_vanishes :
    (tab.r1278.full K N tab).Vanishes bad value :=
  r1278_ok.vanishes tab_ready (by decide +kernel)

theorem r1279_vanishes :
    (tab.r1279.full K N tab).Vanishes bad value :=
  r1279_ok.vanishes tab_ready (by decide +kernel)

theorem r1286_vanishes :
    (tab.r1286.full K N tab).Vanishes bad value :=
  r1286_ok.vanishes tab_ready (by decide +kernel)

theorem r1289_vanishes :
    (tab.r1289.full K N tab).Vanishes bad value :=
  r1289_ok.vanishes tab_ready (by decide +kernel)

theorem r1291_vanishes :
    (tab.r1291.full K N tab).Vanishes bad value :=
  r1291_ok.vanishes tab_ready (by decide +kernel)

theorem r1292_vanishes :
    (tab.r1292.full K N tab).Vanishes bad value :=
  r1292_ok.vanishes tab_ready (by decide +kernel)

theorem r1293_vanishes :
    (tab.r1293.full K N tab).Vanishes bad value :=
  r1293_ok.vanishes tab_ready (by decide +kernel)

theorem r1295_vanishes :
    (tab.r1295.full K N tab).Vanishes bad value :=
  r1295_ok.vanishes tab_ready (by decide +kernel)

theorem r1298_vanishes :
    (tab.r1298.full K N tab).Vanishes bad value :=
  r1298_ok.vanishes tab_ready (by decide +kernel)

theorem r1299_vanishes :
    (tab.r1299.full K N tab).Vanishes bad value :=
  r1299_ok.vanishes tab_ready (by decide +kernel)

theorem r1309_vanishes :
    (tab.r1309.full K N tab).Vanishes bad value :=
  r1309_ok.vanishes tab_ready (by decide +kernel)

theorem r1310_vanishes :
    (tab.r1310.full K N tab).Vanishes bad value :=
  r1310_ok.vanishes tab_ready (by decide +kernel)

theorem r1311_vanishes :
    (tab.r1311.full K N tab).Vanishes bad value :=
  r1311_ok.vanishes tab_ready (by decide +kernel)

theorem r1313_vanishes :
    (tab.r1313.full K N tab).Vanishes bad value :=
  r1313_ok.vanishes tab_ready (by decide +kernel)

theorem r1316_vanishes :
    (tab.r1316.full K N tab).Vanishes bad value :=
  r1316_ok.vanishes tab_ready (by decide +kernel)

theorem r1317_vanishes :
    (tab.r1317.full K N tab).Vanishes bad value :=
  r1317_ok.vanishes tab_ready (by decide +kernel)

theorem r1318_vanishes :
    (tab.r1318.full K N tab).Vanishes bad value :=
  r1318_ok.vanishes tab_ready (by decide +kernel)

theorem r1319_vanishes :
    (tab.r1319.full K N tab).Vanishes bad value :=
  r1319_ok.vanishes tab_ready (by decide +kernel)

theorem r1320_vanishes :
    (tab.r1320.full K N tab).Vanishes bad value :=
  r1320_ok.vanishes tab_ready (by decide +kernel)

theorem r1324_vanishes :
    (tab.r1324.full K N tab).Vanishes bad value :=
  r1324_ok.vanishes tab_ready (by decide +kernel)

theorem r1325_vanishes :
    (tab.r1325.full K N tab).Vanishes bad value :=
  r1325_ok.vanishes tab_ready (by decide +kernel)

theorem r1334_vanishes :
    (tab.r1334.full K N tab).Vanishes bad value :=
  r1334_ok.vanishes tab_ready (by decide +kernel)

theorem r1335_vanishes :
    (tab.r1335.full K N tab).Vanishes bad value :=
  r1335_ok.vanishes tab_ready (by decide +kernel)

theorem r1336_vanishes :
    (tab.r1336.full K N tab).Vanishes bad value :=
  r1336_ok.vanishes tab_ready (by decide +kernel)

theorem r1338_vanishes :
    (tab.r1338.full K N tab).Vanishes bad value :=
  r1338_ok.vanishes tab_ready (by decide +kernel)

theorem r1339_vanishes :
    (tab.r1339.full K N tab).Vanishes bad value :=
  r1339_ok.vanishes tab_ready (by decide +kernel)

theorem r1340_vanishes :
    (tab.r1340.full K N tab).Vanishes bad value :=
  r1340_ok.vanishes tab_ready (by decide +kernel)

theorem r1342_vanishes :
    (tab.r1342.full K N tab).Vanishes bad value :=
  r1342_ok.vanishes tab_ready (by decide +kernel)

theorem r1343_vanishes :
    (tab.r1343.full K N tab).Vanishes bad value :=
  r1343_ok.vanishes tab_ready (by decide +kernel)

theorem r1344_vanishes :
    (tab.r1344.full K N tab).Vanishes bad value :=
  r1344_ok.vanishes tab_ready (by decide +kernel)

theorem r1346_vanishes :
    (tab.r1346.full K N tab).Vanishes bad value :=
  r1346_ok.vanishes tab_ready (by decide +kernel)

theorem r1347_vanishes :
    (tab.r1347.full K N tab).Vanishes bad value :=
  r1347_ok.vanishes tab_ready (by decide +kernel)

theorem r1348_vanishes :
    (tab.r1348.full K N tab).Vanishes bad value :=
  r1348_ok.vanishes tab_ready (by decide +kernel)

theorem r1349_vanishes :
    (tab.r1349.full K N tab).Vanishes bad value :=
  r1349_ok.vanishes tab_ready (by decide +kernel)

theorem r1350_vanishes :
    (tab.r1350.full K N tab).Vanishes bad value :=
  r1350_ok.vanishes tab_ready (by decide +kernel)

theorem r1351_vanishes :
    (tab.r1351.full K N tab).Vanishes bad value :=
  r1351_ok.vanishes tab_ready (by decide +kernel)

theorem r1353_vanishes :
    (tab.r1353.full K N tab).Vanishes bad value :=
  r1353_ok.vanishes tab_ready (by decide +kernel)

theorem r1355_vanishes :
    (tab.r1355.full K N tab).Vanishes bad value :=
  r1355_ok.vanishes tab_ready (by decide +kernel)

theorem r1356_vanishes :
    (tab.r1356.full K N tab).Vanishes bad value :=
  r1356_ok.vanishes tab_ready (by decide +kernel)

theorem r1358_vanishes :
    (tab.r1358.full K N tab).Vanishes bad value :=
  r1358_ok.vanishes tab_ready (by decide +kernel)

theorem r1359_vanishes :
    (tab.r1359.full K N tab).Vanishes bad value :=
  r1359_ok.vanishes tab_ready (by decide +kernel)

theorem r1360_vanishes :
    (tab.r1360.full K N tab).Vanishes bad value :=
  r1360_ok.vanishes tab_ready (by decide +kernel)

theorem r1361_vanishes :
    (tab.r1361.full K N tab).Vanishes bad value :=
  r1361_ok.vanishes tab_ready (by decide +kernel)

theorem r1362_vanishes :
    (tab.r1362.full K N tab).Vanishes bad value :=
  r1362_ok.vanishes tab_ready (by decide +kernel)

theorem r1364_vanishes :
    (tab.r1364.full K N tab).Vanishes bad value :=
  r1364_ok.vanishes tab_ready (by decide +kernel)

theorem r1365_vanishes :
    (tab.r1365.full K N tab).Vanishes bad value :=
  r1365_ok.vanishes tab_ready (by decide +kernel)

theorem r1366_vanishes :
    (tab.r1366.full K N tab).Vanishes bad value :=
  r1366_ok.vanishes tab_ready (by decide +kernel)

theorem r1367_vanishes :
    (tab.r1367.full K N tab).Vanishes bad value :=
  r1367_ok.vanishes tab_ready (by decide +kernel)

theorem r1368_vanishes :
    (tab.r1368.full K N tab).Vanishes bad value :=
  r1368_ok.vanishes tab_ready (by decide +kernel)

theorem r1372_vanishes :
    (tab.r1372.full K N tab).Vanishes bad value :=
  r1372_ok.vanishes tab_ready (by decide +kernel)

theorem r1376_vanishes :
    (tab.r1376.full K N tab).Vanishes bad value :=
  r1376_ok.vanishes tab_ready (by decide +kernel)

theorem r1380_vanishes :
    (tab.r1380.full K N tab).Vanishes bad value :=
  r1380_ok.vanishes tab_ready (by decide +kernel)

theorem r1381_vanishes :
    (tab.r1381.full K N tab).Vanishes bad value :=
  r1381_ok.vanishes tab_ready (by decide +kernel)

theorem r1382_vanishes :
    (tab.r1382.full K N tab).Vanishes bad value :=
  r1382_ok.vanishes tab_ready (by decide +kernel)

theorem r1384_vanishes :
    (tab.r1384.full K N tab).Vanishes bad value :=
  r1384_ok.vanishes tab_ready (by decide +kernel)

theorem r1385_vanishes :
    (tab.r1385.full K N tab).Vanishes bad value :=
  r1385_ok.vanishes tab_ready (by decide +kernel)

theorem r1387_vanishes :
    (tab.r1387.full K N tab).Vanishes bad value :=
  r1387_ok.vanishes tab_ready (by decide +kernel)

theorem r1388_vanishes :
    (tab.r1388.full K N tab).Vanishes bad value :=
  r1388_ok.vanishes tab_ready (by decide +kernel)

theorem r1389_vanishes :
    (tab.r1389.full K N tab).Vanishes bad value :=
  r1389_ok.vanishes tab_ready (by decide +kernel)

theorem r1390_vanishes :
    (tab.r1390.full K N tab).Vanishes bad value :=
  r1390_ok.vanishes tab_ready (by decide +kernel)

theorem r1391_vanishes :
    (tab.r1391.full K N tab).Vanishes bad value :=
  r1391_ok.vanishes tab_ready (by decide +kernel)

theorem r1392_vanishes :
    (tab.r1392.full K N tab).Vanishes bad value :=
  r1392_ok.vanishes tab_ready (by decide +kernel)

theorem r1393_vanishes :
    (tab.r1393.full K N tab).Vanishes bad value :=
  r1393_ok.vanishes tab_ready (by decide +kernel)

theorem r1394_vanishes :
    (tab.r1394.full K N tab).Vanishes bad value :=
  r1394_ok.vanishes tab_ready (by decide +kernel)

theorem r1395_vanishes :
    (tab.r1395.full K N tab).Vanishes bad value :=
  r1395_ok.vanishes tab_ready (by decide +kernel)

theorem r1396_vanishes :
    (tab.r1396.full K N tab).Vanishes bad value :=
  r1396_ok.vanishes tab_ready (by decide +kernel)

theorem r1397_vanishes :
    (tab.r1397.full K N tab).Vanishes bad value :=
  r1397_ok.vanishes tab_ready (by decide +kernel)

theorem r1398_vanishes :
    (tab.r1398.full K N tab).Vanishes bad value :=
  r1398_ok.vanishes tab_ready (by decide +kernel)

theorem r1399_vanishes :
    (tab.r1399.full K N tab).Vanishes bad value :=
  r1399_ok.vanishes tab_ready (by decide +kernel)

theorem r1400_vanishes :
    (tab.r1400.full K N tab).Vanishes bad value :=
  r1400_ok.vanishes tab_ready (by decide +kernel)

theorem r1401_vanishes :
    (tab.r1401.full K N tab).Vanishes bad value :=
  r1401_ok.vanishes tab_ready (by decide +kernel)

theorem r1402_vanishes :
    (tab.r1402.full K N tab).Vanishes bad value :=
  r1402_ok.vanishes tab_ready (by decide +kernel)

theorem r1403_vanishes :
    (tab.r1403.full K N tab).Vanishes bad value :=
  r1403_ok.vanishes tab_ready (by decide +kernel)

theorem r1404_vanishes :
    (tab.r1404.full K N tab).Vanishes bad value :=
  r1404_ok.vanishes tab_ready (by decide +kernel)

theorem r1405_vanishes :
    (tab.r1405.full K N tab).Vanishes bad value :=
  r1405_ok.vanishes tab_ready (by decide +kernel)

theorem r1406_vanishes :
    (tab.r1406.full K N tab).Vanishes bad value :=
  r1406_ok.vanishes tab_ready (by decide +kernel)

theorem r1408_vanishes :
    (tab.r1408.full K N tab).Vanishes bad value :=
  r1408_ok.vanishes tab_ready (by decide +kernel)

theorem r1416_vanishes :
    (tab.r1416.full K N tab).Vanishes bad value :=
  r1416_ok.vanishes tab_ready (by decide +kernel)

theorem r1419_vanishes :
    (tab.r1419.full K N tab).Vanishes bad value :=
  r1419_ok.vanishes tab_ready (by decide +kernel)

theorem r1420_vanishes :
    (tab.r1420.full K N tab).Vanishes bad value :=
  r1420_ok.vanishes tab_ready (by decide +kernel)

theorem r1422_vanishes :
    (tab.r1422.full K N tab).Vanishes bad value :=
  r1422_ok.vanishes tab_ready (by decide +kernel)

theorem r1424_vanishes :
    (tab.r1424.full K N tab).Vanishes bad value :=
  r1424_ok.vanishes tab_ready (by decide +kernel)

theorem r1425_vanishes :
    (tab.r1425.full K N tab).Vanishes bad value :=
  r1425_ok.vanishes tab_ready (by decide +kernel)

theorem r1430_vanishes :
    (tab.r1430.full K N tab).Vanishes bad value :=
  r1430_ok.vanishes tab_ready (by decide +kernel)

theorem r1431_vanishes :
    (tab.r1431.full K N tab).Vanishes bad value :=
  r1431_ok.vanishes tab_ready (by decide +kernel)

theorem r1438_vanishes :
    (tab.r1438.full K N tab).Vanishes bad value :=
  r1438_ok.vanishes tab_ready (by decide +kernel)

theorem r1447_vanishes :
    (tab.r1447.full K N tab).Vanishes bad value :=
  r1447_ok.vanishes tab_ready (by decide +kernel)

theorem r1448_vanishes :
    (tab.r1448.full K N tab).Vanishes bad value :=
  r1448_ok.vanishes tab_ready (by decide +kernel)

theorem r1449_vanishes :
    (tab.r1449.full K N tab).Vanishes bad value :=
  r1449_ok.vanishes tab_ready (by decide +kernel)

theorem r1450_vanishes :
    (tab.r1450.full K N tab).Vanishes bad value :=
  r1450_ok.vanishes tab_ready (by decide +kernel)

theorem r1455_vanishes :
    (tab.r1455.full K N tab).Vanishes bad value :=
  r1455_ok.vanishes tab_ready (by decide +kernel)

theorem r1456_vanishes :
    (tab.r1456.full K N tab).Vanishes bad value :=
  r1456_ok.vanishes tab_ready (by decide +kernel)

theorem r1461_vanishes :
    (tab.r1461.full K N tab).Vanishes bad value :=
  r1461_ok.vanishes tab_ready (by decide +kernel)

theorem r1462_vanishes :
    (tab.r1462.full K N tab).Vanishes bad value :=
  r1462_ok.vanishes tab_ready (by decide +kernel)

theorem r1463_vanishes :
    (tab.r1463.full K N tab).Vanishes bad value :=
  r1463_ok.vanishes tab_ready (by decide +kernel)

theorem r1464_vanishes :
    (tab.r1464.full K N tab).Vanishes bad value :=
  r1464_ok.vanishes tab_ready (by decide +kernel)

theorem r1475_vanishes :
    (tab.r1475.full K N tab).Vanishes bad value :=
  r1475_ok.vanishes tab_ready (by decide +kernel)

theorem r1476_vanishes :
    (tab.r1476.full K N tab).Vanishes bad value :=
  r1476_ok.vanishes tab_ready (by decide +kernel)

theorem r1478_vanishes :
    (tab.r1478.full K N tab).Vanishes bad value :=
  r1478_ok.vanishes tab_ready (by decide +kernel)

theorem r1491_vanishes :
    (tab.r1491.full K N tab).Vanishes bad value :=
  r1491_ok.vanishes tab_ready (by decide +kernel)

theorem r1501_vanishes :
    (tab.r1501.full K N tab).Vanishes bad value :=
  r1501_ok.vanishes tab_ready (by decide +kernel)

theorem r1506_vanishes :
    (tab.r1506.full K N tab).Vanishes bad value :=
  r1506_ok.vanishes tab_ready (by decide +kernel)

theorem r1513_vanishes :
    (tab.r1513.full K N tab).Vanishes bad value :=
  r1513_ok.vanishes tab_ready (by decide +kernel)

theorem r1514_vanishes :
    (tab.r1514.full K N tab).Vanishes bad value :=
  r1514_ok.vanishes tab_ready (by decide +kernel)

theorem r1516_vanishes :
    (tab.r1516.full K N tab).Vanishes bad value :=
  r1516_ok.vanishes tab_ready (by decide +kernel)

theorem r1518_vanishes :
    (tab.r1518.full K N tab).Vanishes bad value :=
  r1518_ok.vanishes tab_ready (by decide +kernel)

theorem r1519_vanishes :
    (tab.r1519.full K N tab).Vanishes bad value :=
  r1519_ok.vanishes tab_ready (by decide +kernel)

theorem r1522_vanishes :
    (tab.r1522.full K N tab).Vanishes bad value :=
  r1522_ok.vanishes tab_ready (by decide +kernel)

theorem r1524_vanishes :
    (tab.r1524.full K N tab).Vanishes bad value :=
  r1524_ok.vanishes tab_ready (by decide +kernel)

theorem r1525_vanishes :
    (tab.r1525.full K N tab).Vanishes bad value :=
  r1525_ok.vanishes tab_ready (by decide +kernel)

theorem r1527_vanishes :
    (tab.r1527.full K N tab).Vanishes bad value :=
  r1527_ok.vanishes tab_ready (by decide +kernel)

theorem r1530_vanishes :
    (tab.r1530.full K N tab).Vanishes bad value :=
  r1530_ok.vanishes tab_ready (by decide +kernel)

theorem r1532_vanishes :
    (tab.r1532.full K N tab).Vanishes bad value :=
  r1532_ok.vanishes tab_ready (by decide +kernel)

theorem r1539_vanishes :
    (tab.r1539.full K N tab).Vanishes bad value :=
  r1539_ok.vanishes tab_ready (by decide +kernel)

theorem r1540_vanishes :
    (tab.r1540.full K N tab).Vanishes bad value :=
  r1540_ok.vanishes tab_ready (by decide +kernel)

theorem r1541_vanishes :
    (tab.r1541.full K N tab).Vanishes bad value :=
  r1541_ok.vanishes tab_ready (by decide +kernel)

theorem r1542_vanishes :
    (tab.r1542.full K N tab).Vanishes bad value :=
  r1542_ok.vanishes tab_ready (by decide +kernel)

theorem r1543_vanishes :
    (tab.r1543.full K N tab).Vanishes bad value :=
  r1543_ok.vanishes tab_ready (by decide +kernel)

theorem r1550_vanishes :
    (tab.r1550.full K N tab).Vanishes bad value :=
  r1550_ok.vanishes tab_ready (by decide +kernel)

theorem r1554_vanishes :
    (tab.r1554.full K N tab).Vanishes bad value :=
  r1554_ok.vanishes tab_ready (by decide +kernel)

theorem r1555_vanishes :
    (tab.r1555.full K N tab).Vanishes bad value :=
  r1555_ok.vanishes tab_ready (by decide +kernel)

theorem r1556_vanishes :
    (tab.r1556.full K N tab).Vanishes bad value :=
  r1556_ok.vanishes tab_ready (by decide +kernel)

theorem r1557_vanishes :
    (tab.r1557.full K N tab).Vanishes bad value :=
  r1557_ok.vanishes tab_ready (by decide +kernel)

theorem r1560_vanishes :
    (tab.r1560.full K N tab).Vanishes bad value :=
  r1560_ok.vanishes tab_ready (by decide +kernel)

theorem r1562_vanishes :
    (tab.r1562.full K N tab).Vanishes bad value :=
  r1562_ok.vanishes tab_ready (by decide +kernel)

theorem r1563_vanishes :
    (tab.r1563.full K N tab).Vanishes bad value :=
  r1563_ok.vanishes tab_ready (by decide +kernel)

theorem r1564_vanishes :
    (tab.r1564.full K N tab).Vanishes bad value :=
  r1564_ok.vanishes tab_ready (by decide +kernel)

theorem r1565_vanishes :
    (tab.r1565.full K N tab).Vanishes bad value :=
  r1565_ok.vanishes tab_ready (by decide +kernel)

theorem r1566_vanishes :
    (tab.r1566.full K N tab).Vanishes bad value :=
  r1566_ok.vanishes tab_ready (by decide +kernel)

theorem r1567_vanishes :
    (tab.r1567.full K N tab).Vanishes bad value :=
  r1567_ok.vanishes tab_ready (by decide +kernel)

theorem r1568_vanishes :
    (tab.r1568.full K N tab).Vanishes bad value :=
  r1568_ok.vanishes tab_ready (by decide +kernel)

theorem r1569_vanishes :
    (tab.r1569.full K N tab).Vanishes bad value :=
  r1569_ok.vanishes tab_ready (by decide +kernel)

theorem r1570_vanishes :
    (tab.r1570.full K N tab).Vanishes bad value :=
  r1570_ok.vanishes tab_ready (by decide +kernel)

theorem r1571_vanishes :
    (tab.r1571.full K N tab).Vanishes bad value :=
  r1571_ok.vanishes tab_ready (by decide +kernel)

theorem r1572_vanishes :
    (tab.r1572.full K N tab).Vanishes bad value :=
  r1572_ok.vanishes tab_ready (by decide +kernel)

theorem r1573_vanishes :
    (tab.r1573.full K N tab).Vanishes bad value :=
  r1573_ok.vanishes tab_ready (by decide +kernel)

theorem r1574_vanishes :
    (tab.r1574.full K N tab).Vanishes bad value :=
  r1574_ok.vanishes tab_ready (by decide +kernel)

theorem r1575_vanishes :
    (tab.r1575.full K N tab).Vanishes bad value :=
  r1575_ok.vanishes tab_ready (by decide +kernel)

theorem r1576_vanishes :
    (tab.r1576.full K N tab).Vanishes bad value :=
  r1576_ok.vanishes tab_ready (by decide +kernel)

theorem r1578_vanishes :
    (tab.r1578.full K N tab).Vanishes bad value :=
  r1578_ok.vanishes tab_ready (by decide +kernel)

theorem r1579_vanishes :
    (tab.r1579.full K N tab).Vanishes bad value :=
  r1579_ok.vanishes tab_ready (by decide +kernel)

theorem r1580_vanishes :
    (tab.r1580.full K N tab).Vanishes bad value :=
  r1580_ok.vanishes tab_ready (by decide +kernel)

theorem r1581_vanishes :
    (tab.r1581.full K N tab).Vanishes bad value :=
  r1581_ok.vanishes tab_ready (by decide +kernel)

theorem r1582_vanishes :
    (tab.r1582.full K N tab).Vanishes bad value :=
  r1582_ok.vanishes tab_ready (by decide +kernel)

theorem r1585_vanishes :
    (tab.r1585.full K N tab).Vanishes bad value :=
  r1585_ok.vanishes tab_ready (by decide +kernel)

theorem r1586_vanishes :
    (tab.r1586.full K N tab).Vanishes bad value :=
  r1586_ok.vanishes tab_ready (by decide +kernel)

theorem r1589_vanishes :
    (tab.r1589.full K N tab).Vanishes bad value :=
  r1589_ok.vanishes tab_ready (by decide +kernel)

theorem r1590_vanishes :
    (tab.r1590.full K N tab).Vanishes bad value :=
  r1590_ok.vanishes tab_ready (by decide +kernel)

theorem r1591_vanishes :
    (tab.r1591.full K N tab).Vanishes bad value :=
  r1591_ok.vanishes tab_ready (by decide +kernel)

theorem r1592_vanishes :
    (tab.r1592.full K N tab).Vanishes bad value :=
  r1592_ok.vanishes tab_ready (by decide +kernel)

theorem r1593_vanishes :
    (tab.r1593.full K N tab).Vanishes bad value :=
  r1593_ok.vanishes tab_ready (by decide +kernel)

theorem r1594_vanishes :
    (tab.r1594.full K N tab).Vanishes bad value :=
  r1594_ok.vanishes tab_ready (by decide +kernel)

theorem r1597_vanishes :
    (tab.r1597.full K N tab).Vanishes bad value :=
  r1597_ok.vanishes tab_ready (by decide +kernel)

theorem r1598_vanishes :
    (tab.r1598.full K N tab).Vanishes bad value :=
  r1598_ok.vanishes tab_ready (by decide +kernel)

theorem r1599_vanishes :
    (tab.r1599.full K N tab).Vanishes bad value :=
  r1599_ok.vanishes tab_ready (by decide +kernel)

theorem r1605_vanishes :
    (tab.r1605.full K N tab).Vanishes bad value :=
  r1605_ok.vanishes tab_ready (by decide +kernel)

theorem r1606_vanishes :
    (tab.r1606.full K N tab).Vanishes bad value :=
  r1606_ok.vanishes tab_ready (by decide +kernel)

theorem r1611_vanishes :
    (tab.r1611.full K N tab).Vanishes bad value :=
  r1611_ok.vanishes tab_ready (by decide +kernel)

theorem r1612_vanishes :
    (tab.r1612.full K N tab).Vanishes bad value :=
  r1612_ok.vanishes tab_ready (by decide +kernel)

theorem r1614_vanishes :
    (tab.r1614.full K N tab).Vanishes bad value :=
  r1614_ok.vanishes tab_ready (by decide +kernel)

theorem r1615_vanishes :
    (tab.r1615.full K N tab).Vanishes bad value :=
  r1615_ok.vanishes tab_ready (by decide +kernel)

theorem r1617_vanishes :
    (tab.r1617.full K N tab).Vanishes bad value :=
  r1617_ok.vanishes tab_ready (by decide +kernel)

theorem r1618_vanishes :
    (tab.r1618.full K N tab).Vanishes bad value :=
  r1618_ok.vanishes tab_ready (by decide +kernel)

theorem r1619_vanishes :
    (tab.r1619.full K N tab).Vanishes bad value :=
  r1619_ok.vanishes tab_ready (by decide +kernel)

theorem r1620_vanishes :
    (tab.r1620.full K N tab).Vanishes bad value :=
  r1620_ok.vanishes tab_ready (by decide +kernel)

theorem r1621_vanishes :
    (tab.r1621.full K N tab).Vanishes bad value :=
  r1621_ok.vanishes tab_ready (by decide +kernel)

theorem r1626_vanishes :
    (tab.r1626.full K N tab).Vanishes bad value :=
  r1626_ok.vanishes tab_ready (by decide +kernel)

theorem r1628_vanishes :
    (tab.r1628.full K N tab).Vanishes bad value :=
  r1628_ok.vanishes tab_ready (by decide +kernel)

theorem r1629_vanishes :
    (tab.r1629.full K N tab).Vanishes bad value :=
  r1629_ok.vanishes tab_ready (by decide +kernel)

theorem r1630_vanishes :
    (tab.r1630.full K N tab).Vanishes bad value :=
  r1630_ok.vanishes tab_ready (by decide +kernel)

theorem r1631_vanishes :
    (tab.r1631.full K N tab).Vanishes bad value :=
  r1631_ok.vanishes tab_ready (by decide +kernel)

theorem r1636_vanishes :
    (tab.r1636.full K N tab).Vanishes bad value :=
  r1636_ok.vanishes tab_ready (by decide +kernel)

theorem r1637_vanishes :
    (tab.r1637.full K N tab).Vanishes bad value :=
  r1637_ok.vanishes tab_ready (by decide +kernel)

theorem r1638_vanishes :
    (tab.r1638.full K N tab).Vanishes bad value :=
  r1638_ok.vanishes tab_ready (by decide +kernel)

theorem r1639_vanishes :
    (tab.r1639.full K N tab).Vanishes bad value :=
  r1639_ok.vanishes tab_ready (by decide +kernel)

theorem r1640_vanishes :
    (tab.r1640.full K N tab).Vanishes bad value :=
  r1640_ok.vanishes tab_ready (by decide +kernel)

theorem r1641_vanishes :
    (tab.r1641.full K N tab).Vanishes bad value :=
  r1641_ok.vanishes tab_ready (by decide +kernel)

theorem r1642_vanishes :
    (tab.r1642.full K N tab).Vanishes bad value :=
  r1642_ok.vanishes tab_ready (by decide +kernel)

theorem r1643_vanishes :
    (tab.r1643.full K N tab).Vanishes bad value :=
  r1643_ok.vanishes tab_ready (by decide +kernel)

theorem r1644_vanishes :
    (tab.r1644.full K N tab).Vanishes bad value :=
  r1644_ok.vanishes tab_ready (by decide +kernel)

theorem r1646_vanishes :
    (tab.r1646.full K N tab).Vanishes bad value :=
  r1646_ok.vanishes tab_ready (by decide +kernel)

theorem r1647_vanishes :
    (tab.r1647.full K N tab).Vanishes bad value :=
  r1647_ok.vanishes tab_ready (by decide +kernel)

theorem r1652_vanishes :
    (tab.r1652.full K N tab).Vanishes bad value :=
  r1652_ok.vanishes tab_ready (by decide +kernel)

theorem r1654_vanishes :
    (tab.r1654.full K N tab).Vanishes bad value :=
  r1654_ok.vanishes tab_ready (by decide +kernel)

theorem r1657_vanishes :
    (tab.r1657.full K N tab).Vanishes bad value :=
  r1657_ok.vanishes tab_ready (by decide +kernel)

theorem r1659_vanishes :
    (tab.r1659.full K N tab).Vanishes bad value :=
  r1659_ok.vanishes tab_ready (by decide +kernel)

theorem r1660_vanishes :
    (tab.r1660.full K N tab).Vanishes bad value :=
  r1660_ok.vanishes tab_ready (by decide +kernel)

theorem r1661_vanishes :
    (tab.r1661.full K N tab).Vanishes bad value :=
  r1661_ok.vanishes tab_ready (by decide +kernel)

theorem r1662_vanishes :
    (tab.r1662.full K N tab).Vanishes bad value :=
  r1662_ok.vanishes tab_ready (by decide +kernel)

theorem r1664_vanishes :
    (tab.r1664.full K N tab).Vanishes bad value :=
  r1664_ok.vanishes tab_ready (by decide +kernel)

theorem r1665_vanishes :
    (tab.r1665.full K N tab).Vanishes bad value :=
  r1665_ok.vanishes tab_ready (by decide +kernel)

theorem r1666_vanishes :
    (tab.r1666.full K N tab).Vanishes bad value :=
  r1666_ok.vanishes tab_ready (by decide +kernel)

theorem r1667_vanishes :
    (tab.r1667.full K N tab).Vanishes bad value :=
  r1667_ok.vanishes tab_ready (by decide +kernel)

theorem r1669_vanishes :
    (tab.r1669.full K N tab).Vanishes bad value :=
  r1669_ok.vanishes tab_ready (by decide +kernel)

theorem r1671_vanishes :
    (tab.r1671.full K N tab).Vanishes bad value :=
  r1671_ok.vanishes tab_ready (by decide +kernel)

theorem r1672_vanishes :
    (tab.r1672.full K N tab).Vanishes bad value :=
  r1672_ok.vanishes tab_ready (by decide +kernel)

theorem r1673_vanishes :
    (tab.r1673.full K N tab).Vanishes bad value :=
  r1673_ok.vanishes tab_ready (by decide +kernel)

theorem r1681_vanishes :
    (tab.r1681.full K N tab).Vanishes bad value :=
  r1681_ok.vanishes tab_ready (by decide +kernel)

theorem r1682_vanishes :
    (tab.r1682.full K N tab).Vanishes bad value :=
  r1682_ok.vanishes tab_ready (by decide +kernel)

theorem r1683_vanishes :
    (tab.r1683.full K N tab).Vanishes bad value :=
  r1683_ok.vanishes tab_ready (by decide +kernel)

theorem r1684_vanishes :
    (tab.r1684.full K N tab).Vanishes bad value :=
  r1684_ok.vanishes tab_ready (by decide +kernel)

theorem r1686_vanishes :
    (tab.r1686.full K N tab).Vanishes bad value :=
  r1686_ok.vanishes tab_ready (by decide +kernel)

theorem r1688_vanishes :
    (tab.r1688.full K N tab).Vanishes bad value :=
  r1688_ok.vanishes tab_ready (by decide +kernel)

theorem r1689_vanishes :
    (tab.r1689.full K N tab).Vanishes bad value :=
  r1689_ok.vanishes tab_ready (by decide +kernel)

end QED.FourLoop.LoopC.NumC.System
