/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Ready
public import QED.FourLoop.LoopB.NumB.System.Cert57
public import QED.FourLoop.LoopB.NumB.System.Cert60
public import QED.FourLoop.LoopB.NumB.System.Cert62
public import QED.FourLoop.LoopB.NumB.System.Cert64
public import QED.FourLoop.LoopB.NumB.System.Rows53
public import QED.FourLoop.LoopB.NumB.System.Rows54
public import QED.FourLoop.LoopB.NumB.System.Rows55
public import QED.FourLoop.LoopB.NumB.System.Rows56
public import QED.FourLoop.LoopB.NumB.System.Rows58
public import QED.FourLoop.LoopB.NumB.System.Rows59
public import QED.FourLoop.LoopB.NumB.System.Rows61
public import QED.FourLoop.LoopB.NumB.System.Rows63

/-!
# The relations of the certificates at `d = 4`, part 13

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

theorem r179_vanishes : (tab.r179.full K N tab).Vanishes bad value :=
  r179_ok.vanishes tab_ready (by decide +kernel)

theorem r182_vanishes : (tab.r182.full K N tab).Vanishes bad value :=
  r182_ok.vanishes tab_ready (by decide +kernel)

theorem r184_vanishes : (tab.r184.full K N tab).Vanishes bad value :=
  r184_ok.vanishes tab_ready (by decide +kernel)

theorem r191_vanishes : (tab.r191.full K N tab).Vanishes bad value :=
  r191_ok.vanishes tab_add_ready (by decide +kernel)

theorem r200_vanishes : (tab.r200.full K N tab).Vanishes bad value :=
  r200_ok.vanishes tab_ready (by decide +kernel)

theorem r201_vanishes : (tab.r201.full K N tab).Vanishes bad value :=
  r201_ok.vanishes tab_ready (by decide +kernel)

theorem r232_vanishes : (tab.r232.full K N tab).Vanishes bad value :=
  r232_ok.vanishes tab_ready (by decide +kernel)

theorem r243_vanishes : (tab.r243.full K N tab).Vanishes bad value :=
  r243_ok.vanishes tab_ready (by decide +kernel)

theorem r245_vanishes : (tab.r245.full K N tab).Vanishes bad value :=
  r245_ok.vanishes tab_ready (by decide +kernel)

theorem r293_vanishes : (tab.r293.full K N tab).Vanishes bad value :=
  r293_ok.vanishes tab_add_ready (by decide +kernel)

theorem r294_vanishes : (tab.r294.full K N tab).Vanishes bad value :=
  r294_ok.vanishes tab_add_ready (by decide +kernel)

theorem r329_vanishes : (tab.r329.full K N tab).Vanishes bad value :=
  r329_ok.vanishes tab_ready (by decide +kernel)

theorem r332_vanishes : (tab.r332.full K N tab).Vanishes bad value :=
  r332_ok.vanishes tab_ready (by decide +kernel)

theorem r348_vanishes : (tab.r348.full K N tab).Vanishes bad value :=
  r348_ok.vanishes tab_ready (by decide +kernel)

theorem r349_vanishes : (tab.r349.full K N tab).Vanishes bad value :=
  r349_ok.vanishes tab_ready (by decide +kernel)

theorem r351_vanishes : (tab.r351.full K N tab).Vanishes bad value :=
  r351_ok.vanishes tab_ready (by decide +kernel)

theorem r354_vanishes : (tab.r354.full K N tab).Vanishes bad value :=
  r354_ok.vanishes tab_ready (by decide +kernel)

theorem r355_vanishes : (tab.r355.full K N tab).Vanishes bad value :=
  r355_ok.vanishes tab_ready (by decide +kernel)

theorem r357_vanishes : (tab.r357.full K N tab).Vanishes bad value :=
  r357_ok.vanishes tab_ready (by decide +kernel)

theorem r358_vanishes : (tab.r358.full K N tab).Vanishes bad value :=
  r358_ok.vanishes tab_ready (by decide +kernel)

theorem r359_vanishes : (tab.r359.full K N tab).Vanishes bad value :=
  r359_ok.vanishes tab_ready (by decide +kernel)

theorem r360_vanishes : (tab.r360.full K N tab).Vanishes bad value :=
  r360_ok.vanishes tab_ready (by decide +kernel)

theorem r445_vanishes : (tab.r445.full K N tab).Vanishes bad value :=
  r445_ok.vanishes tab_ready (by decide +kernel)

theorem r447_vanishes : (tab.r447.full K N tab).Vanishes bad value :=
  r447_ok.vanishes tab_ready (by decide +kernel)

theorem r449_vanishes : (tab.r449.full K N tab).Vanishes bad value :=
  r449_ok.vanishes tab_ready (by decide +kernel)

theorem r450_vanishes : (tab.r450.full K N tab).Vanishes bad value :=
  r450_ok.vanishes tab_ready (by decide +kernel)

theorem r451_vanishes : (tab.r451.full K N tab).Vanishes bad value :=
  r451_ok.vanishes tab_ready (by decide +kernel)

theorem r455_vanishes : (tab.r455.full K N tab).Vanishes bad value :=
  r455_ok.vanishes tab_ready (by decide +kernel)

theorem r457_vanishes : (tab.r457.full K N tab).Vanishes bad value :=
  r457_ok.vanishes tab_add_ready (by decide +kernel)

theorem r471_vanishes : (tab.r471.full K N tab).Vanishes bad value :=
  r471_ok.vanishes tab_ready (by decide +kernel)

theorem r477_vanishes : (tab.r477.full K N tab).Vanishes bad value :=
  r477_ok.vanishes tab_ready (by decide +kernel)

theorem r478_vanishes : (tab.r478.full K N tab).Vanishes bad value :=
  r478_ok.vanishes tab_add_ready (by decide +kernel)

theorem r479_vanishes : (tab.r479.full K N tab).Vanishes bad value :=
  r479_ok.vanishes tab_ready (by decide +kernel)

theorem r480_vanishes : (tab.r480.full K N tab).Vanishes bad value :=
  r480_ok.vanishes tab_ready (by decide +kernel)

theorem r486_vanishes : (tab.r486.full K N tab).Vanishes bad value :=
  r486_ok.vanishes tab_add_ready (by decide +kernel)

theorem r528_vanishes : (tab.r528.full K N tab).Vanishes bad value :=
  r528_ok.vanishes tab_add_ready (by decide +kernel)

theorem r541_vanishes : (tab.r541.full K N tab).Vanishes bad value :=
  r541_ok.vanishes tab_ready (by decide +kernel)

theorem r545_vanishes : (tab.r545.full K N tab).Vanishes bad value :=
  r545_ok.vanishes tab_ready (by decide +kernel)

theorem r563_vanishes : (tab.r563.full K N tab).Vanishes bad value :=
  r563_ok.vanishes tab_ready (by decide +kernel)

theorem r569_vanishes : (tab.r569.full K N tab).Vanishes bad value :=
  r569_ok.vanishes tab_ready (by decide +kernel)

theorem r592_vanishes : (tab.r592.full K N tab).Vanishes bad value :=
  r592_ok.vanishes tab_ready (by decide +kernel)

theorem r599_vanishes : (tab.r599.full K N tab).Vanishes bad value :=
  r599_ok.vanishes tab_add_ready (by decide +kernel)

theorem r607_vanishes : (tab.r607.full K N tab).Vanishes bad value :=
  r607_ok.vanishes tab_ready (by decide +kernel)

theorem r627_vanishes : (tab.r627.full K N tab).Vanishes bad value :=
  r627_ok.vanishes tab_ready (by decide +kernel)

theorem r640_vanishes : (tab.r640.full K N tab).Vanishes bad value :=
  r640_ok.vanishes tab_ready (by decide +kernel)

theorem r641_vanishes : (tab.r641.full K N tab).Vanishes bad value :=
  r641_ok.vanishes tab_ready (by decide +kernel)

theorem r649_vanishes : (tab.r649.full K N tab).Vanishes bad value :=
  r649_ok.vanishes tab_ready (by decide +kernel)

theorem r652_vanishes : (tab.r652.full K N tab).Vanishes bad value :=
  r652_ok.vanishes tab_ready (by decide +kernel)

theorem r653_vanishes : (tab.r653.full K N tab).Vanishes bad value :=
  r653_ok.vanishes tab_ready (by decide +kernel)

theorem r663_vanishes : (tab.r663.full K N tab).Vanishes bad value :=
  r663_ok.vanishes tab_add_ready (by decide +kernel)

theorem r664_vanishes : (tab.r664.full K N tab).Vanishes bad value :=
  r664_ok.vanishes tab_add_ready (by decide +kernel)

theorem r665_vanishes : (tab.r665.full K N tab).Vanishes bad value :=
  r665_ok.vanishes tab_ready (by decide +kernel)

theorem r732_vanishes : (tab.r732.full K N tab).Vanishes bad value :=
  r732_ok.vanishes tab_ready (by decide +kernel)

theorem r734_vanishes : (tab.r734.full K N tab).Vanishes bad value :=
  r734_ok.vanishes tab_ready (by decide +kernel)

theorem r736_vanishes : (tab.r736.full K N tab).Vanishes bad value :=
  r736_ok.vanishes tab_ready (by decide +kernel)

theorem r737_vanishes : (tab.r737.full K N tab).Vanishes bad value :=
  r737_ok.vanishes tab_ready (by decide +kernel)

theorem r739_vanishes : (tab.r739.full K N tab).Vanishes bad value :=
  r739_ok.vanishes tab_ready (by decide +kernel)

theorem r740_vanishes : (tab.r740.full K N tab).Vanishes bad value :=
  r740_ok.vanishes tab_ready (by decide +kernel)

theorem r785_vanishes : (tab.r785.full K N tab).Vanishes bad value :=
  r785_ok.vanishes tab_ready (by decide +kernel)

theorem r786_vanishes : (tab.r786.full K N tab).Vanishes bad value :=
  r786_ok.vanishes tab_ready (by decide +kernel)

theorem r954_vanishes : (tab.r954.full K N tab).Vanishes bad value :=
  r954_ok.vanishes tab_ready (by decide +kernel)

theorem r962_vanishes : (tab.r962.full K N tab).Vanishes bad value :=
  r962_ok.vanishes tab_ready (by decide +kernel)

theorem r965_vanishes : (tab.r965.full K N tab).Vanishes bad value :=
  r965_ok.vanishes tab_ready (by decide +kernel)

theorem r968_vanishes : (tab.r968.full K N tab).Vanishes bad value :=
  r968_ok.vanishes tab_ready (by decide +kernel)

theorem r969_vanishes : (tab.r969.full K N tab).Vanishes bad value :=
  r969_ok.vanishes tab_ready (by decide +kernel)

theorem r974_vanishes : (tab.r974.full K N tab).Vanishes bad value :=
  r974_ok.vanishes tab_ready (by decide +kernel)

theorem r979_vanishes : (tab.r979.full K N tab).Vanishes bad value :=
  r979_ok.vanishes tab_ready (by decide +kernel)

theorem r1027_vanishes : (tab.r1027.full K N tab).Vanishes bad value :=
  r1027_ok.vanishes tab_ready (by decide +kernel)

theorem r1031_vanishes : (tab.r1031.full K N tab).Vanishes bad value :=
  r1031_ok.vanishes tab_ready (by decide +kernel)

theorem r1038_vanishes : (tab.r1038.full K N tab).Vanishes bad value :=
  r1038_ok.vanishes tab_ready (by decide +kernel)

theorem r1040_vanishes : (tab.r1040.full K N tab).Vanishes bad value :=
  r1040_ok.vanishes tab_ready (by decide +kernel)

theorem r1041_vanishes : (tab.r1041.full K N tab).Vanishes bad value :=
  r1041_ok.vanishes tab_ready (by decide +kernel)

theorem r1055_vanishes : (tab.r1055.full K N tab).Vanishes bad value :=
  r1055_ok.vanishes tab_ready (by decide +kernel)

theorem r1058_vanishes : (tab.r1058.full K N tab).Vanishes bad value :=
  r1058_ok.vanishes tab_ready (by decide +kernel)

theorem r1139_vanishes : (tab.r1139.full K N tab).Vanishes bad value :=
  r1139_ok.vanishes tab_ready (by decide +kernel)

theorem r1233_vanishes : (tab.r1233.full K N tab).Vanishes bad value :=
  r1233_ok.vanishes tab_add_ready (by decide +kernel)

theorem r1235_vanishes : (tab.r1235.full K N tab).Vanishes bad value :=
  r1235_ok.vanishes tab_add_ready (by decide +kernel)

theorem r1236_vanishes : (tab.r1236.full K N tab).Vanishes bad value :=
  r1236_ok.vanishes tab_add_ready (by decide +kernel)

theorem r1237_vanishes : (tab.r1237.full K N tab).Vanishes bad value :=
  r1237_ok.vanishes tab_add_ready (by decide +kernel)

theorem r1239_vanishes : (tab.r1239.full K N tab).Vanishes bad value :=
  r1239_ok.vanishes tab_add_ready (by decide +kernel)

theorem r1241_vanishes : (tab.r1241.full K N tab).Vanishes bad value :=
  r1241_ok.vanishes tab_add_ready (by decide +kernel)

theorem r1242_vanishes : (tab.r1242.full K N tab).Vanishes bad value :=
  r1242_ok.vanishes tab_add_ready (by decide +kernel)

theorem r1257_vanishes : (tab.r1257.full K N tab).Vanishes bad value :=
  r1257_ok.vanishes tab_ready (by decide +kernel)

theorem r1332_vanishes : (tab.r1332.full K N tab).Vanishes bad value :=
  r1332_ok.vanishes tab_ready (by decide +kernel)

theorem r1333_vanishes : (tab.r1333.full K N tab).Vanishes bad value :=
  r1333_ok.vanishes tab_ready (by decide +kernel)

theorem r1334_vanishes : (tab.r1334.full K N tab).Vanishes bad value :=
  r1334_ok.vanishes tab_ready (by decide +kernel)

theorem r1336_vanishes : (tab.r1336.full K N tab).Vanishes bad value :=
  r1336_ok.vanishes tab_ready (by decide +kernel)

theorem r1337_vanishes : (tab.r1337.full K N tab).Vanishes bad value :=
  r1337_ok.vanishes tab_ready (by decide +kernel)

theorem r1338_vanishes : (tab.r1338.full K N tab).Vanishes bad value :=
  r1338_ok.vanishes tab_ready (by decide +kernel)

theorem r1339_vanishes : (tab.r1339.full K N tab).Vanishes bad value :=
  r1339_ok.vanishes tab_ready (by decide +kernel)

theorem r1340_vanishes : (tab.r1340.full K N tab).Vanishes bad value :=
  r1340_ok.vanishes tab_ready (by decide +kernel)

theorem r1341_vanishes : (tab.r1341.full K N tab).Vanishes bad value :=
  r1341_ok.vanishes tab_ready (by decide +kernel)

theorem r1342_vanishes : (tab.r1342.full K N tab).Vanishes bad value :=
  r1342_ok.vanishes tab_ready (by decide +kernel)

theorem r1343_vanishes : (tab.r1343.full K N tab).Vanishes bad value :=
  r1343_ok.vanishes tab_ready (by decide +kernel)

theorem r1344_vanishes : (tab.r1344.full K N tab).Vanishes bad value :=
  r1344_ok.vanishes tab_ready (by decide +kernel)

theorem r1345_vanishes : (tab.r1345.full K N tab).Vanishes bad value :=
  r1345_ok.vanishes tab_ready (by decide +kernel)

theorem r1347_vanishes : (tab.r1347.full K N tab).Vanishes bad value :=
  r1347_ok.vanishes tab_ready (by decide +kernel)

theorem r1349_vanishes : (tab.r1349.full K N tab).Vanishes bad value :=
  r1349_ok.vanishes tab_ready (by decide +kernel)

theorem r1368_vanishes : (tab.r1368.full K N tab).Vanishes bad value :=
  r1368_ok.vanishes tab_ready (by decide +kernel)

theorem r1379_vanishes : (tab.r1379.full K N tab).Vanishes bad value :=
  r1379_ok.vanishes tab_ready (by decide +kernel)

theorem r1380_vanishes : (tab.r1380.full K N tab).Vanishes bad value :=
  r1380_ok.vanishes tab_ready (by decide +kernel)

theorem r1382_vanishes : (tab.r1382.full K N tab).Vanishes bad value :=
  r1382_ok.vanishes tab_ready (by decide +kernel)

theorem r1384_vanishes : (tab.r1384.full K N tab).Vanishes bad value :=
  r1384_ok.vanishes tab_ready (by decide +kernel)

theorem r1386_vanishes : (tab.r1386.full K N tab).Vanishes bad value :=
  r1386_ok.vanishes tab_ready (by decide +kernel)

theorem r1388_vanishes : (tab.r1388.full K N tab).Vanishes bad value :=
  r1388_ok.vanishes tab_ready (by decide +kernel)

theorem r1486_vanishes : (tab.r1486.full K N tab).Vanishes bad value :=
  r1486_ok.vanishes tab_ready (by decide +kernel)

theorem r1652_vanishes : (tab.r1652.full K N tab).Vanishes bad value :=
  r1652_ok.vanishes tab_ready (by decide +kernel)

theorem r1656_vanishes : (tab.r1656.full K N tab).Vanishes bad value :=
  r1656_ok.vanishes tab_add_ready (by decide +kernel)

theorem r1696_vanishes : (tab.r1696.full K N tab).Vanishes bad value :=
  r1696_ok.vanishes tab_ready (by decide +kernel)

theorem r1720_vanishes : (tab.r1720.full K N tab).Vanishes bad value :=
  r1720_ok.vanishes tab_ready (by decide +kernel)

theorem r1721_vanishes : (tab.r1721.full K N tab).Vanishes bad value :=
  r1721_ok.vanishes tab_ready (by decide +kernel)

theorem r1741_vanishes : (tab.r1741.full K N tab).Vanishes bad value :=
  r1741_ok.vanishes tab_add_ready (by decide +kernel)

theorem r1745_vanishes : (tab.r1745.full K N tab).Vanishes bad value :=
  r1745_ok.vanishes tab_ready (by decide +kernel)

theorem r1761_vanishes : (tab.r1761.full K N tab).Vanishes bad value :=
  r1761_ok.vanishes tab_ready (by decide +kernel)

theorem r1772_vanishes : (tab.r1772.full K N tab).Vanishes bad value :=
  r1772_ok.vanishes tab_ready (by decide +kernel)

theorem r1820_vanishes : (tab.r1820.full K N tab).Vanishes bad value :=
  r1820_ok.vanishes tab_ready (by decide +kernel)

theorem r1910_vanishes : (tab.r1910.full K N tab).Vanishes bad value :=
  r1910_ok.vanishes tab_ready (by decide +kernel)

theorem r2135_vanishes : (tab.r2135.full K N tab).Vanishes bad value :=
  r2135_ok.vanishes tab_ready (by decide +kernel)

theorem r2548_vanishes : (tab.r2548.full K N tab).Vanishes bad value :=
  r2548_ok.vanishes tab_ready (by decide +kernel)

theorem r2699_vanishes : (tab.r2699.full K N tab).Vanishes bad value :=
  r2699_ok.vanishes tab_ready (by decide +kernel)

theorem r2700_vanishes : (tab.r2700.full K N tab).Vanishes bad value :=
  r2700_ok.vanishes tab_ready (by decide +kernel)

theorem r2701_vanishes : (tab.r2701.full K N tab).Vanishes bad value :=
  r2701_ok.vanishes tab_ready (by decide +kernel)

theorem r2702_vanishes : (tab.r2702.full K N tab).Vanishes bad value :=
  r2702_ok.vanishes tab_ready (by decide +kernel)

theorem r2703_vanishes : (tab.r2703.full K N tab).Vanishes bad value :=
  r2703_ok.vanishes tab_ready (by decide +kernel)

theorem r2732_vanishes : (tab.r2732.full K N tab).Vanishes bad value :=
  r2732_ok.vanishes tab_ready (by decide +kernel)

theorem r2735_vanishes : (tab.r2735.full K N tab).Vanishes bad value :=
  r2735_ok.vanishes tab_ready (by decide +kernel)

theorem r2749_vanishes : (tab.r2749.full K N tab).Vanishes bad value :=
  r2749_ok.vanishes tab_ready (by decide +kernel)

theorem r2759_vanishes : (tab.r2759.full K N tab).Vanishes bad value :=
  r2759_ok.vanishes tab_ready (by decide +kernel)

theorem r2867_vanishes : (tab.r2867.full K N tab).Vanishes bad value :=
  r2867_ok.vanishes tab_ready (by decide +kernel)

theorem r2872_vanishes : (tab.r2872.full K N tab).Vanishes bad value :=
  r2872_ok.vanishes tab_ready (by decide +kernel)

theorem r2874_vanishes : (tab.r2874.full K N tab).Vanishes bad value :=
  r2874_ok.vanishes tab_ready (by decide +kernel)

theorem r2875_vanishes : (tab.r2875.full K N tab).Vanishes bad value :=
  r2875_ok.vanishes tab_ready (by decide +kernel)

theorem r2892_vanishes : (tab.r2892.full K N tab).Vanishes bad value :=
  r2892_ok.vanishes tab_ready (by decide +kernel)

theorem r2898_vanishes : (tab.r2898.full K N tab).Vanishes bad value :=
  r2898_ok.vanishes tab_ready (by decide +kernel)

theorem r2994_vanishes : (tab.r2994.full K N tab).Vanishes bad value :=
  r2994_ok.vanishes tab_ready (by decide +kernel)

theorem r3007_vanishes : (tab.r3007.full K N tab).Vanishes bad value :=
  r3007_ok.vanishes tab_ready (by decide +kernel)

theorem r3008_vanishes : (tab.r3008.full K N tab).Vanishes bad value :=
  r3008_ok.vanishes tab_ready (by decide +kernel)

theorem r3009_vanishes : (tab.r3009.full K N tab).Vanishes bad value :=
  r3009_ok.vanishes tab_ready (by decide +kernel)

theorem r3010_vanishes : (tab.r3010.full K N tab).Vanishes bad value :=
  r3010_ok.vanishes tab_ready (by decide +kernel)

theorem r3011_vanishes : (tab.r3011.full K N tab).Vanishes bad value :=
  r3011_ok.vanishes tab_ready (by decide +kernel)

theorem r3012_vanishes : (tab.r3012.full K N tab).Vanishes bad value :=
  r3012_ok.vanishes tab_ready (by decide +kernel)

theorem r3013_vanishes : (tab.r3013.full K N tab).Vanishes bad value :=
  r3013_ok.vanishes tab_ready (by decide +kernel)

theorem r3014_vanishes : (tab.r3014.full K N tab).Vanishes bad value :=
  r3014_ok.vanishes tab_ready (by decide +kernel)

theorem r3015_vanishes : (tab.r3015.full K N tab).Vanishes bad value :=
  r3015_ok.vanishes tab_ready (by decide +kernel)

theorem r3128_vanishes : (tab.r3128.full K N tab).Vanishes bad value :=
  r3128_ok.vanishes tab_ready (by decide +kernel)

theorem r3329_vanishes : (tab.r3329.full K N tab).Vanishes bad value :=
  r3329_ok.vanishes tab_add_ready (by decide +kernel)

theorem r3372_vanishes : (tab.r3372.full K N tab).Vanishes bad value :=
  r3372_ok.vanishes tab_ready (by decide +kernel)

theorem r3501_vanishes : (tab.r3501.full K N tab).Vanishes bad value :=
  r3501_ok.vanishes tab_ready (by decide +kernel)

theorem r3509_vanishes : (tab.r3509.full K N tab).Vanishes bad value :=
  r3509_ok.vanishes tab_ready (by decide +kernel)

theorem r3512_vanishes : (tab.r3512.full K N tab).Vanishes bad value :=
  r3512_ok.vanishes tab_ready (by decide +kernel)

theorem x254_vanishes : (tab.x254.full K N tab).Vanishes bad value :=
  x254_ok.vanishes tab_ready (by decide +kernel)

theorem x255_vanishes : (tab.x255.full K N tab).Vanishes bad value :=
  x255_ok.vanishes tab_ready (by decide +kernel)

theorem x256_vanishes : (tab.x256.full K N tab).Vanishes bad value :=
  x256_ok.vanishes tab_ready (by decide +kernel)

theorem x257_vanishes : (tab.x257.full K N tab).Vanishes bad value :=
  x257_ok.vanishes tab_ready (by decide +kernel)

theorem x258_vanishes : (tab.x258.full K N tab).Vanishes bad value :=
  x258_ok.vanishes tab_ready (by decide +kernel)

theorem x259_vanishes : (tab.x259.full K N tab).Vanishes bad value :=
  x259_ok.vanishes tab_add_ready (by decide +kernel)

theorem x260_vanishes : (tab.x260.full K N tab).Vanishes bad value :=
  x260_ok.vanishes tab_ready (by decide +kernel)

theorem x261_vanishes : (tab.x261.full K N tab).Vanishes bad value :=
  x261_ok.vanishes tab_ready (by decide +kernel)

theorem x263_vanishes : (tab.x263.full K N tab).Vanishes bad value :=
  x263_ok.vanishes tab_ready (by decide +kernel)

theorem x264_vanishes : (tab.x264.full K N tab).Vanishes bad value :=
  x264_ok.vanishes tab_ready (by decide +kernel)

theorem x265_vanishes : (tab.x265.full K N tab).Vanishes bad value :=
  x265_ok.vanishes tab_ready (by decide +kernel)

theorem x266_vanishes : (tab.x266.full K N tab).Vanishes bad value :=
  x266_ok.vanishes tab_ready (by decide +kernel)

theorem x267_vanishes : (tab.x267.full K N tab).Vanishes bad value :=
  x267_ok.vanishes tab_add_ready (by decide +kernel)

theorem x268_vanishes : (tab.x268.full K N tab).Vanishes bad value :=
  x268_ok.vanishes tab_ready (by decide +kernel)

theorem x270_vanishes : (tab.x270.full K N tab).Vanishes bad value :=
  x270_ok.vanishes tab_add_ready (by decide +kernel)

theorem x272_vanishes : (tab.x272.full K N tab).Vanishes bad value :=
  x272_ok.vanishes tab_ready (by decide +kernel)

theorem x273_vanishes : (tab.x273.full K N tab).Vanishes bad value :=
  x273_ok.vanishes tab_ready (by decide +kernel)

theorem x274_vanishes : (tab.x274.full K N tab).Vanishes bad value :=
  x274_ok.vanishes tab_ready (by decide +kernel)

theorem x275_vanishes : (tab.x275.full K N tab).Vanishes bad value :=
  x275_ok.vanishes tab_ready (by decide +kernel)

theorem x276_vanishes : (tab.x276.full K N tab).Vanishes bad value :=
  x276_ok.vanishes tab_ready (by decide +kernel)

theorem x277_vanishes : (tab.x277.full K N tab).Vanishes bad value :=
  x277_ok.vanishes tab_ready (by decide +kernel)

theorem x278_vanishes : (tab.x278.full K N tab).Vanishes bad value :=
  x278_ok.vanishes tab_add_ready (by decide +kernel)

theorem x279_vanishes : (tab.x279.full K N tab).Vanishes bad value :=
  x279_ok.vanishes tab_add_ready (by decide +kernel)

theorem x280_vanishes : (tab.x280.full K N tab).Vanishes bad value :=
  x280_ok.vanishes tab_add_ready (by decide +kernel)

theorem x281_vanishes : (tab.x281.full K N tab).Vanishes bad value :=
  x281_ok.vanishes tab_add_ready (by decide +kernel)

theorem x282_vanishes : (tab.x282.full K N tab).Vanishes bad value :=
  x282_ok.vanishes tab_add_ready (by decide +kernel)

theorem x283_vanishes : (tab.x283.full K N tab).Vanishes bad value :=
  x283_ok.vanishes tab_ready (by decide +kernel)

theorem x284_vanishes : (tab.x284.full K N tab).Vanishes bad value :=
  x284_ok.vanishes tab_ready (by decide +kernel)

theorem x285_vanishes : (tab.x285.full K N tab).Vanishes bad value :=
  x285_ok.vanishes tab_add_ready (by decide +kernel)

theorem x288_vanishes : (tab.x288.full K N tab).Vanishes bad value :=
  x288_ok.vanishes tab_add_ready (by decide +kernel)

theorem x289_vanishes : (tab.x289.full K N tab).Vanishes bad value :=
  x289_ok.vanishes tab_add_ready (by decide +kernel)

theorem x290_vanishes : (tab.x290.full K N tab).Vanishes bad value :=
  x290_ok.vanishes tab_ready (by decide +kernel)

theorem x292_vanishes : (tab.x292.full K N tab).Vanishes bad value :=
  x292_ok.vanishes tab_ready (by decide +kernel)

theorem r2717_vanishes : (big.r2717.full K N big).Vanishes bad value :=
  r2717_ok.vanishes big_ready (by decide +kernel)

theorem r180_vanishes : (add.r180.full K N add).Vanishes bad value :=
  r180_ok.vanishes add_add_ready (by decide +kernel)

theorem r982_vanishes : (add.r982.full K N add).Vanishes bad value :=
  r982_ok.vanishes add_add_ready (by decide +kernel)

theorem r1064_vanishes : (add.r1064.full K N add).Vanishes bad value :=
  r1064_ok.vanishes add_add_ready (by decide +kernel)

theorem r1119_vanishes : (add.r1119.full K N add).Vanishes bad value :=
  r1119_ok.vanishes add_ready (by decide +kernel)

theorem r1213_vanishes : (add.r1213.full K N add).Vanishes bad value :=
  r1213_ok.vanishes add_add_ready (by decide +kernel)

theorem r1320_vanishes : (add.r1320.full K N add).Vanishes bad value :=
  r1320_ok.vanishes add_add_ready (by decide +kernel)

theorem r1418_vanishes : (add.r1418.full K N add).Vanishes bad value :=
  r1418_ok.vanishes add_add_ready (by decide +kernel)

theorem x262_vanishes : (add.x262.full K N add).Vanishes bad value :=
  x262_ok.vanishes add_add_ready (by decide +kernel)

theorem x269_vanishes : (add.x269.full K N add).Vanishes bad value :=
  x269_ok.vanishes add_add_ready (by decide +kernel)

theorem x271_vanishes : (add.x271.full K N add).Vanishes bad value :=
  x271_ok.vanishes add_ready (by decide +kernel)

theorem x286_vanishes : (add.x286.full K N add).Vanishes bad value :=
  x286_ok.vanishes add_ready (by decide +kernel)

theorem x287_vanishes : (add.x287.full K N add).Vanishes bad value :=
  x287_ok.vanishes add_add_ready (by decide +kernel)

theorem x291_vanishes : (add.x291.full K N add).Vanishes bad value :=
  x291_ok.vanishes add_ready (by decide +kernel)

theorem x293_vanishes : (add.x293.full K N add).Vanishes bad value :=
  x293_ok.vanishes add_add_ready (by decide +kernel)

end QED.FourLoop.LoopB.NumB.System
