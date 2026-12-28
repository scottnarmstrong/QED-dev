/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System3.Ready
public import QED.FourLoop.LoopC.NumC.System3.Heads
public import QED.FourLoop.LoopC.NumC.System3.Rows0
public import QED.FourLoop.LoopC.NumC.System3.Rows1
public import QED.FourLoop.LoopC.NumC.System3.Rows2
public import QED.FourLoop.LoopC.NumC.System3.Rows3

/-!
# The relations of the certificates at `d = 4`, part 0

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC.System3

variable {bad : Finset ℝ}

theorem d60_vanishes :
    (tab.d60.full K N tab).Vanishes bad value :=
  d60_ok.vanishes tab_ready (by decide +kernel)

theorem d71_vanishes :
    (tab.d71.full K N tab).Vanishes bad value :=
  d71_ok.vanishes tab_ready (by decide +kernel)

theorem d122_vanishes :
    (tab.d122.full K N tab).Vanishes bad value :=
  d122_ok.vanishes tab_ready (by decide +kernel)

theorem d135_vanishes :
    (tab.d135.full K N tab).Vanishes bad value :=
  d135_ok.vanishes tab_ready (by decide +kernel)

theorem d202_vanishes (hh : headsBad heads ⊆ bad) :
    (tab.d202.full K N tab).Vanishes bad value :=
  d202_ok.vanishes_off tab_ready (by decide +kernel)
    ((headBad_subset (q := (tab, tab.d202)) (List.mem_of_getElem? (i := 0) rfl)).trans hh)

theorem r242_vanishes :
    (tab.r242.full K N tab).Vanishes bad value :=
  r242_ok.vanishes tab_ready (by decide +kernel)

theorem r258_vanishes :
    (tab.r258.full K N tab).Vanishes bad value :=
  r258_ok.vanishes tab_ready (by decide +kernel)

theorem r273_vanishes :
    (tab.r273.full K N tab).Vanishes bad value :=
  r273_ok.vanishes tab_ready (by decide +kernel)

theorem r281_vanishes :
    (tab.r281.full K N tab).Vanishes bad value :=
  r281_ok.vanishes tab_ready (by decide +kernel)

theorem r298_vanishes :
    (tab.r298.full K N tab).Vanishes bad value :=
  r298_ok.vanishes tab_ready (by decide +kernel)

theorem r299_vanishes :
    (tab.r299.full K N tab).Vanishes bad value :=
  r299_ok.vanishes tab_ready (by decide +kernel)

theorem r300_vanishes :
    (tab.r300.full K N tab).Vanishes bad value :=
  r300_ok.vanishes tab_ready (by decide +kernel)

theorem r302_vanishes :
    (tab.r302.full K N tab).Vanishes bad value :=
  r302_ok.vanishes tab_ready (by decide +kernel)

theorem r316_vanishes :
    (tab.r316.full K N tab).Vanishes bad value :=
  r316_ok.vanishes tab_ready (by decide +kernel)

theorem r346_vanishes :
    (tab.r346.full K N tab).Vanishes bad value :=
  r346_ok.vanishes tab_ready (by decide +kernel)

theorem r350_vanishes :
    (tab.r350.full K N tab).Vanishes bad value :=
  r350_ok.vanishes tab_ready (by decide +kernel)

theorem r356_vanishes :
    (tab.r356.full K N tab).Vanishes bad value :=
  r356_ok.vanishes tab_ready (by decide +kernel)

theorem r361_vanishes :
    (tab.r361.full K N tab).Vanishes bad value :=
  r361_ok.vanishes tab_ready (by decide +kernel)

theorem r368_vanishes :
    (tab.r368.full K N tab).Vanishes bad value :=
  r368_ok.vanishes tab_ready (by decide +kernel)

theorem r378_vanishes :
    (tab.r378.full K N tab).Vanishes bad value :=
  r378_ok.vanishes tab_ready (by decide +kernel)

theorem r379_vanishes :
    (tab.r379.full K N tab).Vanishes bad value :=
  r379_ok.vanishes tab_ready (by decide +kernel)

theorem r386_vanishes :
    (tab.r386.full K N tab).Vanishes bad value :=
  r386_ok.vanishes tab_ready (by decide +kernel)

theorem r391_vanishes :
    (tab.r391.full K N tab).Vanishes bad value :=
  r391_ok.vanishes tab_ready (by decide +kernel)

theorem r398_vanishes :
    (tab.r398.full K N tab).Vanishes bad value :=
  r398_ok.vanishes tab_ready (by decide +kernel)

theorem r404_vanishes :
    (tab.r404.full K N tab).Vanishes bad value :=
  r404_ok.vanishes tab_ready (by decide +kernel)

theorem r408_vanishes :
    (tab.r408.full K N tab).Vanishes bad value :=
  r408_ok.vanishes tab_ready (by decide +kernel)

theorem r421_vanishes :
    (tab.r421.full K N tab).Vanishes bad value :=
  r421_ok.vanishes tab_ready (by decide +kernel)

theorem r426_vanishes :
    (tab.r426.full K N tab).Vanishes bad value :=
  r426_ok.vanishes tab_ready (by decide +kernel)

theorem r427_vanishes :
    (tab.r427.full K N tab).Vanishes bad value :=
  r427_ok.vanishes tab_ready (by decide +kernel)

theorem r440_vanishes :
    (tab.r440.full K N tab).Vanishes bad value :=
  r440_ok.vanishes tab_ready (by decide +kernel)

theorem r454_vanishes :
    (tab.r454.full K N tab).Vanishes bad value :=
  r454_ok.vanishes tab_ready (by decide +kernel)

theorem r458_vanishes :
    (tab.r458.full K N tab).Vanishes bad value :=
  r458_ok.vanishes tab_ready (by decide +kernel)

theorem r462_vanishes :
    (tab.r462.full K N tab).Vanishes bad value :=
  r462_ok.vanishes tab_ready (by decide +kernel)

theorem r486_vanishes :
    (tab.r486.full K N tab).Vanishes bad value :=
  r486_ok.vanishes tab_ready (by decide +kernel)

theorem r491_vanishes :
    (tab.r491.full K N tab).Vanishes bad value :=
  r491_ok.vanishes tab_ready (by decide +kernel)

theorem r536_vanishes :
    (tab.r536.full K N tab).Vanishes bad value :=
  r536_ok.vanishes tab_ready (by decide +kernel)

theorem r538_vanishes :
    (tab.r538.full K N tab).Vanishes bad value :=
  r538_ok.vanishes tab_ready (by decide +kernel)

theorem r539_vanishes :
    (tab.r539.full K N tab).Vanishes bad value :=
  r539_ok.vanishes tab_ready (by decide +kernel)

theorem r546_vanishes :
    (tab.r546.full K N tab).Vanishes bad value :=
  r546_ok.vanishes tab_ready (by decide +kernel)

theorem r548_vanishes :
    (tab.r548.full K N tab).Vanishes bad value :=
  r548_ok.vanishes tab_ready (by decide +kernel)

theorem r556_vanishes :
    (tab.r556.full K N tab).Vanishes bad value :=
  r556_ok.vanishes tab_ready (by decide +kernel)

theorem r567_vanishes :
    (tab.r567.full K N tab).Vanishes bad value :=
  r567_ok.vanishes tab_ready (by decide +kernel)

theorem r568_vanishes :
    (tab.r568.full K N tab).Vanishes bad value :=
  r568_ok.vanishes tab_ready (by decide +kernel)

theorem r569_vanishes :
    (tab.r569.full K N tab).Vanishes bad value :=
  r569_ok.vanishes tab_ready (by decide +kernel)

theorem r576_vanishes :
    (tab.r576.full K N tab).Vanishes bad value :=
  r576_ok.vanishes tab_ready (by decide +kernel)

theorem r577_vanishes :
    (tab.r577.full K N tab).Vanishes bad value :=
  r577_ok.vanishes tab_ready (by decide +kernel)

theorem r578_vanishes :
    (tab.r578.full K N tab).Vanishes bad value :=
  r578_ok.vanishes tab_ready (by decide +kernel)

theorem r580_vanishes :
    (tab.r580.full K N tab).Vanishes bad value :=
  r580_ok.vanishes tab_ready (by decide +kernel)

theorem r594_vanishes :
    (tab.r594.full K N tab).Vanishes bad value :=
  r594_ok.vanishes tab_ready (by decide +kernel)

theorem r595_vanishes :
    (tab.r595.full K N tab).Vanishes bad value :=
  r595_ok.vanishes tab_ready (by decide +kernel)

theorem r600_vanishes :
    (tab.r600.full K N tab).Vanishes bad value :=
  r600_ok.vanishes tab_ready (by decide +kernel)

theorem r601_vanishes :
    (tab.r601.full K N tab).Vanishes bad value :=
  r601_ok.vanishes tab_ready (by decide +kernel)

theorem r617_vanishes :
    (tab.r617.full K N tab).Vanishes bad value :=
  r617_ok.vanishes tab_ready (by decide +kernel)

theorem r635_vanishes :
    (tab.r635.full K N tab).Vanishes bad value :=
  r635_ok.vanishes tab_ready (by decide +kernel)

theorem r654_vanishes :
    (tab.r654.full K N tab).Vanishes bad value :=
  r654_ok.vanishes tab_ready (by decide +kernel)

theorem r655_vanishes :
    (tab.r655.full K N tab).Vanishes bad value :=
  r655_ok.vanishes tab_ready (by decide +kernel)

theorem r656_vanishes :
    (tab.r656.full K N tab).Vanishes bad value :=
  r656_ok.vanishes tab_ready (by decide +kernel)

theorem r658_vanishes :
    (tab.r658.full K N tab).Vanishes bad value :=
  r658_ok.vanishes tab_ready (by decide +kernel)

theorem r660_vanishes :
    (tab.r660.full K N tab).Vanishes bad value :=
  r660_ok.vanishes tab_ready (by decide +kernel)

theorem r661_vanishes :
    (tab.r661.full K N tab).Vanishes bad value :=
  r661_ok.vanishes tab_ready (by decide +kernel)

theorem r674_vanishes :
    (tab.r674.full K N tab).Vanishes bad value :=
  r674_ok.vanishes tab_ready (by decide +kernel)

theorem r675_vanishes :
    (tab.r675.full K N tab).Vanishes bad value :=
  r675_ok.vanishes tab_ready (by decide +kernel)

theorem r685_vanishes :
    (tab.r685.full K N tab).Vanishes bad value :=
  r685_ok.vanishes tab_ready (by decide +kernel)

theorem r689_vanishes :
    (tab.r689.full K N tab).Vanishes bad value :=
  r689_ok.vanishes tab_ready (by decide +kernel)

theorem r691_vanishes :
    (tab.r691.full K N tab).Vanishes bad value :=
  r691_ok.vanishes tab_ready (by decide +kernel)

theorem r692_vanishes :
    (tab.r692.full K N tab).Vanishes bad value :=
  r692_ok.vanishes tab_ready (by decide +kernel)

theorem r695_vanishes :
    (tab.r695.full K N tab).Vanishes bad value :=
  r695_ok.vanishes tab_ready (by decide +kernel)

theorem r697_vanishes :
    (tab.r697.full K N tab).Vanishes bad value :=
  r697_ok.vanishes tab_ready (by decide +kernel)

theorem r700_vanishes :
    (tab.r700.full K N tab).Vanishes bad value :=
  r700_ok.vanishes tab_ready (by decide +kernel)

theorem r865_vanishes :
    (tab.r865.full K N tab).Vanishes bad value :=
  r865_ok.vanishes tab_ready (by decide +kernel)

theorem r869_vanishes :
    (tab.r869.full K N tab).Vanishes bad value :=
  r869_ok.vanishes tab_ready (by decide +kernel)

theorem r876_vanishes :
    (tab.r876.full K N tab).Vanishes bad value :=
  r876_ok.vanishes tab_ready (by decide +kernel)

theorem r885_vanishes :
    (tab.r885.full K N tab).Vanishes bad value :=
  r885_ok.vanishes tab_ready (by decide +kernel)

theorem r948_vanishes :
    (tab.r948.full K N tab).Vanishes bad value :=
  r948_ok.vanishes tab_ready (by decide +kernel)

theorem r953_vanishes :
    (tab.r953.full K N tab).Vanishes bad value :=
  r953_ok.vanishes tab_ready (by decide +kernel)

theorem r959_vanishes :
    (tab.r959.full K N tab).Vanishes bad value :=
  r959_ok.vanishes tab_ready (by decide +kernel)

theorem r964_vanishes :
    (tab.r964.full K N tab).Vanishes bad value :=
  r964_ok.vanishes tab_ready (by decide +kernel)

theorem r968_vanishes :
    (tab.r968.full K N tab).Vanishes bad value :=
  r968_ok.vanishes tab_ready (by decide +kernel)

theorem r970_vanishes :
    (tab.r970.full K N tab).Vanishes bad value :=
  r970_ok.vanishes tab_ready (by decide +kernel)

theorem r977_vanishes :
    (tab.r977.full K N tab).Vanishes bad value :=
  r977_ok.vanishes tab_ready (by decide +kernel)

theorem r978_vanishes :
    (tab.r978.full K N tab).Vanishes bad value :=
  r978_ok.vanishes tab_ready (by decide +kernel)

theorem r990_vanishes :
    (tab.r990.full K N tab).Vanishes bad value :=
  r990_ok.vanishes tab_ready (by decide +kernel)

theorem r991_vanishes :
    (tab.r991.full K N tab).Vanishes bad value :=
  r991_ok.vanishes tab_ready (by decide +kernel)

theorem r999_vanishes :
    (tab.r999.full K N tab).Vanishes bad value :=
  r999_ok.vanishes tab_ready (by decide +kernel)

theorem r1002_vanishes :
    (tab.r1002.full K N tab).Vanishes bad value :=
  r1002_ok.vanishes tab_ready (by decide +kernel)

theorem r1004_vanishes :
    (tab.r1004.full K N tab).Vanishes bad value :=
  r1004_ok.vanishes tab_ready (by decide +kernel)

theorem r1009_vanishes :
    (tab.r1009.full K N tab).Vanishes bad value :=
  r1009_ok.vanishes tab_ready (by decide +kernel)

theorem r1010_vanishes :
    (tab.r1010.full K N tab).Vanishes bad value :=
  r1010_ok.vanishes tab_ready (by decide +kernel)

theorem r1012_vanishes :
    (tab.r1012.full K N tab).Vanishes bad value :=
  r1012_ok.vanishes tab_ready (by decide +kernel)

theorem r1013_vanishes :
    (tab.r1013.full K N tab).Vanishes bad value :=
  r1013_ok.vanishes tab_ready (by decide +kernel)

theorem r1014_vanishes :
    (tab.r1014.full K N tab).Vanishes bad value :=
  r1014_ok.vanishes tab_ready (by decide +kernel)

theorem r1020_vanishes :
    (tab.r1020.full K N tab).Vanishes bad value :=
  r1020_ok.vanishes tab_ready (by decide +kernel)

theorem r1021_vanishes :
    (tab.r1021.full K N tab).Vanishes bad value :=
  r1021_ok.vanishes tab_ready (by decide +kernel)

theorem r1022_vanishes :
    (tab.r1022.full K N tab).Vanishes bad value :=
  r1022_ok.vanishes tab_ready (by decide +kernel)

theorem r1031_vanishes :
    (tab.r1031.full K N tab).Vanishes bad value :=
  r1031_ok.vanishes tab_ready (by decide +kernel)

theorem r1032_vanishes :
    (tab.r1032.full K N tab).Vanishes bad value :=
  r1032_ok.vanishes tab_ready (by decide +kernel)

theorem r1033_vanishes :
    (tab.r1033.full K N tab).Vanishes bad value :=
  r1033_ok.vanishes tab_ready (by decide +kernel)

theorem r1040_vanishes :
    (tab.r1040.full K N tab).Vanishes bad value :=
  r1040_ok.vanishes tab_ready (by decide +kernel)

theorem r1045_vanishes :
    (tab.r1045.full K N tab).Vanishes bad value :=
  r1045_ok.vanishes tab_ready (by decide +kernel)

theorem r1059_vanishes :
    (tab.r1059.full K N tab).Vanishes bad value :=
  r1059_ok.vanishes tab_ready (by decide +kernel)

theorem r1063_vanishes :
    (tab.r1063.full K N tab).Vanishes bad value :=
  r1063_ok.vanishes tab_ready (by decide +kernel)

theorem r1073_vanishes :
    (tab.r1073.full K N tab).Vanishes bad value :=
  r1073_ok.vanishes tab_ready (by decide +kernel)

theorem r1074_vanishes :
    (tab.r1074.full K N tab).Vanishes bad value :=
  r1074_ok.vanishes tab_ready (by decide +kernel)

theorem r1075_vanishes :
    (tab.r1075.full K N tab).Vanishes bad value :=
  r1075_ok.vanishes tab_ready (by decide +kernel)

theorem r1076_vanishes :
    (tab.r1076.full K N tab).Vanishes bad value :=
  r1076_ok.vanishes tab_ready (by decide +kernel)

theorem r1077_vanishes :
    (tab.r1077.full K N tab).Vanishes bad value :=
  r1077_ok.vanishes tab_ready (by decide +kernel)

theorem r1078_vanishes :
    (tab.r1078.full K N tab).Vanishes bad value :=
  r1078_ok.vanishes tab_ready (by decide +kernel)

theorem r1079_vanishes :
    (tab.r1079.full K N tab).Vanishes bad value :=
  r1079_ok.vanishes tab_ready (by decide +kernel)

theorem r1082_vanishes :
    (tab.r1082.full K N tab).Vanishes bad value :=
  r1082_ok.vanishes tab_ready (by decide +kernel)

theorem r1084_vanishes :
    (tab.r1084.full K N tab).Vanishes bad value :=
  r1084_ok.vanishes tab_ready (by decide +kernel)

theorem r1085_vanishes :
    (tab.r1085.full K N tab).Vanishes bad value :=
  r1085_ok.vanishes tab_ready (by decide +kernel)

theorem r1103_vanishes :
    (tab.r1103.full K N tab).Vanishes bad value :=
  r1103_ok.vanishes tab_ready (by decide +kernel)

theorem r1104_vanishes :
    (tab.r1104.full K N tab).Vanishes bad value :=
  r1104_ok.vanishes tab_ready (by decide +kernel)

theorem r1106_vanishes :
    (tab.r1106.full K N tab).Vanishes bad value :=
  r1106_ok.vanishes tab_ready (by decide +kernel)

theorem r1107_vanishes :
    (tab.r1107.full K N tab).Vanishes bad value :=
  r1107_ok.vanishes tab_ready (by decide +kernel)

theorem r1108_vanishes :
    (tab.r1108.full K N tab).Vanishes bad value :=
  r1108_ok.vanishes tab_ready (by decide +kernel)

theorem r1115_vanishes :
    (tab.r1115.full K N tab).Vanishes bad value :=
  r1115_ok.vanishes tab_ready (by decide +kernel)

theorem r1125_vanishes :
    (tab.r1125.full K N tab).Vanishes bad value :=
  r1125_ok.vanishes tab_ready (by decide +kernel)

theorem r1126_vanishes :
    (tab.r1126.full K N tab).Vanishes bad value :=
  r1126_ok.vanishes tab_ready (by decide +kernel)

theorem r1129_vanishes :
    (tab.r1129.full K N tab).Vanishes bad value :=
  r1129_ok.vanishes tab_ready (by decide +kernel)

theorem r1131_vanishes :
    (tab.r1131.full K N tab).Vanishes bad value :=
  r1131_ok.vanishes tab_ready (by decide +kernel)

theorem r1139_vanishes :
    (tab.r1139.full K N tab).Vanishes bad value :=
  r1139_ok.vanishes tab_ready (by decide +kernel)

theorem r1144_vanishes :
    (tab.r1144.full K N tab).Vanishes bad value :=
  r1144_ok.vanishes tab_ready (by decide +kernel)

theorem r1154_vanishes :
    (tab.r1154.full K N tab).Vanishes bad value :=
  r1154_ok.vanishes tab_ready (by decide +kernel)

theorem r1156_vanishes :
    (tab.r1156.full K N tab).Vanishes bad value :=
  r1156_ok.vanishes tab_ready (by decide +kernel)

theorem r1158_vanishes :
    (tab.r1158.full K N tab).Vanishes bad value :=
  r1158_ok.vanishes tab_ready (by decide +kernel)

theorem r1162_vanishes :
    (tab.r1162.full K N tab).Vanishes bad value :=
  r1162_ok.vanishes tab_ready (by decide +kernel)

theorem r1163_vanishes :
    (tab.r1163.full K N tab).Vanishes bad value :=
  r1163_ok.vanishes tab_ready (by decide +kernel)

theorem r1164_vanishes :
    (tab.r1164.full K N tab).Vanishes bad value :=
  r1164_ok.vanishes tab_ready (by decide +kernel)

theorem r1176_vanishes :
    (tab.r1176.full K N tab).Vanishes bad value :=
  r1176_ok.vanishes tab_ready (by decide +kernel)

theorem r1179_vanishes :
    (tab.r1179.full K N tab).Vanishes bad value :=
  r1179_ok.vanishes tab_ready (by decide +kernel)

theorem r1183_vanishes :
    (tab.r1183.full K N tab).Vanishes bad value :=
  r1183_ok.vanishes tab_ready (by decide +kernel)

theorem r1190_vanishes :
    (tab.r1190.full K N tab).Vanishes bad value :=
  r1190_ok.vanishes tab_ready (by decide +kernel)

theorem r1195_vanishes :
    (tab.r1195.full K N tab).Vanishes bad value :=
  r1195_ok.vanishes tab_ready (by decide +kernel)

theorem r1196_vanishes :
    (tab.r1196.full K N tab).Vanishes bad value :=
  r1196_ok.vanishes tab_ready (by decide +kernel)

theorem r1200_vanishes :
    (tab.r1200.full K N tab).Vanishes bad value :=
  r1200_ok.vanishes tab_ready (by decide +kernel)

theorem r1202_vanishes :
    (tab.r1202.full K N tab).Vanishes bad value :=
  r1202_ok.vanishes tab_ready (by decide +kernel)

theorem r1204_vanishes :
    (tab.r1204.full K N tab).Vanishes bad value :=
  r1204_ok.vanishes tab_ready (by decide +kernel)

theorem r1206_vanishes :
    (tab.r1206.full K N tab).Vanishes bad value :=
  r1206_ok.vanishes tab_ready (by decide +kernel)

theorem r1207_vanishes :
    (tab.r1207.full K N tab).Vanishes bad value :=
  r1207_ok.vanishes tab_ready (by decide +kernel)

theorem r1214_vanishes :
    (tab.r1214.full K N tab).Vanishes bad value :=
  r1214_ok.vanishes tab_ready (by decide +kernel)

theorem r1215_vanishes :
    (tab.r1215.full K N tab).Vanishes bad value :=
  r1215_ok.vanishes tab_ready (by decide +kernel)

theorem r1217_vanishes :
    (tab.r1217.full K N tab).Vanishes bad value :=
  r1217_ok.vanishes tab_ready (by decide +kernel)

theorem r1219_vanishes :
    (tab.r1219.full K N tab).Vanishes bad value :=
  r1219_ok.vanishes tab_ready (by decide +kernel)

theorem r1222_vanishes :
    (tab.r1222.full K N tab).Vanishes bad value :=
  r1222_ok.vanishes tab_ready (by decide +kernel)

theorem r1235_vanishes :
    (tab.r1235.full K N tab).Vanishes bad value :=
  r1235_ok.vanishes tab_ready (by decide +kernel)

theorem r1237_vanishes :
    (tab.r1237.full K N tab).Vanishes bad value :=
  r1237_ok.vanishes tab_ready (by decide +kernel)

theorem r1239_vanishes :
    (tab.r1239.full K N tab).Vanishes bad value :=
  r1239_ok.vanishes tab_ready (by decide +kernel)

theorem r1243_vanishes :
    (tab.r1243.full K N tab).Vanishes bad value :=
  r1243_ok.vanishes tab_ready (by decide +kernel)

theorem r1244_vanishes :
    (tab.r1244.full K N tab).Vanishes bad value :=
  r1244_ok.vanishes tab_ready (by decide +kernel)

theorem r1264_vanishes :
    (tab.r1264.full K N tab).Vanishes bad value :=
  r1264_ok.vanishes tab_ready (by decide +kernel)

theorem r1280_vanishes :
    (tab.r1280.full K N tab).Vanishes bad value :=
  r1280_ok.vanishes tab_ready (by decide +kernel)

theorem r1283_vanishes :
    (tab.r1283.full K N tab).Vanishes bad value :=
  r1283_ok.vanishes tab_ready (by decide +kernel)

theorem r1284_vanishes :
    (tab.r1284.full K N tab).Vanishes bad value :=
  r1284_ok.vanishes tab_ready (by decide +kernel)

theorem r1285_vanishes :
    (tab.r1285.full K N tab).Vanishes bad value :=
  r1285_ok.vanishes tab_ready (by decide +kernel)

theorem r1287_vanishes :
    (tab.r1287.full K N tab).Vanishes bad value :=
  r1287_ok.vanishes tab_ready (by decide +kernel)

theorem r1288_vanishes :
    (tab.r1288.full K N tab).Vanishes bad value :=
  r1288_ok.vanishes tab_ready (by decide +kernel)

theorem r1290_vanishes :
    (tab.r1290.full K N tab).Vanishes bad value :=
  r1290_ok.vanishes tab_ready (by decide +kernel)

theorem r1294_vanishes :
    (tab.r1294.full K N tab).Vanishes bad value :=
  r1294_ok.vanishes tab_ready (by decide +kernel)

theorem r1296_vanishes :
    (tab.r1296.full K N tab).Vanishes bad value :=
  r1296_ok.vanishes tab_ready (by decide +kernel)

theorem r1297_vanishes :
    (tab.r1297.full K N tab).Vanishes bad value :=
  r1297_ok.vanishes tab_ready (by decide +kernel)

theorem r1302_vanishes :
    (tab.r1302.full K N tab).Vanishes bad value :=
  r1302_ok.vanishes tab_ready (by decide +kernel)

theorem r1303_vanishes :
    (tab.r1303.full K N tab).Vanishes bad value :=
  r1303_ok.vanishes tab_ready (by decide +kernel)

theorem r1304_vanishes :
    (tab.r1304.full K N tab).Vanishes bad value :=
  r1304_ok.vanishes tab_ready (by decide +kernel)

theorem r1305_vanishes :
    (tab.r1305.full K N tab).Vanishes bad value :=
  r1305_ok.vanishes tab_ready (by decide +kernel)

theorem r1306_vanishes :
    (tab.r1306.full K N tab).Vanishes bad value :=
  r1306_ok.vanishes tab_ready (by decide +kernel)

theorem r1308_vanishes :
    (tab.r1308.full K N tab).Vanishes bad value :=
  r1308_ok.vanishes tab_ready (by decide +kernel)

theorem r1312_vanishes :
    (tab.r1312.full K N tab).Vanishes bad value :=
  r1312_ok.vanishes tab_ready (by decide +kernel)

theorem r1314_vanishes :
    (tab.r1314.full K N tab).Vanishes bad value :=
  r1314_ok.vanishes tab_ready (by decide +kernel)

theorem r1326_vanishes :
    (tab.r1326.full K N tab).Vanishes bad value :=
  r1326_ok.vanishes tab_ready (by decide +kernel)

theorem r1327_vanishes :
    (tab.r1327.full K N tab).Vanishes bad value :=
  r1327_ok.vanishes tab_ready (by decide +kernel)

theorem r1328_vanishes :
    (tab.r1328.full K N tab).Vanishes bad value :=
  r1328_ok.vanishes tab_ready (by decide +kernel)

theorem r1337_vanishes :
    (tab.r1337.full K N tab).Vanishes bad value :=
  r1337_ok.vanishes tab_ready (by decide +kernel)

theorem r1354_vanishes :
    (tab.r1354.full K N tab).Vanishes bad value :=
  r1354_ok.vanishes tab_ready (by decide +kernel)

theorem r1370_vanishes :
    (tab.r1370.full K N tab).Vanishes bad value :=
  r1370_ok.vanishes tab_ready (by decide +kernel)

theorem r1383_vanishes :
    (tab.r1383.full K N tab).Vanishes bad value :=
  r1383_ok.vanishes tab_ready (by decide +kernel)

theorem r1386_vanishes :
    (tab.r1386.full K N tab).Vanishes bad value :=
  r1386_ok.vanishes tab_ready (by decide +kernel)

theorem r1407_vanishes :
    (tab.r1407.full K N tab).Vanishes bad value :=
  r1407_ok.vanishes tab_ready (by decide +kernel)

theorem r1410_vanishes :
    (tab.r1410.full K N tab).Vanishes bad value :=
  r1410_ok.vanishes tab_ready (by decide +kernel)

theorem r1411_vanishes :
    (tab.r1411.full K N tab).Vanishes bad value :=
  r1411_ok.vanishes tab_ready (by decide +kernel)

theorem r1414_vanishes :
    (tab.r1414.full K N tab).Vanishes bad value :=
  r1414_ok.vanishes tab_ready (by decide +kernel)

theorem r1415_vanishes :
    (tab.r1415.full K N tab).Vanishes bad value :=
  r1415_ok.vanishes tab_ready (by decide +kernel)

theorem r1427_vanishes :
    (tab.r1427.full K N tab).Vanishes bad value :=
  r1427_ok.vanishes tab_ready (by decide +kernel)

theorem r1429_vanishes :
    (tab.r1429.full K N tab).Vanishes bad value :=
  r1429_ok.vanishes tab_ready (by decide +kernel)

theorem r1434_vanishes :
    (tab.r1434.full K N tab).Vanishes bad value :=
  r1434_ok.vanishes tab_ready (by decide +kernel)

theorem r1435_vanishes :
    (tab.r1435.full K N tab).Vanishes bad value :=
  r1435_ok.vanishes tab_ready (by decide +kernel)

theorem r1436_vanishes :
    (tab.r1436.full K N tab).Vanishes bad value :=
  r1436_ok.vanishes tab_ready (by decide +kernel)

theorem r1443_vanishes :
    (tab.r1443.full K N tab).Vanishes bad value :=
  r1443_ok.vanishes tab_ready (by decide +kernel)

theorem r1445_vanishes :
    (tab.r1445.full K N tab).Vanishes bad value :=
  r1445_ok.vanishes tab_ready (by decide +kernel)

theorem r1452_vanishes :
    (tab.r1452.full K N tab).Vanishes bad value :=
  r1452_ok.vanishes tab_ready (by decide +kernel)

theorem r1458_vanishes :
    (tab.r1458.full K N tab).Vanishes bad value :=
  r1458_ok.vanishes tab_ready (by decide +kernel)

theorem r1459_vanishes :
    (tab.r1459.full K N tab).Vanishes bad value :=
  r1459_ok.vanishes tab_ready (by decide +kernel)

theorem r1460_vanishes :
    (tab.r1460.full K N tab).Vanishes bad value :=
  r1460_ok.vanishes tab_ready (by decide +kernel)

theorem r1469_vanishes :
    (tab.r1469.full K N tab).Vanishes bad value :=
  r1469_ok.vanishes tab_ready (by decide +kernel)

theorem r1474_vanishes :
    (tab.r1474.full K N tab).Vanishes bad value :=
  r1474_ok.vanishes tab_ready (by decide +kernel)

theorem r1481_vanishes :
    (tab.r1481.full K N tab).Vanishes bad value :=
  r1481_ok.vanishes tab_ready (by decide +kernel)

theorem r1488_vanishes :
    (tab.r1488.full K N tab).Vanishes bad value :=
  r1488_ok.vanishes tab_ready (by decide +kernel)

theorem r1500_vanishes :
    (tab.r1500.full K N tab).Vanishes bad value :=
  r1500_ok.vanishes tab_ready (by decide +kernel)

theorem r1502_vanishes :
    (tab.r1502.full K N tab).Vanishes bad value :=
  r1502_ok.vanishes tab_ready (by decide +kernel)

theorem r1505_vanishes :
    (tab.r1505.full K N tab).Vanishes bad value :=
  r1505_ok.vanishes tab_ready (by decide +kernel)

theorem r1509_vanishes :
    (tab.r1509.full K N tab).Vanishes bad value :=
  r1509_ok.vanishes tab_ready (by decide +kernel)

theorem r1510_vanishes :
    (tab.r1510.full K N tab).Vanishes bad value :=
  r1510_ok.vanishes tab_ready (by decide +kernel)

theorem r1512_vanishes :
    (tab.r1512.full K N tab).Vanishes bad value :=
  r1512_ok.vanishes tab_ready (by decide +kernel)

theorem r1517_vanishes :
    (tab.r1517.full K N tab).Vanishes bad value :=
  r1517_ok.vanishes tab_ready (by decide +kernel)

theorem r1520_vanishes :
    (tab.r1520.full K N tab).Vanishes bad value :=
  r1520_ok.vanishes tab_ready (by decide +kernel)

theorem r1523_vanishes :
    (tab.r1523.full K N tab).Vanishes bad value :=
  r1523_ok.vanishes tab_ready (by decide +kernel)

theorem r1533_vanishes :
    (tab.r1533.full K N tab).Vanishes bad value :=
  r1533_ok.vanishes tab_ready (by decide +kernel)

theorem r1534_vanishes :
    (tab.r1534.full K N tab).Vanishes bad value :=
  r1534_ok.vanishes tab_ready (by decide +kernel)

theorem r1535_vanishes :
    (tab.r1535.full K N tab).Vanishes bad value :=
  r1535_ok.vanishes tab_ready (by decide +kernel)

theorem r1536_vanishes :
    (tab.r1536.full K N tab).Vanishes bad value :=
  r1536_ok.vanishes tab_ready (by decide +kernel)

theorem r1537_vanishes :
    (tab.r1537.full K N tab).Vanishes bad value :=
  r1537_ok.vanishes tab_ready (by decide +kernel)

theorem r1544_vanishes :
    (tab.r1544.full K N tab).Vanishes bad value :=
  r1544_ok.vanishes tab_ready (by decide +kernel)

theorem r1545_vanishes :
    (tab.r1545.full K N tab).Vanishes bad value :=
  r1545_ok.vanishes tab_ready (by decide +kernel)

theorem r1546_vanishes :
    (tab.r1546.full K N tab).Vanishes bad value :=
  r1546_ok.vanishes tab_ready (by decide +kernel)

theorem r1547_vanishes :
    (tab.r1547.full K N tab).Vanishes bad value :=
  r1547_ok.vanishes tab_ready (by decide +kernel)

theorem r1548_vanishes :
    (tab.r1548.full K N tab).Vanishes bad value :=
  r1548_ok.vanishes tab_ready (by decide +kernel)

theorem r1549_vanishes :
    (tab.r1549.full K N tab).Vanishes bad value :=
  r1549_ok.vanishes tab_ready (by decide +kernel)

theorem r1552_vanishes :
    (tab.r1552.full K N tab).Vanishes bad value :=
  r1552_ok.vanishes tab_ready (by decide +kernel)

theorem r1553_vanishes :
    (tab.r1553.full K N tab).Vanishes bad value :=
  r1553_ok.vanishes tab_ready (by decide +kernel)

theorem r1583_vanishes :
    (tab.r1583.full K N tab).Vanishes bad value :=
  r1583_ok.vanishes tab_ready (by decide +kernel)

theorem r1584_vanishes :
    (tab.r1584.full K N tab).Vanishes bad value :=
  r1584_ok.vanishes tab_ready (by decide +kernel)

theorem r1587_vanishes :
    (tab.r1587.full K N tab).Vanishes bad value :=
  r1587_ok.vanishes tab_ready (by decide +kernel)

theorem r1595_vanishes :
    (tab.r1595.full K N tab).Vanishes bad value :=
  r1595_ok.vanishes tab_ready (by decide +kernel)

theorem r1602_vanishes :
    (tab.r1602.full K N tab).Vanishes bad value :=
  r1602_ok.vanishes tab_ready (by decide +kernel)

theorem r1625_vanishes :
    (tab.r1625.full K N tab).Vanishes bad value :=
  r1625_ok.vanishes tab_ready (by decide +kernel)

theorem r1627_vanishes :
    (tab.r1627.full K N tab).Vanishes bad value :=
  r1627_ok.vanishes tab_ready (by decide +kernel)

theorem r1635_vanishes :
    (tab.r1635.full K N tab).Vanishes bad value :=
  r1635_ok.vanishes tab_ready (by decide +kernel)

theorem r1645_vanishes :
    (tab.r1645.full K N tab).Vanishes bad value :=
  r1645_ok.vanishes tab_ready (by decide +kernel)

theorem r1651_vanishes :
    (tab.r1651.full K N tab).Vanishes bad value :=
  r1651_ok.vanishes tab_ready (by decide +kernel)

theorem r1687_vanishes :
    (tab.r1687.full K N tab).Vanishes bad value :=
  r1687_ok.vanishes tab_ready (by decide +kernel)

theorem r1713_vanishes :
    (tab.r1713.full K N tab).Vanishes bad value :=
  r1713_ok.vanishes tab_ready (by decide +kernel)

theorem r1756_vanishes :
    (tab.r1756.full K N tab).Vanishes bad value :=
  r1756_ok.vanishes tab_ready (by decide +kernel)

theorem r1758_vanishes :
    (tab.r1758.full K N tab).Vanishes bad value :=
  r1758_ok.vanishes tab_ready (by decide +kernel)

theorem r1788_vanishes :
    (tab.r1788.full K N tab).Vanishes bad value :=
  r1788_ok.vanishes tab_ready (by decide +kernel)

theorem r1828_vanishes :
    (tab.r1828.full K N tab).Vanishes bad value :=
  r1828_ok.vanishes tab_ready (by decide +kernel)

theorem r1840_vanishes :
    (tab.r1840.full K N tab).Vanishes bad value :=
  r1840_ok.vanishes tab_ready (by decide +kernel)

theorem r1859_vanishes :
    (tab.r1859.full K N tab).Vanishes bad value :=
  r1859_ok.vanishes tab_ready (by decide +kernel)

theorem r1863_vanishes :
    (tab.r1863.full K N tab).Vanishes bad value :=
  r1863_ok.vanishes tab_ready (by decide +kernel)

theorem r1868_vanishes :
    (tab.r1868.full K N tab).Vanishes bad value :=
  r1868_ok.vanishes tab_ready (by decide +kernel)

theorem r1881_vanishes :
    (tab.r1881.full K N tab).Vanishes bad value :=
  r1881_ok.vanishes tab_ready (by decide +kernel)

theorem r1911_vanishes :
    (tab.r1911.full K N tab).Vanishes bad value :=
  r1911_ok.vanishes tab_ready (by decide +kernel)

theorem r1922_vanishes :
    (tab.r1922.full K N tab).Vanishes bad value :=
  r1922_ok.vanishes tab_ready (by decide +kernel)

theorem r1931_vanishes :
    (tab.r1931.full K N tab).Vanishes bad value :=
  r1931_ok.vanishes tab_ready (by decide +kernel)

theorem r1935_vanishes :
    (tab.r1935.full K N tab).Vanishes bad value :=
  r1935_ok.vanishes tab_ready (by decide +kernel)

theorem r1940_vanishes :
    (tab.r1940.full K N tab).Vanishes bad value :=
  r1940_ok.vanishes tab_ready (by decide +kernel)

theorem r1959_vanishes :
    (tab.r1959.full K N tab).Vanishes bad value :=
  r1959_ok.vanishes tab_ready (by decide +kernel)

theorem r1967_vanishes :
    (tab.r1967.full K N tab).Vanishes bad value :=
  r1967_ok.vanishes tab_ready (by decide +kernel)

theorem r1981_vanishes :
    (tab.r1981.full K N tab).Vanishes bad value :=
  r1981_ok.vanishes tab_ready (by decide +kernel)

theorem r1989_vanishes :
    (tab.r1989.full K N tab).Vanishes bad value :=
  r1989_ok.vanishes tab_ready (by decide +kernel)

theorem r2018_vanishes :
    (tab.r2018.full K N tab).Vanishes bad value :=
  r2018_ok.vanishes tab_ready (by decide +kernel)

end QED.FourLoop.LoopC.NumC.System3
