/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Ready
public import QED.FourLoop.LoopB.NumB.System.Rows4
public import QED.FourLoop.LoopB.NumB.System.Rows5
public import QED.FourLoop.LoopB.NumB.System.Rows6

/-!
# The relations of the certificates at `d = 4`, part 2

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

theorem r844_vanishes : (tab.r844.full K N tab).Vanishes bad value :=
  r844_ok.vanishes tab_ready (by decide +kernel)

theorem r845_vanishes : (tab.r845.full K N tab).Vanishes bad value :=
  r845_ok.vanishes tab_ready (by decide +kernel)

theorem r846_vanishes : (tab.r846.full K N tab).Vanishes bad value :=
  r846_ok.vanishes tab_ready (by decide +kernel)

theorem r847_vanishes : (tab.r847.full K N tab).Vanishes bad value :=
  r847_ok.vanishes tab_ready (by decide +kernel)

theorem r848_vanishes : (tab.r848.full K N tab).Vanishes bad value :=
  r848_ok.vanishes tab_ready (by decide +kernel)

theorem r849_vanishes : (tab.r849.full K N tab).Vanishes bad value :=
  r849_ok.vanishes tab_ready (by decide +kernel)

theorem r850_vanishes : (tab.r850.full K N tab).Vanishes bad value :=
  r850_ok.vanishes tab_ready (by decide +kernel)

theorem r851_vanishes : (tab.r851.full K N tab).Vanishes bad value :=
  r851_ok.vanishes tab_ready (by decide +kernel)

theorem r853_vanishes : (tab.r853.full K N tab).Vanishes bad value :=
  r853_ok.vanishes tab_ready (by decide +kernel)

theorem r854_vanishes : (tab.r854.full K N tab).Vanishes bad value :=
  r854_ok.vanishes tab_ready (by decide +kernel)

theorem r856_vanishes : (tab.r856.full K N tab).Vanishes bad value :=
  r856_ok.vanishes tab_ready (by decide +kernel)

theorem r858_vanishes : (tab.r858.full K N tab).Vanishes bad value :=
  r858_ok.vanishes tab_ready (by decide +kernel)

theorem r860_vanishes : (tab.r860.full K N tab).Vanishes bad value :=
  r860_ok.vanishes tab_ready (by decide +kernel)

theorem r861_vanishes : (tab.r861.full K N tab).Vanishes bad value :=
  r861_ok.vanishes tab_ready (by decide +kernel)

theorem r862_vanishes : (tab.r862.full K N tab).Vanishes bad value :=
  r862_ok.vanishes tab_ready (by decide +kernel)

theorem r863_vanishes : (tab.r863.full K N tab).Vanishes bad value :=
  r863_ok.vanishes tab_ready (by decide +kernel)

theorem r864_vanishes : (tab.r864.full K N tab).Vanishes bad value :=
  r864_ok.vanishes tab_ready (by decide +kernel)

theorem r865_vanishes : (tab.r865.full K N tab).Vanishes bad value :=
  r865_ok.vanishes tab_ready (by decide +kernel)

theorem r866_vanishes : (tab.r866.full K N tab).Vanishes bad value :=
  r866_ok.vanishes tab_ready (by decide +kernel)

theorem r868_vanishes : (tab.r868.full K N tab).Vanishes bad value :=
  r868_ok.vanishes tab_ready (by decide +kernel)

theorem r869_vanishes : (tab.r869.full K N tab).Vanishes bad value :=
  r869_ok.vanishes tab_ready (by decide +kernel)

theorem r870_vanishes : (tab.r870.full K N tab).Vanishes bad value :=
  r870_ok.vanishes tab_ready (by decide +kernel)

theorem r871_vanishes : (tab.r871.full K N tab).Vanishes bad value :=
  r871_ok.vanishes tab_ready (by decide +kernel)

theorem r872_vanishes : (tab.r872.full K N tab).Vanishes bad value :=
  r872_ok.vanishes tab_ready (by decide +kernel)

theorem r873_vanishes : (tab.r873.full K N tab).Vanishes bad value :=
  r873_ok.vanishes tab_ready (by decide +kernel)

theorem r874_vanishes : (tab.r874.full K N tab).Vanishes bad value :=
  r874_ok.vanishes tab_ready (by decide +kernel)

theorem r875_vanishes : (tab.r875.full K N tab).Vanishes bad value :=
  r875_ok.vanishes tab_ready (by decide +kernel)

theorem r876_vanishes : (tab.r876.full K N tab).Vanishes bad value :=
  r876_ok.vanishes tab_ready (by decide +kernel)

theorem r877_vanishes : (tab.r877.full K N tab).Vanishes bad value :=
  r877_ok.vanishes tab_ready (by decide +kernel)

theorem r878_vanishes : (tab.r878.full K N tab).Vanishes bad value :=
  r878_ok.vanishes tab_ready (by decide +kernel)

theorem r879_vanishes : (tab.r879.full K N tab).Vanishes bad value :=
  r879_ok.vanishes tab_ready (by decide +kernel)

theorem r880_vanishes : (tab.r880.full K N tab).Vanishes bad value :=
  r880_ok.vanishes tab_ready (by decide +kernel)

theorem r881_vanishes : (tab.r881.full K N tab).Vanishes bad value :=
  r881_ok.vanishes tab_ready (by decide +kernel)

theorem r882_vanishes : (tab.r882.full K N tab).Vanishes bad value :=
  r882_ok.vanishes tab_ready (by decide +kernel)

theorem r883_vanishes : (tab.r883.full K N tab).Vanishes bad value :=
  r883_ok.vanishes tab_ready (by decide +kernel)

theorem r884_vanishes : (tab.r884.full K N tab).Vanishes bad value :=
  r884_ok.vanishes tab_ready (by decide +kernel)

theorem r885_vanishes : (tab.r885.full K N tab).Vanishes bad value :=
  r885_ok.vanishes tab_ready (by decide +kernel)

theorem r886_vanishes : (tab.r886.full K N tab).Vanishes bad value :=
  r886_ok.vanishes tab_ready (by decide +kernel)

theorem r887_vanishes : (tab.r887.full K N tab).Vanishes bad value :=
  r887_ok.vanishes tab_ready (by decide +kernel)

theorem r889_vanishes : (tab.r889.full K N tab).Vanishes bad value :=
  r889_ok.vanishes tab_ready (by decide +kernel)

theorem r890_vanishes : (tab.r890.full K N tab).Vanishes bad value :=
  r890_ok.vanishes tab_ready (by decide +kernel)

theorem r891_vanishes : (tab.r891.full K N tab).Vanishes bad value :=
  r891_ok.vanishes tab_ready (by decide +kernel)

theorem r892_vanishes : (tab.r892.full K N tab).Vanishes bad value :=
  r892_ok.vanishes tab_ready (by decide +kernel)

theorem r896_vanishes : (tab.r896.full K N tab).Vanishes bad value :=
  r896_ok.vanishes tab_ready (by decide +kernel)

theorem r900_vanishes : (tab.r900.full K N tab).Vanishes bad value :=
  r900_ok.vanishes tab_ready (by decide +kernel)

theorem r902_vanishes : (tab.r902.full K N tab).Vanishes bad value :=
  r902_ok.vanishes tab_ready (by decide +kernel)

theorem r903_vanishes : (tab.r903.full K N tab).Vanishes bad value :=
  r903_ok.vanishes tab_ready (by decide +kernel)

theorem r904_vanishes : (tab.r904.full K N tab).Vanishes bad value :=
  r904_ok.vanishes tab_ready (by decide +kernel)

theorem r905_vanishes : (tab.r905.full K N tab).Vanishes bad value :=
  r905_ok.vanishes tab_ready (by decide +kernel)

theorem r906_vanishes : (tab.r906.full K N tab).Vanishes bad value :=
  r906_ok.vanishes tab_ready (by decide +kernel)

theorem r908_vanishes : (tab.r908.full K N tab).Vanishes bad value :=
  r908_ok.vanishes tab_ready (by decide +kernel)

theorem r909_vanishes : (tab.r909.full K N tab).Vanishes bad value :=
  r909_ok.vanishes tab_ready (by decide +kernel)

theorem r910_vanishes : (tab.r910.full K N tab).Vanishes bad value :=
  r910_ok.vanishes tab_ready (by decide +kernel)

theorem r911_vanishes : (tab.r911.full K N tab).Vanishes bad value :=
  r911_ok.vanishes tab_ready (by decide +kernel)

theorem r912_vanishes : (tab.r912.full K N tab).Vanishes bad value :=
  r912_ok.vanishes tab_ready (by decide +kernel)

theorem r913_vanishes : (tab.r913.full K N tab).Vanishes bad value :=
  r913_ok.vanishes tab_ready (by decide +kernel)

theorem r914_vanishes : (tab.r914.full K N tab).Vanishes bad value :=
  r914_ok.vanishes tab_ready (by decide +kernel)

theorem r915_vanishes : (tab.r915.full K N tab).Vanishes bad value :=
  r915_ok.vanishes tab_ready (by decide +kernel)

theorem r917_vanishes : (tab.r917.full K N tab).Vanishes bad value :=
  r917_ok.vanishes tab_ready (by decide +kernel)

theorem r918_vanishes : (tab.r918.full K N tab).Vanishes bad value :=
  r918_ok.vanishes tab_ready (by decide +kernel)

theorem r923_vanishes : (tab.r923.full K N tab).Vanishes bad value :=
  r923_ok.vanishes tab_ready (by decide +kernel)

theorem r924_vanishes : (tab.r924.full K N tab).Vanishes bad value :=
  r924_ok.vanishes tab_ready (by decide +kernel)

theorem r925_vanishes : (tab.r925.full K N tab).Vanishes bad value :=
  r925_ok.vanishes tab_ready (by decide +kernel)

theorem r926_vanishes : (tab.r926.full K N tab).Vanishes bad value :=
  r926_ok.vanishes tab_ready (by decide +kernel)

theorem r927_vanishes : (tab.r927.full K N tab).Vanishes bad value :=
  r927_ok.vanishes tab_ready (by decide +kernel)

theorem r928_vanishes : (tab.r928.full K N tab).Vanishes bad value :=
  r928_ok.vanishes tab_ready (by decide +kernel)

theorem r929_vanishes : (tab.r929.full K N tab).Vanishes bad value :=
  r929_ok.vanishes tab_ready (by decide +kernel)

theorem r930_vanishes : (tab.r930.full K N tab).Vanishes bad value :=
  r930_ok.vanishes tab_ready (by decide +kernel)

theorem r931_vanishes : (tab.r931.full K N tab).Vanishes bad value :=
  r931_ok.vanishes tab_ready (by decide +kernel)

theorem r933_vanishes : (tab.r933.full K N tab).Vanishes bad value :=
  r933_ok.vanishes tab_ready (by decide +kernel)

theorem r934_vanishes : (tab.r934.full K N tab).Vanishes bad value :=
  r934_ok.vanishes tab_ready (by decide +kernel)

theorem r936_vanishes : (tab.r936.full K N tab).Vanishes bad value :=
  r936_ok.vanishes tab_ready (by decide +kernel)

theorem r937_vanishes : (tab.r937.full K N tab).Vanishes bad value :=
  r937_ok.vanishes tab_ready (by decide +kernel)

theorem r938_vanishes : (tab.r938.full K N tab).Vanishes bad value :=
  r938_ok.vanishes tab_ready (by decide +kernel)

theorem r939_vanishes : (tab.r939.full K N tab).Vanishes bad value :=
  r939_ok.vanishes tab_ready (by decide +kernel)

theorem r940_vanishes : (tab.r940.full K N tab).Vanishes bad value :=
  r940_ok.vanishes tab_ready (by decide +kernel)

theorem r941_vanishes : (tab.r941.full K N tab).Vanishes bad value :=
  r941_ok.vanishes tab_ready (by decide +kernel)

theorem r942_vanishes : (tab.r942.full K N tab).Vanishes bad value :=
  r942_ok.vanishes tab_ready (by decide +kernel)

theorem r943_vanishes : (tab.r943.full K N tab).Vanishes bad value :=
  r943_ok.vanishes tab_ready (by decide +kernel)

theorem r944_vanishes : (tab.r944.full K N tab).Vanishes bad value :=
  r944_ok.vanishes tab_ready (by decide +kernel)

theorem r945_vanishes : (tab.r945.full K N tab).Vanishes bad value :=
  r945_ok.vanishes tab_ready (by decide +kernel)

theorem r946_vanishes : (tab.r946.full K N tab).Vanishes bad value :=
  r946_ok.vanishes tab_ready (by decide +kernel)

theorem r947_vanishes : (tab.r947.full K N tab).Vanishes bad value :=
  r947_ok.vanishes tab_ready (by decide +kernel)

theorem r948_vanishes : (tab.r948.full K N tab).Vanishes bad value :=
  r948_ok.vanishes tab_ready (by decide +kernel)

theorem r949_vanishes : (tab.r949.full K N tab).Vanishes bad value :=
  r949_ok.vanishes tab_ready (by decide +kernel)

theorem r950_vanishes : (tab.r950.full K N tab).Vanishes bad value :=
  r950_ok.vanishes tab_ready (by decide +kernel)

theorem r951_vanishes : (tab.r951.full K N tab).Vanishes bad value :=
  r951_ok.vanishes tab_ready (by decide +kernel)

theorem r952_vanishes : (tab.r952.full K N tab).Vanishes bad value :=
  r952_ok.vanishes tab_ready (by decide +kernel)

theorem r953_vanishes : (tab.r953.full K N tab).Vanishes bad value :=
  r953_ok.vanishes tab_ready (by decide +kernel)

theorem r956_vanishes : (tab.r956.full K N tab).Vanishes bad value :=
  r956_ok.vanishes tab_ready (by decide +kernel)

theorem r958_vanishes : (tab.r958.full K N tab).Vanishes bad value :=
  r958_ok.vanishes tab_ready (by decide +kernel)

theorem r959_vanishes : (tab.r959.full K N tab).Vanishes bad value :=
  r959_ok.vanishes tab_ready (by decide +kernel)

theorem r961_vanishes : (tab.r961.full K N tab).Vanishes bad value :=
  r961_ok.vanishes tab_ready (by decide +kernel)

theorem r964_vanishes : (tab.r964.full K N tab).Vanishes bad value :=
  r964_ok.vanishes tab_ready (by decide +kernel)

theorem r966_vanishes : (tab.r966.full K N tab).Vanishes bad value :=
  r966_ok.vanishes tab_ready (by decide +kernel)

theorem r967_vanishes : (tab.r967.full K N tab).Vanishes bad value :=
  r967_ok.vanishes tab_ready (by decide +kernel)

theorem r971_vanishes : (tab.r971.full K N tab).Vanishes bad value :=
  r971_ok.vanishes tab_ready (by decide +kernel)

theorem r973_vanishes : (tab.r973.full K N tab).Vanishes bad value :=
  r973_ok.vanishes tab_ready (by decide +kernel)

theorem r990_vanishes : (tab.r990.full K N tab).Vanishes bad value :=
  r990_ok.vanishes tab_ready (by decide +kernel)

theorem r991_vanishes : (tab.r991.full K N tab).Vanishes bad value :=
  r991_ok.vanishes tab_ready (by decide +kernel)

theorem r996_vanishes : (tab.r996.full K N tab).Vanishes bad value :=
  r996_ok.vanishes tab_ready (by decide +kernel)

theorem r997_vanishes : (tab.r997.full K N tab).Vanishes bad value :=
  r997_ok.vanishes tab_ready (by decide +kernel)

theorem r998_vanishes : (tab.r998.full K N tab).Vanishes bad value :=
  r998_ok.vanishes tab_ready (by decide +kernel)

theorem r999_vanishes : (tab.r999.full K N tab).Vanishes bad value :=
  r999_ok.vanishes tab_ready (by decide +kernel)

theorem r1000_vanishes : (tab.r1000.full K N tab).Vanishes bad value :=
  r1000_ok.vanishes tab_ready (by decide +kernel)

theorem r1001_vanishes : (tab.r1001.full K N tab).Vanishes bad value :=
  r1001_ok.vanishes tab_ready (by decide +kernel)

theorem r1003_vanishes : (tab.r1003.full K N tab).Vanishes bad value :=
  r1003_ok.vanishes tab_ready (by decide +kernel)

theorem r1005_vanishes : (tab.r1005.full K N tab).Vanishes bad value :=
  r1005_ok.vanishes tab_ready (by decide +kernel)

theorem r1006_vanishes : (tab.r1006.full K N tab).Vanishes bad value :=
  r1006_ok.vanishes tab_ready (by decide +kernel)

theorem r1007_vanishes : (tab.r1007.full K N tab).Vanishes bad value :=
  r1007_ok.vanishes tab_ready (by decide +kernel)

theorem r1008_vanishes : (tab.r1008.full K N tab).Vanishes bad value :=
  r1008_ok.vanishes tab_ready (by decide +kernel)

theorem r1010_vanishes : (tab.r1010.full K N tab).Vanishes bad value :=
  r1010_ok.vanishes tab_ready (by decide +kernel)

theorem r1011_vanishes : (tab.r1011.full K N tab).Vanishes bad value :=
  r1011_ok.vanishes tab_ready (by decide +kernel)

theorem r1012_vanishes : (tab.r1012.full K N tab).Vanishes bad value :=
  r1012_ok.vanishes tab_ready (by decide +kernel)

theorem r1013_vanishes : (tab.r1013.full K N tab).Vanishes bad value :=
  r1013_ok.vanishes tab_ready (by decide +kernel)

theorem r1014_vanishes : (tab.r1014.full K N tab).Vanishes bad value :=
  r1014_ok.vanishes tab_ready (by decide +kernel)

theorem r1015_vanishes : (tab.r1015.full K N tab).Vanishes bad value :=
  r1015_ok.vanishes tab_ready (by decide +kernel)

theorem r1016_vanishes : (tab.r1016.full K N tab).Vanishes bad value :=
  r1016_ok.vanishes tab_ready (by decide +kernel)

theorem r1018_vanishes : (tab.r1018.full K N tab).Vanishes bad value :=
  r1018_ok.vanishes tab_ready (by decide +kernel)

theorem r1019_vanishes : (tab.r1019.full K N tab).Vanishes bad value :=
  r1019_ok.vanishes tab_ready (by decide +kernel)

theorem r1023_vanishes : (tab.r1023.full K N tab).Vanishes bad value :=
  r1023_ok.vanishes tab_ready (by decide +kernel)

theorem r1024_vanishes : (tab.r1024.full K N tab).Vanishes bad value :=
  r1024_ok.vanishes tab_ready (by decide +kernel)

theorem r1025_vanishes : (tab.r1025.full K N tab).Vanishes bad value :=
  r1025_ok.vanishes tab_ready (by decide +kernel)

theorem r1029_vanishes : (tab.r1029.full K N tab).Vanishes bad value :=
  r1029_ok.vanishes tab_ready (by decide +kernel)

theorem r1030_vanishes : (tab.r1030.full K N tab).Vanishes bad value :=
  r1030_ok.vanishes tab_ready (by decide +kernel)

theorem r1046_vanishes : (tab.r1046.full K N tab).Vanishes bad value :=
  r1046_ok.vanishes tab_ready (by decide +kernel)

theorem r1047_vanishes : (tab.r1047.full K N tab).Vanishes bad value :=
  r1047_ok.vanishes tab_ready (by decide +kernel)

theorem r1048_vanishes : (tab.r1048.full K N tab).Vanishes bad value :=
  r1048_ok.vanishes tab_ready (by decide +kernel)

theorem r1049_vanishes : (tab.r1049.full K N tab).Vanishes bad value :=
  r1049_ok.vanishes tab_ready (by decide +kernel)

theorem r1050_vanishes : (tab.r1050.full K N tab).Vanishes bad value :=
  r1050_ok.vanishes tab_ready (by decide +kernel)

theorem r1051_vanishes : (tab.r1051.full K N tab).Vanishes bad value :=
  r1051_ok.vanishes tab_ready (by decide +kernel)

theorem r1052_vanishes : (tab.r1052.full K N tab).Vanishes bad value :=
  r1052_ok.vanishes tab_ready (by decide +kernel)

theorem r1053_vanishes : (tab.r1053.full K N tab).Vanishes bad value :=
  r1053_ok.vanishes tab_ready (by decide +kernel)

theorem r1054_vanishes : (tab.r1054.full K N tab).Vanishes bad value :=
  r1054_ok.vanishes tab_ready (by decide +kernel)

theorem r1056_vanishes : (tab.r1056.full K N tab).Vanishes bad value :=
  r1056_ok.vanishes tab_ready (by decide +kernel)

theorem r1062_vanishes : (tab.r1062.full K N tab).Vanishes bad value :=
  r1062_ok.vanishes tab_ready (by decide +kernel)

theorem r1066_vanishes : (tab.r1066.full K N tab).Vanishes bad value :=
  r1066_ok.vanishes tab_ready (by decide +kernel)

theorem r1067_vanishes : (tab.r1067.full K N tab).Vanishes bad value :=
  r1067_ok.vanishes tab_ready (by decide +kernel)

theorem r1068_vanishes : (tab.r1068.full K N tab).Vanishes bad value :=
  r1068_ok.vanishes tab_ready (by decide +kernel)

theorem r1069_vanishes : (tab.r1069.full K N tab).Vanishes bad value :=
  r1069_ok.vanishes tab_ready (by decide +kernel)

theorem r1071_vanishes : (tab.r1071.full K N tab).Vanishes bad value :=
  r1071_ok.vanishes tab_ready (by decide +kernel)

theorem r1072_vanishes : (tab.r1072.full K N tab).Vanishes bad value :=
  r1072_ok.vanishes tab_ready (by decide +kernel)

theorem r1073_vanishes : (tab.r1073.full K N tab).Vanishes bad value :=
  r1073_ok.vanishes tab_ready (by decide +kernel)

theorem r1074_vanishes : (tab.r1074.full K N tab).Vanishes bad value :=
  r1074_ok.vanishes tab_ready (by decide +kernel)

theorem r1075_vanishes : (tab.r1075.full K N tab).Vanishes bad value :=
  r1075_ok.vanishes tab_ready (by decide +kernel)

theorem r1076_vanishes : (tab.r1076.full K N tab).Vanishes bad value :=
  r1076_ok.vanishes tab_ready (by decide +kernel)

theorem r1077_vanishes : (tab.r1077.full K N tab).Vanishes bad value :=
  r1077_ok.vanishes tab_ready (by decide +kernel)

theorem r1078_vanishes : (tab.r1078.full K N tab).Vanishes bad value :=
  r1078_ok.vanishes tab_ready (by decide +kernel)

theorem r1080_vanishes : (tab.r1080.full K N tab).Vanishes bad value :=
  r1080_ok.vanishes tab_ready (by decide +kernel)

theorem r1081_vanishes : (tab.r1081.full K N tab).Vanishes bad value :=
  r1081_ok.vanishes tab_ready (by decide +kernel)

theorem r1082_vanishes : (tab.r1082.full K N tab).Vanishes bad value :=
  r1082_ok.vanishes tab_ready (by decide +kernel)

theorem r1084_vanishes : (tab.r1084.full K N tab).Vanishes bad value :=
  r1084_ok.vanishes tab_ready (by decide +kernel)

theorem r1085_vanishes : (tab.r1085.full K N tab).Vanishes bad value :=
  r1085_ok.vanishes tab_ready (by decide +kernel)

theorem r1086_vanishes : (tab.r1086.full K N tab).Vanishes bad value :=
  r1086_ok.vanishes tab_ready (by decide +kernel)

theorem r1087_vanishes : (tab.r1087.full K N tab).Vanishes bad value :=
  r1087_ok.vanishes tab_ready (by decide +kernel)

theorem r1088_vanishes : (tab.r1088.full K N tab).Vanishes bad value :=
  r1088_ok.vanishes tab_ready (by decide +kernel)

theorem r1089_vanishes : (tab.r1089.full K N tab).Vanishes bad value :=
  r1089_ok.vanishes tab_ready (by decide +kernel)

theorem r1090_vanishes : (tab.r1090.full K N tab).Vanishes bad value :=
  r1090_ok.vanishes tab_ready (by decide +kernel)

theorem r1091_vanishes : (tab.r1091.full K N tab).Vanishes bad value :=
  r1091_ok.vanishes tab_ready (by decide +kernel)

theorem r1092_vanishes : (tab.r1092.full K N tab).Vanishes bad value :=
  r1092_ok.vanishes tab_ready (by decide +kernel)

theorem r1093_vanishes : (tab.r1093.full K N tab).Vanishes bad value :=
  r1093_ok.vanishes tab_ready (by decide +kernel)

theorem r1094_vanishes : (tab.r1094.full K N tab).Vanishes bad value :=
  r1094_ok.vanishes tab_ready (by decide +kernel)

theorem r1095_vanishes : (tab.r1095.full K N tab).Vanishes bad value :=
  r1095_ok.vanishes tab_ready (by decide +kernel)

theorem r1096_vanishes : (tab.r1096.full K N tab).Vanishes bad value :=
  r1096_ok.vanishes tab_ready (by decide +kernel)

theorem r1097_vanishes : (tab.r1097.full K N tab).Vanishes bad value :=
  r1097_ok.vanishes tab_ready (by decide +kernel)

theorem r1098_vanishes : (tab.r1098.full K N tab).Vanishes bad value :=
  r1098_ok.vanishes tab_ready (by decide +kernel)

theorem r1099_vanishes : (tab.r1099.full K N tab).Vanishes bad value :=
  r1099_ok.vanishes tab_ready (by decide +kernel)

theorem r1100_vanishes : (tab.r1100.full K N tab).Vanishes bad value :=
  r1100_ok.vanishes tab_ready (by decide +kernel)

theorem r1101_vanishes : (tab.r1101.full K N tab).Vanishes bad value :=
  r1101_ok.vanishes tab_ready (by decide +kernel)

theorem r1102_vanishes : (tab.r1102.full K N tab).Vanishes bad value :=
  r1102_ok.vanishes tab_ready (by decide +kernel)

theorem r1103_vanishes : (tab.r1103.full K N tab).Vanishes bad value :=
  r1103_ok.vanishes tab_ready (by decide +kernel)

theorem r1104_vanishes : (tab.r1104.full K N tab).Vanishes bad value :=
  r1104_ok.vanishes tab_ready (by decide +kernel)

theorem r1105_vanishes : (tab.r1105.full K N tab).Vanishes bad value :=
  r1105_ok.vanishes tab_ready (by decide +kernel)

theorem r1106_vanishes : (tab.r1106.full K N tab).Vanishes bad value :=
  r1106_ok.vanishes tab_ready (by decide +kernel)

theorem r1107_vanishes : (tab.r1107.full K N tab).Vanishes bad value :=
  r1107_ok.vanishes tab_ready (by decide +kernel)

theorem r1108_vanishes : (tab.r1108.full K N tab).Vanishes bad value :=
  r1108_ok.vanishes tab_ready (by decide +kernel)

theorem r1109_vanishes : (tab.r1109.full K N tab).Vanishes bad value :=
  r1109_ok.vanishes tab_ready (by decide +kernel)

theorem r1112_vanishes : (tab.r1112.full K N tab).Vanishes bad value :=
  r1112_ok.vanishes tab_ready (by decide +kernel)

theorem r1113_vanishes : (tab.r1113.full K N tab).Vanishes bad value :=
  r1113_ok.vanishes tab_ready (by decide +kernel)

theorem r1117_vanishes : (tab.r1117.full K N tab).Vanishes bad value :=
  r1117_ok.vanishes tab_ready (by decide +kernel)

theorem r1120_vanishes : (tab.r1120.full K N tab).Vanishes bad value :=
  r1120_ok.vanishes tab_ready (by decide +kernel)

theorem r1121_vanishes : (tab.r1121.full K N tab).Vanishes bad value :=
  r1121_ok.vanishes tab_ready (by decide +kernel)

theorem r1123_vanishes : (tab.r1123.full K N tab).Vanishes bad value :=
  r1123_ok.vanishes tab_ready (by decide +kernel)

theorem r1126_vanishes : (tab.r1126.full K N tab).Vanishes bad value :=
  r1126_ok.vanishes tab_ready (by decide +kernel)

theorem r1131_vanishes : (tab.r1131.full K N tab).Vanishes bad value :=
  r1131_ok.vanishes tab_ready (by decide +kernel)

theorem r1132_vanishes : (tab.r1132.full K N tab).Vanishes bad value :=
  r1132_ok.vanishes tab_ready (by decide +kernel)

theorem r1134_vanishes : (tab.r1134.full K N tab).Vanishes bad value :=
  r1134_ok.vanishes tab_ready (by decide +kernel)

theorem r1137_vanishes : (tab.r1137.full K N tab).Vanishes bad value :=
  r1137_ok.vanishes tab_ready (by decide +kernel)

theorem r1140_vanishes : (tab.r1140.full K N tab).Vanishes bad value :=
  r1140_ok.vanishes tab_ready (by decide +kernel)

theorem r1145_vanishes : (tab.r1145.full K N tab).Vanishes bad value :=
  r1145_ok.vanishes tab_ready (by decide +kernel)

theorem r1147_vanishes : (tab.r1147.full K N tab).Vanishes bad value :=
  r1147_ok.vanishes tab_ready (by decide +kernel)

theorem r1148_vanishes : (tab.r1148.full K N tab).Vanishes bad value :=
  r1148_ok.vanishes tab_ready (by decide +kernel)

theorem r1149_vanishes : (tab.r1149.full K N tab).Vanishes bad value :=
  r1149_ok.vanishes tab_ready (by decide +kernel)

theorem r1150_vanishes : (tab.r1150.full K N tab).Vanishes bad value :=
  r1150_ok.vanishes tab_ready (by decide +kernel)

theorem r1154_vanishes : (tab.r1154.full K N tab).Vanishes bad value :=
  r1154_ok.vanishes tab_ready (by decide +kernel)

theorem r1155_vanishes : (tab.r1155.full K N tab).Vanishes bad value :=
  r1155_ok.vanishes tab_ready (by decide +kernel)

theorem r1156_vanishes : (tab.r1156.full K N tab).Vanishes bad value :=
  r1156_ok.vanishes tab_ready (by decide +kernel)

theorem r1158_vanishes : (tab.r1158.full K N tab).Vanishes bad value :=
  r1158_ok.vanishes tab_ready (by decide +kernel)

theorem r1160_vanishes : (tab.r1160.full K N tab).Vanishes bad value :=
  r1160_ok.vanishes tab_ready (by decide +kernel)

theorem r1161_vanishes : (tab.r1161.full K N tab).Vanishes bad value :=
  r1161_ok.vanishes tab_ready (by decide +kernel)

theorem r1163_vanishes : (tab.r1163.full K N tab).Vanishes bad value :=
  r1163_ok.vanishes tab_ready (by decide +kernel)

theorem r1164_vanishes : (tab.r1164.full K N tab).Vanishes bad value :=
  r1164_ok.vanishes tab_ready (by decide +kernel)

theorem r1166_vanishes : (tab.r1166.full K N tab).Vanishes bad value :=
  r1166_ok.vanishes tab_ready (by decide +kernel)

theorem r1167_vanishes : (tab.r1167.full K N tab).Vanishes bad value :=
  r1167_ok.vanishes tab_ready (by decide +kernel)

theorem r1168_vanishes : (tab.r1168.full K N tab).Vanishes bad value :=
  r1168_ok.vanishes tab_ready (by decide +kernel)

theorem r1169_vanishes : (tab.r1169.full K N tab).Vanishes bad value :=
  r1169_ok.vanishes tab_ready (by decide +kernel)

theorem r1170_vanishes : (tab.r1170.full K N tab).Vanishes bad value :=
  r1170_ok.vanishes tab_ready (by decide +kernel)

theorem r1171_vanishes : (tab.r1171.full K N tab).Vanishes bad value :=
  r1171_ok.vanishes tab_ready (by decide +kernel)

theorem r1172_vanishes : (tab.r1172.full K N tab).Vanishes bad value :=
  r1172_ok.vanishes tab_ready (by decide +kernel)

theorem r1173_vanishes : (tab.r1173.full K N tab).Vanishes bad value :=
  r1173_ok.vanishes tab_ready (by decide +kernel)

theorem r1174_vanishes : (tab.r1174.full K N tab).Vanishes bad value :=
  r1174_ok.vanishes tab_ready (by decide +kernel)

theorem r1175_vanishes : (tab.r1175.full K N tab).Vanishes bad value :=
  r1175_ok.vanishes tab_ready (by decide +kernel)

theorem r1176_vanishes : (tab.r1176.full K N tab).Vanishes bad value :=
  r1176_ok.vanishes tab_ready (by decide +kernel)

theorem r1177_vanishes : (tab.r1177.full K N tab).Vanishes bad value :=
  r1177_ok.vanishes tab_ready (by decide +kernel)

theorem r1178_vanishes : (tab.r1178.full K N tab).Vanishes bad value :=
  r1178_ok.vanishes tab_ready (by decide +kernel)

theorem r1179_vanishes : (tab.r1179.full K N tab).Vanishes bad value :=
  r1179_ok.vanishes tab_ready (by decide +kernel)

theorem r1180_vanishes : (tab.r1180.full K N tab).Vanishes bad value :=
  r1180_ok.vanishes tab_ready (by decide +kernel)

theorem r1181_vanishes : (tab.r1181.full K N tab).Vanishes bad value :=
  r1181_ok.vanishes tab_ready (by decide +kernel)

theorem r1182_vanishes : (tab.r1182.full K N tab).Vanishes bad value :=
  r1182_ok.vanishes tab_ready (by decide +kernel)

theorem r1183_vanishes : (tab.r1183.full K N tab).Vanishes bad value :=
  r1183_ok.vanishes tab_ready (by decide +kernel)

theorem r1184_vanishes : (tab.r1184.full K N tab).Vanishes bad value :=
  r1184_ok.vanishes tab_ready (by decide +kernel)

theorem r1185_vanishes : (tab.r1185.full K N tab).Vanishes bad value :=
  r1185_ok.vanishes tab_ready (by decide +kernel)

theorem r1186_vanishes : (tab.r1186.full K N tab).Vanishes bad value :=
  r1186_ok.vanishes tab_ready (by decide +kernel)

theorem r1187_vanishes : (tab.r1187.full K N tab).Vanishes bad value :=
  r1187_ok.vanishes tab_ready (by decide +kernel)

theorem r1188_vanishes : (tab.r1188.full K N tab).Vanishes bad value :=
  r1188_ok.vanishes tab_ready (by decide +kernel)

theorem r1189_vanishes : (tab.r1189.full K N tab).Vanishes bad value :=
  r1189_ok.vanishes tab_ready (by decide +kernel)

theorem r1190_vanishes : (tab.r1190.full K N tab).Vanishes bad value :=
  r1190_ok.vanishes tab_ready (by decide +kernel)

theorem r1191_vanishes : (tab.r1191.full K N tab).Vanishes bad value :=
  r1191_ok.vanishes tab_ready (by decide +kernel)

theorem r1193_vanishes : (tab.r1193.full K N tab).Vanishes bad value :=
  r1193_ok.vanishes tab_ready (by decide +kernel)

theorem r1195_vanishes : (tab.r1195.full K N tab).Vanishes bad value :=
  r1195_ok.vanishes tab_ready (by decide +kernel)

theorem r1198_vanishes : (tab.r1198.full K N tab).Vanishes bad value :=
  r1198_ok.vanishes tab_ready (by decide +kernel)

theorem r1200_vanishes : (tab.r1200.full K N tab).Vanishes bad value :=
  r1200_ok.vanishes tab_ready (by decide +kernel)

theorem r1201_vanishes : (tab.r1201.full K N tab).Vanishes bad value :=
  r1201_ok.vanishes tab_ready (by decide +kernel)

theorem r1203_vanishes : (tab.r1203.full K N tab).Vanishes bad value :=
  r1203_ok.vanishes tab_ready (by decide +kernel)

theorem r1204_vanishes : (tab.r1204.full K N tab).Vanishes bad value :=
  r1204_ok.vanishes tab_ready (by decide +kernel)

theorem r1205_vanishes : (tab.r1205.full K N tab).Vanishes bad value :=
  r1205_ok.vanishes tab_ready (by decide +kernel)

theorem r1206_vanishes : (tab.r1206.full K N tab).Vanishes bad value :=
  r1206_ok.vanishes tab_ready (by decide +kernel)

theorem r1208_vanishes : (tab.r1208.full K N tab).Vanishes bad value :=
  r1208_ok.vanishes tab_ready (by decide +kernel)

theorem r1215_vanishes : (tab.r1215.full K N tab).Vanishes bad value :=
  r1215_ok.vanishes tab_ready (by decide +kernel)

theorem r1216_vanishes : (tab.r1216.full K N tab).Vanishes bad value :=
  r1216_ok.vanishes tab_ready (by decide +kernel)

theorem r1217_vanishes : (tab.r1217.full K N tab).Vanishes bad value :=
  r1217_ok.vanishes tab_ready (by decide +kernel)

theorem r1218_vanishes : (tab.r1218.full K N tab).Vanishes bad value :=
  r1218_ok.vanishes tab_ready (by decide +kernel)

theorem r1219_vanishes : (tab.r1219.full K N tab).Vanishes bad value :=
  r1219_ok.vanishes tab_ready (by decide +kernel)

theorem r1220_vanishes : (tab.r1220.full K N tab).Vanishes bad value :=
  r1220_ok.vanishes tab_ready (by decide +kernel)

theorem r1221_vanishes : (tab.r1221.full K N tab).Vanishes bad value :=
  r1221_ok.vanishes tab_ready (by decide +kernel)

theorem r1222_vanishes : (tab.r1222.full K N tab).Vanishes bad value :=
  r1222_ok.vanishes tab_ready (by decide +kernel)

theorem r1223_vanishes : (tab.r1223.full K N tab).Vanishes bad value :=
  r1223_ok.vanishes tab_ready (by decide +kernel)

theorem r1224_vanishes : (tab.r1224.full K N tab).Vanishes bad value :=
  r1224_ok.vanishes tab_ready (by decide +kernel)

theorem r1225_vanishes : (tab.r1225.full K N tab).Vanishes bad value :=
  r1225_ok.vanishes tab_ready (by decide +kernel)

theorem r1226_vanishes : (tab.r1226.full K N tab).Vanishes bad value :=
  r1226_ok.vanishes tab_ready (by decide +kernel)

end QED.FourLoop.LoopB.NumB.System
