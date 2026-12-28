/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System2.Ready
public import QED.FourLoop.LoopC.NumC.System2.Rows0
public import QED.FourLoop.LoopC.NumC.System2.Rows1
public import QED.FourLoop.LoopC.NumC.System2.Rows2
public import QED.FourLoop.LoopC.NumC.System2.Rows3
public import QED.FourLoop.LoopC.NumC.System2.Rows4

/-!
# The relations of the certificates at `d = 4`, part 0

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC.System2

variable {bad : Finset ℝ}

theorem d208_vanishes :
    (tab.d208.full K N tab).Vanishes bad value :=
  d208_ok.vanishes tab_ready (by decide +kernel)

theorem d209_vanishes :
    (tab.d209.full K N tab).Vanishes bad value :=
  d209_ok.vanishes tab_ready (by decide +kernel)

theorem r474_vanishes :
    (tab.r474.full K N tab).Vanishes bad value :=
  r474_ok.vanishes tab_ready (by decide +kernel)

theorem r488_vanishes :
    (tab.r488.full K N tab).Vanishes bad value :=
  r488_ok.vanishes tab_ready (by decide +kernel)

theorem r498_vanishes :
    (tab.r498.full K N tab).Vanishes bad value :=
  r498_ok.vanishes tab_ready (by decide +kernel)

theorem r651_vanishes :
    (tab.r651.full K N tab).Vanishes bad value :=
  r651_ok.vanishes tab_ready (by decide +kernel)

theorem r693_vanishes :
    (tab.r693.full K N tab).Vanishes bad value :=
  r693_ok.vanishes tab_ready (by decide +kernel)

theorem r949_vanishes :
    (tab.r949.full K N tab).Vanishes bad value :=
  r949_ok.vanishes tab_ready (by decide +kernel)

theorem r972_vanishes :
    (tab.r972.full K N tab).Vanishes bad value :=
  r972_ok.vanishes tab_ready (by decide +kernel)

theorem r1026_vanishes :
    (tab.r1026.full K N tab).Vanishes bad value :=
  r1026_ok.vanishes tab_ready (by decide +kernel)

theorem r1161_vanishes :
    (tab.r1161.full K N tab).Vanishes bad value :=
  r1161_ok.vanishes tab_ready (by decide +kernel)

theorem r1167_vanishes :
    (tab.r1167.full K N tab).Vanishes bad value :=
  r1167_ok.vanishes tab_ready (by decide +kernel)

theorem r1172_vanishes :
    (tab.r1172.full K N tab).Vanishes bad value :=
  r1172_ok.vanishes tab_ready (by decide +kernel)

theorem r1209_vanishes :
    (tab.r1209.full K N tab).Vanishes bad value :=
  r1209_ok.vanishes tab_ready (by decide +kernel)

theorem r1210_vanishes :
    (tab.r1210.full K N tab).Vanishes bad value :=
  r1210_ok.vanishes tab_ready (by decide +kernel)

theorem r1216_vanishes :
    (tab.r1216.full K N tab).Vanishes bad value :=
  r1216_ok.vanishes tab_ready (by decide +kernel)

theorem r1218_vanishes :
    (tab.r1218.full K N tab).Vanishes bad value :=
  r1218_ok.vanishes tab_ready (by decide +kernel)

theorem r1223_vanishes :
    (tab.r1223.full K N tab).Vanishes bad value :=
  r1223_ok.vanishes tab_ready (by decide +kernel)

theorem r1225_vanishes :
    (tab.r1225.full K N tab).Vanishes bad value :=
  r1225_ok.vanishes tab_ready (by decide +kernel)

theorem r1236_vanishes :
    (tab.r1236.full K N tab).Vanishes bad value :=
  r1236_ok.vanishes tab_ready (by decide +kernel)

theorem r1265_vanishes :
    (tab.r1265.full K N tab).Vanishes bad value :=
  r1265_ok.vanishes tab_ready (by decide +kernel)

theorem r1315_vanishes :
    (tab.r1315.full K N tab).Vanishes bad value :=
  r1315_ok.vanishes tab_ready (by decide +kernel)

theorem r1352_vanishes :
    (tab.r1352.full K N tab).Vanishes bad value :=
  r1352_ok.vanishes tab_ready (by decide +kernel)

theorem r1421_vanishes :
    (tab.r1421.full K N tab).Vanishes bad value :=
  r1421_ok.vanishes tab_ready (by decide +kernel)

theorem r1423_vanishes :
    (tab.r1423.full K N tab).Vanishes bad value :=
  r1423_ok.vanishes tab_ready (by decide +kernel)

theorem r1433_vanishes :
    (tab.r1433.full K N tab).Vanishes bad value :=
  r1433_ok.vanishes tab_ready (by decide +kernel)

theorem r1437_vanishes :
    (tab.r1437.full K N tab).Vanishes bad value :=
  r1437_ok.vanishes tab_ready (by decide +kernel)

theorem r1439_vanishes :
    (tab.r1439.full K N tab).Vanishes bad value :=
  r1439_ok.vanishes tab_ready (by decide +kernel)

theorem r1471_vanishes :
    (tab.r1471.full K N tab).Vanishes bad value :=
  r1471_ok.vanishes tab_ready (by decide +kernel)

theorem r1473_vanishes :
    (tab.r1473.full K N tab).Vanishes bad value :=
  r1473_ok.vanishes tab_ready (by decide +kernel)

theorem r1479_vanishes :
    (tab.r1479.full K N tab).Vanishes bad value :=
  r1479_ok.vanishes tab_ready (by decide +kernel)

theorem r1480_vanishes :
    (tab.r1480.full K N tab).Vanishes bad value :=
  r1480_ok.vanishes tab_ready (by decide +kernel)

theorem r1497_vanishes :
    (tab.r1497.full K N tab).Vanishes bad value :=
  r1497_ok.vanishes tab_ready (by decide +kernel)

theorem r1498_vanishes :
    (tab.r1498.full K N tab).Vanishes bad value :=
  r1498_ok.vanishes tab_ready (by decide +kernel)

theorem r1499_vanishes :
    (tab.r1499.full K N tab).Vanishes bad value :=
  r1499_ok.vanishes tab_ready (by decide +kernel)

theorem r1529_vanishes :
    (tab.r1529.full K N tab).Vanishes bad value :=
  r1529_ok.vanishes tab_ready (by decide +kernel)

theorem r1577_vanishes :
    (tab.r1577.full K N tab).Vanishes bad value :=
  r1577_ok.vanishes tab_ready (by decide +kernel)

theorem r1697_vanishes :
    (tab.r1697.full K N tab).Vanishes bad value :=
  r1697_ok.vanishes tab_ready (by decide +kernel)

theorem r1705_vanishes :
    (tab.r1705.full K N tab).Vanishes bad value :=
  r1705_ok.vanishes tab_ready (by decide +kernel)

theorem r1717_vanishes :
    (tab.r1717.full K N tab).Vanishes bad value :=
  r1717_ok.vanishes tab_ready (by decide +kernel)

theorem r1719_vanishes :
    (tab.r1719.full K N tab).Vanishes bad value :=
  r1719_ok.vanishes tab_ready (by decide +kernel)

theorem r1734_vanishes :
    (tab.r1734.full K N tab).Vanishes bad value :=
  r1734_ok.vanishes tab_ready (by decide +kernel)

theorem r1759_vanishes :
    (tab.r1759.full K N tab).Vanishes bad value :=
  r1759_ok.vanishes tab_ready (by decide +kernel)

theorem r1767_vanishes :
    (tab.r1767.full K N tab).Vanishes bad value :=
  r1767_ok.vanishes tab_ready (by decide +kernel)

theorem r1776_vanishes :
    (tab.r1776.full K N tab).Vanishes bad value :=
  r1776_ok.vanishes tab_ready (by decide +kernel)

theorem r1806_vanishes :
    (tab.r1806.full K N tab).Vanishes bad value :=
  r1806_ok.vanishes tab_ready (by decide +kernel)

theorem r1819_vanishes :
    (tab.r1819.full K N tab).Vanishes bad value :=
  r1819_ok.vanishes tab_ready (by decide +kernel)

theorem r1829_vanishes :
    (tab.r1829.full K N tab).Vanishes bad value :=
  r1829_ok.vanishes tab_ready (by decide +kernel)

theorem r1835_vanishes :
    (tab.r1835.full K N tab).Vanishes bad value :=
  r1835_ok.vanishes tab_ready (by decide +kernel)

theorem r1845_vanishes :
    (tab.r1845.full K N tab).Vanishes bad value :=
  r1845_ok.vanishes tab_ready (by decide +kernel)

theorem r1877_vanishes :
    (tab.r1877.full K N tab).Vanishes bad value :=
  r1877_ok.vanishes tab_ready (by decide +kernel)

theorem r1924_vanishes :
    (tab.r1924.full K N tab).Vanishes bad value :=
  r1924_ok.vanishes tab_ready (by decide +kernel)

theorem r1936_vanishes :
    (tab.r1936.full K N tab).Vanishes bad value :=
  r1936_ok.vanishes tab_ready (by decide +kernel)

theorem r1938_vanishes :
    (tab.r1938.full K N tab).Vanishes bad value :=
  r1938_ok.vanishes tab_ready (by decide +kernel)

theorem r1943_vanishes :
    (tab.r1943.full K N tab).Vanishes bad value :=
  r1943_ok.vanishes tab_ready (by decide +kernel)

theorem r1945_vanishes :
    (tab.r1945.full K N tab).Vanishes bad value :=
  r1945_ok.vanishes tab_ready (by decide +kernel)

theorem r1946_vanishes :
    (tab.r1946.full K N tab).Vanishes bad value :=
  r1946_ok.vanishes tab_ready (by decide +kernel)

theorem r1947_vanishes :
    (tab.r1947.full K N tab).Vanishes bad value :=
  r1947_ok.vanishes tab_ready (by decide +kernel)

theorem r1949_vanishes :
    (tab.r1949.full K N tab).Vanishes bad value :=
  r1949_ok.vanishes tab_ready (by decide +kernel)

theorem r1952_vanishes :
    (tab.r1952.full K N tab).Vanishes bad value :=
  r1952_ok.vanishes tab_ready (by decide +kernel)

theorem r1956_vanishes :
    (tab.r1956.full K N tab).Vanishes bad value :=
  r1956_ok.vanishes tab_ready (by decide +kernel)

theorem r1966_vanishes :
    (tab.r1966.full K N tab).Vanishes bad value :=
  r1966_ok.vanishes tab_ready (by decide +kernel)

theorem r1969_vanishes :
    (tab.r1969.full K N tab).Vanishes bad value :=
  r1969_ok.vanishes tab_ready (by decide +kernel)

theorem r1970_vanishes :
    (tab.r1970.full K N tab).Vanishes bad value :=
  r1970_ok.vanishes tab_ready (by decide +kernel)

theorem r1971_vanishes :
    (tab.r1971.full K N tab).Vanishes bad value :=
  r1971_ok.vanishes tab_ready (by decide +kernel)

theorem r1972_vanishes :
    (tab.r1972.full K N tab).Vanishes bad value :=
  r1972_ok.vanishes tab_ready (by decide +kernel)

theorem r1973_vanishes :
    (tab.r1973.full K N tab).Vanishes bad value :=
  r1973_ok.vanishes tab_ready (by decide +kernel)

theorem r1974_vanishes :
    (tab.r1974.full K N tab).Vanishes bad value :=
  r1974_ok.vanishes tab_ready (by decide +kernel)

theorem r1976_vanishes :
    (tab.r1976.full K N tab).Vanishes bad value :=
  r1976_ok.vanishes tab_ready (by decide +kernel)

theorem r1977_vanishes :
    (tab.r1977.full K N tab).Vanishes bad value :=
  r1977_ok.vanishes tab_ready (by decide +kernel)

theorem r1978_vanishes :
    (tab.r1978.full K N tab).Vanishes bad value :=
  r1978_ok.vanishes tab_ready (by decide +kernel)

theorem r1983_vanishes :
    (tab.r1983.full K N tab).Vanishes bad value :=
  r1983_ok.vanishes tab_ready (by decide +kernel)

theorem r1985_vanishes :
    (tab.r1985.full K N tab).Vanishes bad value :=
  r1985_ok.vanishes tab_ready (by decide +kernel)

theorem r1986_vanishes :
    (tab.r1986.full K N tab).Vanishes bad value :=
  r1986_ok.vanishes tab_ready (by decide +kernel)

theorem r1987_vanishes :
    (tab.r1987.full K N tab).Vanishes bad value :=
  r1987_ok.vanishes tab_ready (by decide +kernel)

theorem r1990_vanishes :
    (tab.r1990.full K N tab).Vanishes bad value :=
  r1990_ok.vanishes tab_ready (by decide +kernel)

theorem r1992_vanishes :
    (tab.r1992.full K N tab).Vanishes bad value :=
  r1992_ok.vanishes tab_ready (by decide +kernel)

theorem r1993_vanishes :
    (tab.r1993.full K N tab).Vanishes bad value :=
  r1993_ok.vanishes tab_ready (by decide +kernel)

theorem r1994_vanishes :
    (tab.r1994.full K N tab).Vanishes bad value :=
  r1994_ok.vanishes tab_ready (by decide +kernel)

theorem r1995_vanishes :
    (tab.r1995.full K N tab).Vanishes bad value :=
  r1995_ok.vanishes tab_ready (by decide +kernel)

theorem r1996_vanishes :
    (tab.r1996.full K N tab).Vanishes bad value :=
  r1996_ok.vanishes tab_ready (by decide +kernel)

theorem r1997_vanishes :
    (tab.r1997.full K N tab).Vanishes bad value :=
  r1997_ok.vanishes tab_ready (by decide +kernel)

theorem r1998_vanishes :
    (tab.r1998.full K N tab).Vanishes bad value :=
  r1998_ok.vanishes tab_ready (by decide +kernel)

theorem r2191_vanishes :
    (tab.r2191.full K N tab).Vanishes bad value :=
  r2191_ok.vanishes tab_ready (by decide +kernel)

theorem r2358_vanishes :
    (tab.r2358.full K N tab).Vanishes bad value :=
  r2358_ok.vanishes tab_ready (by decide +kernel)

theorem r2371_vanishes :
    (tab.r2371.full K N tab).Vanishes bad value :=
  r2371_ok.vanishes tab_ready (by decide +kernel)

theorem r2426_vanishes :
    (tab.r2426.full K N tab).Vanishes bad value :=
  r2426_ok.vanishes tab_ready (by decide +kernel)

theorem r2427_vanishes :
    (tab.r2427.full K N tab).Vanishes bad value :=
  r2427_ok.vanishes tab_ready (by decide +kernel)

theorem r2428_vanishes :
    (tab.r2428.full K N tab).Vanishes bad value :=
  r2428_ok.vanishes tab_ready (by decide +kernel)

theorem r2430_vanishes :
    (tab.r2430.full K N tab).Vanishes bad value :=
  r2430_ok.vanishes tab_ready (by decide +kernel)

theorem r2465_vanishes :
    (tab.r2465.full K N tab).Vanishes bad value :=
  r2465_ok.vanishes tab_ready (by decide +kernel)

theorem r2470_vanishes :
    (tab.r2470.full K N tab).Vanishes bad value :=
  r2470_ok.vanishes tab_ready (by decide +kernel)

theorem r2487_vanishes :
    (tab.r2487.full K N tab).Vanishes bad value :=
  r2487_ok.vanishes tab_ready (by decide +kernel)

theorem r2488_vanishes :
    (tab.r2488.full K N tab).Vanishes bad value :=
  r2488_ok.vanishes tab_ready (by decide +kernel)

theorem r2495_vanishes :
    (tab.r2495.full K N tab).Vanishes bad value :=
  r2495_ok.vanishes tab_ready (by decide +kernel)

theorem r2508_vanishes :
    (tab.r2508.full K N tab).Vanishes bad value :=
  r2508_ok.vanishes tab_ready (by decide +kernel)

theorem r2512_vanishes :
    (tab.r2512.full K N tab).Vanishes bad value :=
  r2512_ok.vanishes tab_ready (by decide +kernel)

theorem r2523_vanishes :
    (tab.r2523.full K N tab).Vanishes bad value :=
  r2523_ok.vanishes tab_ready (by decide +kernel)

theorem r2550_vanishes :
    (tab.r2550.full K N tab).Vanishes bad value :=
  r2550_ok.vanishes tab_ready (by decide +kernel)

theorem r2556_vanishes :
    (tab.r2556.full K N tab).Vanishes bad value :=
  r2556_ok.vanishes tab_ready (by decide +kernel)

theorem r2577_vanishes :
    (tab.r2577.full K N tab).Vanishes bad value :=
  r2577_ok.vanishes tab_ready (by decide +kernel)

theorem r2581_vanishes :
    (tab.r2581.full K N tab).Vanishes bad value :=
  r2581_ok.vanishes tab_ready (by decide +kernel)

theorem r2614_vanishes :
    (tab.r2614.full K N tab).Vanishes bad value :=
  r2614_ok.vanishes tab_ready (by decide +kernel)

theorem r2625_vanishes :
    (tab.r2625.full K N tab).Vanishes bad value :=
  r2625_ok.vanishes tab_ready (by decide +kernel)

theorem r2635_vanishes :
    (tab.r2635.full K N tab).Vanishes bad value :=
  r2635_ok.vanishes tab_ready (by decide +kernel)

theorem r2640_vanishes :
    (tab.r2640.full K N tab).Vanishes bad value :=
  r2640_ok.vanishes tab_ready (by decide +kernel)

theorem r2642_vanishes :
    (tab.r2642.full K N tab).Vanishes bad value :=
  r2642_ok.vanishes tab_ready (by decide +kernel)

theorem r2646_vanishes :
    (tab.r2646.full K N tab).Vanishes bad value :=
  r2646_ok.vanishes tab_ready (by decide +kernel)

theorem r2670_vanishes :
    (tab.r2670.full K N tab).Vanishes bad value :=
  r2670_ok.vanishes tab_ready (by decide +kernel)

theorem r2738_vanishes :
    (tab.r2738.full K N tab).Vanishes bad value :=
  r2738_ok.vanishes tab_ready (by decide +kernel)

theorem r2739_vanishes :
    (tab.r2739.full K N tab).Vanishes bad value :=
  r2739_ok.vanishes tab_ready (by decide +kernel)

theorem r2740_vanishes :
    (tab.r2740.full K N tab).Vanishes bad value :=
  r2740_ok.vanishes tab_ready (by decide +kernel)

theorem r2746_vanishes :
    (tab.r2746.full K N tab).Vanishes bad value :=
  r2746_ok.vanishes tab_ready (by decide +kernel)

theorem r2762_vanishes :
    (tab.r2762.full K N tab).Vanishes bad value :=
  r2762_ok.vanishes tab_ready (by decide +kernel)

theorem r2878_vanishes :
    (tab.r2878.full K N tab).Vanishes bad value :=
  r2878_ok.vanishes tab_ready (by decide +kernel)

theorem r2909_vanishes :
    (tab.r2909.full K N tab).Vanishes bad value :=
  r2909_ok.vanishes tab_ready (by decide +kernel)

theorem r2935_vanishes :
    (tab.r2935.full K N tab).Vanishes bad value :=
  r2935_ok.vanishes tab_ready (by decide +kernel)

theorem r2944_vanishes :
    (tab.r2944.full K N tab).Vanishes bad value :=
  r2944_ok.vanishes tab_ready (by decide +kernel)

theorem r2947_vanishes :
    (tab.r2947.full K N tab).Vanishes bad value :=
  r2947_ok.vanishes tab_ready (by decide +kernel)

theorem r2949_vanishes :
    (tab.r2949.full K N tab).Vanishes bad value :=
  r2949_ok.vanishes tab_ready (by decide +kernel)

theorem r2951_vanishes :
    (tab.r2951.full K N tab).Vanishes bad value :=
  r2951_ok.vanishes tab_ready (by decide +kernel)

theorem r2953_vanishes :
    (tab.r2953.full K N tab).Vanishes bad value :=
  r2953_ok.vanishes tab_ready (by decide +kernel)

theorem r2955_vanishes :
    (tab.r2955.full K N tab).Vanishes bad value :=
  r2955_ok.vanishes tab_ready (by decide +kernel)

theorem r2956_vanishes :
    (tab.r2956.full K N tab).Vanishes bad value :=
  r2956_ok.vanishes tab_ready (by decide +kernel)

theorem r2965_vanishes :
    (tab.r2965.full K N tab).Vanishes bad value :=
  r2965_ok.vanishes tab_ready (by decide +kernel)

theorem r2967_vanishes :
    (tab.r2967.full K N tab).Vanishes bad value :=
  r2967_ok.vanishes tab_ready (by decide +kernel)

theorem r2968_vanishes :
    (tab.r2968.full K N tab).Vanishes bad value :=
  r2968_ok.vanishes tab_ready (by decide +kernel)

theorem r2969_vanishes :
    (tab.r2969.full K N tab).Vanishes bad value :=
  r2969_ok.vanishes tab_ready (by decide +kernel)

theorem r2984_vanishes :
    (tab.r2984.full K N tab).Vanishes bad value :=
  r2984_ok.vanishes tab_ready (by decide +kernel)

theorem r2986_vanishes :
    (tab.r2986.full K N tab).Vanishes bad value :=
  r2986_ok.vanishes tab_ready (by decide +kernel)

theorem r2990_vanishes :
    (tab.r2990.full K N tab).Vanishes bad value :=
  r2990_ok.vanishes tab_ready (by decide +kernel)

theorem r2992_vanishes :
    (tab.r2992.full K N tab).Vanishes bad value :=
  r2992_ok.vanishes tab_ready (by decide +kernel)

theorem r2997_vanishes :
    (tab.r2997.full K N tab).Vanishes bad value :=
  r2997_ok.vanishes tab_ready (by decide +kernel)

theorem r2998_vanishes :
    (tab.r2998.full K N tab).Vanishes bad value :=
  r2998_ok.vanishes tab_ready (by decide +kernel)

theorem r2999_vanishes :
    (tab.r2999.full K N tab).Vanishes bad value :=
  r2999_ok.vanishes tab_ready (by decide +kernel)

theorem r3003_vanishes :
    (tab.r3003.full K N tab).Vanishes bad value :=
  r3003_ok.vanishes tab_ready (by decide +kernel)

theorem r3004_vanishes :
    (tab.r3004.full K N tab).Vanishes bad value :=
  r3004_ok.vanishes tab_ready (by decide +kernel)

theorem r3005_vanishes :
    (tab.r3005.full K N tab).Vanishes bad value :=
  r3005_ok.vanishes tab_ready (by decide +kernel)

theorem r3054_vanishes :
    (tab.r3054.full K N tab).Vanishes bad value :=
  r3054_ok.vanishes tab_ready (by decide +kernel)

theorem r3069_vanishes :
    (tab.r3069.full K N tab).Vanishes bad value :=
  r3069_ok.vanishes tab_ready (by decide +kernel)

theorem r3073_vanishes :
    (tab.r3073.full K N tab).Vanishes bad value :=
  r3073_ok.vanishes tab_ready (by decide +kernel)

theorem r3097_vanishes :
    (tab.r3097.full K N tab).Vanishes bad value :=
  r3097_ok.vanishes tab_ready (by decide +kernel)

theorem r3099_vanishes :
    (tab.r3099.full K N tab).Vanishes bad value :=
  r3099_ok.vanishes tab_ready (by decide +kernel)

theorem r3110_vanishes :
    (tab.r3110.full K N tab).Vanishes bad value :=
  r3110_ok.vanishes tab_ready (by decide +kernel)

theorem r3112_vanishes :
    (tab.r3112.full K N tab).Vanishes bad value :=
  r3112_ok.vanishes tab_ready (by decide +kernel)

theorem r3125_vanishes :
    (tab.r3125.full K N tab).Vanishes bad value :=
  r3125_ok.vanishes tab_ready (by decide +kernel)

theorem r3132_vanishes :
    (tab.r3132.full K N tab).Vanishes bad value :=
  r3132_ok.vanishes tab_ready (by decide +kernel)

theorem r3157_vanishes :
    (tab.r3157.full K N tab).Vanishes bad value :=
  r3157_ok.vanishes tab_ready (by decide +kernel)

theorem r3162_vanishes :
    (tab.r3162.full K N tab).Vanishes bad value :=
  r3162_ok.vanishes tab_ready (by decide +kernel)

theorem r3164_vanishes :
    (tab.r3164.full K N tab).Vanishes bad value :=
  r3164_ok.vanishes tab_ready (by decide +kernel)

theorem r3165_vanishes :
    (tab.r3165.full K N tab).Vanishes bad value :=
  r3165_ok.vanishes tab_ready (by decide +kernel)

theorem r3172_vanishes :
    (tab.r3172.full K N tab).Vanishes bad value :=
  r3172_ok.vanishes tab_ready (by decide +kernel)

theorem r3191_vanishes :
    (tab.r3191.full K N tab).Vanishes bad value :=
  r3191_ok.vanishes tab_ready (by decide +kernel)

theorem r3194_vanishes :
    (tab.r3194.full K N tab).Vanishes bad value :=
  r3194_ok.vanishes tab_ready (by decide +kernel)

theorem r3195_vanishes :
    (tab.r3195.full K N tab).Vanishes bad value :=
  r3195_ok.vanishes tab_ready (by decide +kernel)

theorem r3196_vanishes :
    (tab.r3196.full K N tab).Vanishes bad value :=
  r3196_ok.vanishes tab_ready (by decide +kernel)

theorem r3197_vanishes :
    (tab.r3197.full K N tab).Vanishes bad value :=
  r3197_ok.vanishes tab_ready (by decide +kernel)

theorem r3201_vanishes :
    (tab.r3201.full K N tab).Vanishes bad value :=
  r3201_ok.vanishes tab_ready (by decide +kernel)

theorem r3202_vanishes :
    (tab.r3202.full K N tab).Vanishes bad value :=
  r3202_ok.vanishes tab_ready (by decide +kernel)

theorem r3205_vanishes :
    (tab.r3205.full K N tab).Vanishes bad value :=
  r3205_ok.vanishes tab_ready (by decide +kernel)

theorem r3224_vanishes :
    (tab.r3224.full K N tab).Vanishes bad value :=
  r3224_ok.vanishes tab_ready (by decide +kernel)

theorem r3225_vanishes :
    (tab.r3225.full K N tab).Vanishes bad value :=
  r3225_ok.vanishes tab_ready (by decide +kernel)

theorem r3231_vanishes :
    (tab.r3231.full K N tab).Vanishes bad value :=
  r3231_ok.vanishes tab_ready (by decide +kernel)

theorem r3238_vanishes :
    (tab.r3238.full K N tab).Vanishes bad value :=
  r3238_ok.vanishes tab_ready (by decide +kernel)

theorem r3251_vanishes :
    (tab.r3251.full K N tab).Vanishes bad value :=
  r3251_ok.vanishes tab_ready (by decide +kernel)

theorem r3252_vanishes :
    (tab.r3252.full K N tab).Vanishes bad value :=
  r3252_ok.vanishes tab_ready (by decide +kernel)

theorem r3265_vanishes :
    (tab.r3265.full K N tab).Vanishes bad value :=
  r3265_ok.vanishes tab_ready (by decide +kernel)

theorem r3277_vanishes :
    (tab.r3277.full K N tab).Vanishes bad value :=
  r3277_ok.vanishes tab_ready (by decide +kernel)

theorem r3300_vanishes :
    (tab.r3300.full K N tab).Vanishes bad value :=
  r3300_ok.vanishes tab_ready (by decide +kernel)

theorem r3321_vanishes :
    (tab.r3321.full K N tab).Vanishes bad value :=
  r3321_ok.vanishes tab_ready (by decide +kernel)

theorem r3324_vanishes :
    (tab.r3324.full K N tab).Vanishes bad value :=
  r3324_ok.vanishes tab_ready (by decide +kernel)

theorem r3328_vanishes :
    (tab.r3328.full K N tab).Vanishes bad value :=
  r3328_ok.vanishes tab_ready (by decide +kernel)

theorem r3331_vanishes :
    (tab.r3331.full K N tab).Vanishes bad value :=
  r3331_ok.vanishes tab_ready (by decide +kernel)

theorem r3332_vanishes :
    (tab.r3332.full K N tab).Vanishes bad value :=
  r3332_ok.vanishes tab_ready (by decide +kernel)

theorem r3353_vanishes :
    (tab.r3353.full K N tab).Vanishes bad value :=
  r3353_ok.vanishes tab_ready (by decide +kernel)

theorem r3387_vanishes :
    (tab.r3387.full K N tab).Vanishes bad value :=
  r3387_ok.vanishes tab_ready (by decide +kernel)

theorem r3404_vanishes :
    (tab.r3404.full K N tab).Vanishes bad value :=
  r3404_ok.vanishes tab_ready (by decide +kernel)

theorem r3407_vanishes :
    (tab.r3407.full K N tab).Vanishes bad value :=
  r3407_ok.vanishes tab_ready (by decide +kernel)

theorem r3411_vanishes :
    (tab.r3411.full K N tab).Vanishes bad value :=
  r3411_ok.vanishes tab_ready (by decide +kernel)

theorem r3413_vanishes :
    (tab.r3413.full K N tab).Vanishes bad value :=
  r3413_ok.vanishes tab_ready (by decide +kernel)

theorem r3415_vanishes :
    (tab.r3415.full K N tab).Vanishes bad value :=
  r3415_ok.vanishes tab_ready (by decide +kernel)

theorem r3416_vanishes :
    (tab.r3416.full K N tab).Vanishes bad value :=
  r3416_ok.vanishes tab_ready (by decide +kernel)

theorem r3417_vanishes :
    (tab.r3417.full K N tab).Vanishes bad value :=
  r3417_ok.vanishes tab_ready (by decide +kernel)

theorem r3418_vanishes :
    (tab.r3418.full K N tab).Vanishes bad value :=
  r3418_ok.vanishes tab_ready (by decide +kernel)

theorem r3420_vanishes :
    (tab.r3420.full K N tab).Vanishes bad value :=
  r3420_ok.vanishes tab_ready (by decide +kernel)

theorem r3421_vanishes :
    (tab.r3421.full K N tab).Vanishes bad value :=
  r3421_ok.vanishes tab_ready (by decide +kernel)

theorem r3422_vanishes :
    (tab.r3422.full K N tab).Vanishes bad value :=
  r3422_ok.vanishes tab_ready (by decide +kernel)

theorem r3423_vanishes :
    (tab.r3423.full K N tab).Vanishes bad value :=
  r3423_ok.vanishes tab_ready (by decide +kernel)

theorem r3473_vanishes :
    (tab.r3473.full K N tab).Vanishes bad value :=
  r3473_ok.vanishes tab_ready (by decide +kernel)

theorem r3527_vanishes :
    (tab.r3527.full K N tab).Vanishes bad value :=
  r3527_ok.vanishes tab_ready (by decide +kernel)

theorem r3607_vanishes :
    (tab.r3607.full K N tab).Vanishes bad value :=
  r3607_ok.vanishes tab_ready (by decide +kernel)

theorem r3617_vanishes :
    (tab.r3617.full K N tab).Vanishes bad value :=
  r3617_ok.vanishes tab_ready (by decide +kernel)

theorem r3618_vanishes :
    (tab.r3618.full K N tab).Vanishes bad value :=
  r3618_ok.vanishes tab_ready (by decide +kernel)

theorem r3619_vanishes :
    (tab.r3619.full K N tab).Vanishes bad value :=
  r3619_ok.vanishes tab_ready (by decide +kernel)

theorem r3634_vanishes :
    (tab.r3634.full K N tab).Vanishes bad value :=
  r3634_ok.vanishes tab_ready (by decide +kernel)

theorem r3637_vanishes :
    (tab.r3637.full K N tab).Vanishes bad value :=
  r3637_ok.vanishes tab_ready (by decide +kernel)

theorem r3638_vanishes :
    (tab.r3638.full K N tab).Vanishes bad value :=
  r3638_ok.vanishes tab_ready (by decide +kernel)

theorem r3639_vanishes :
    (tab.r3639.full K N tab).Vanishes bad value :=
  r3639_ok.vanishes tab_ready (by decide +kernel)

theorem r3640_vanishes :
    (tab.r3640.full K N tab).Vanishes bad value :=
  r3640_ok.vanishes tab_ready (by decide +kernel)

theorem r3641_vanishes :
    (tab.r3641.full K N tab).Vanishes bad value :=
  r3641_ok.vanishes tab_ready (by decide +kernel)

theorem r3642_vanishes :
    (tab.r3642.full K N tab).Vanishes bad value :=
  r3642_ok.vanishes tab_ready (by decide +kernel)

theorem r3643_vanishes :
    (tab.r3643.full K N tab).Vanishes bad value :=
  r3643_ok.vanishes tab_ready (by decide +kernel)

theorem r3644_vanishes :
    (tab.r3644.full K N tab).Vanishes bad value :=
  r3644_ok.vanishes tab_ready (by decide +kernel)

theorem r3645_vanishes :
    (tab.r3645.full K N tab).Vanishes bad value :=
  r3645_ok.vanishes tab_ready (by decide +kernel)

theorem r3647_vanishes :
    (tab.r3647.full K N tab).Vanishes bad value :=
  r3647_ok.vanishes tab_ready (by decide +kernel)

theorem r3648_vanishes :
    (tab.r3648.full K N tab).Vanishes bad value :=
  r3648_ok.vanishes tab_ready (by decide +kernel)

theorem r3649_vanishes :
    (tab.r3649.full K N tab).Vanishes bad value :=
  r3649_ok.vanishes tab_ready (by decide +kernel)

theorem r3653_vanishes :
    (tab.r3653.full K N tab).Vanishes bad value :=
  r3653_ok.vanishes tab_ready (by decide +kernel)

theorem r3657_vanishes :
    (tab.r3657.full K N tab).Vanishes bad value :=
  r3657_ok.vanishes tab_ready (by decide +kernel)

theorem r3667_vanishes :
    (tab.r3667.full K N tab).Vanishes bad value :=
  r3667_ok.vanishes tab_ready (by decide +kernel)

theorem r3668_vanishes :
    (tab.r3668.full K N tab).Vanishes bad value :=
  r3668_ok.vanishes tab_ready (by decide +kernel)

theorem r3669_vanishes :
    (tab.r3669.full K N tab).Vanishes bad value :=
  r3669_ok.vanishes tab_ready (by decide +kernel)

theorem r3671_vanishes :
    (tab.r3671.full K N tab).Vanishes bad value :=
  r3671_ok.vanishes tab_ready (by decide +kernel)

theorem r3673_vanishes :
    (tab.r3673.full K N tab).Vanishes bad value :=
  r3673_ok.vanishes tab_ready (by decide +kernel)

theorem r3674_vanishes :
    (tab.r3674.full K N tab).Vanishes bad value :=
  r3674_ok.vanishes tab_ready (by decide +kernel)

theorem r3676_vanishes :
    (tab.r3676.full K N tab).Vanishes bad value :=
  r3676_ok.vanishes tab_ready (by decide +kernel)

theorem r3682_vanishes :
    (tab.r3682.full K N tab).Vanishes bad value :=
  r3682_ok.vanishes tab_ready (by decide +kernel)

theorem r3685_vanishes :
    (tab.r3685.full K N tab).Vanishes bad value :=
  r3685_ok.vanishes tab_ready (by decide +kernel)

theorem r3688_vanishes :
    (tab.r3688.full K N tab).Vanishes bad value :=
  r3688_ok.vanishes tab_ready (by decide +kernel)

theorem r3689_vanishes :
    (tab.r3689.full K N tab).Vanishes bad value :=
  r3689_ok.vanishes tab_ready (by decide +kernel)

theorem r3690_vanishes :
    (tab.r3690.full K N tab).Vanishes bad value :=
  r3690_ok.vanishes tab_ready (by decide +kernel)

theorem r3693_vanishes :
    (tab.r3693.full K N tab).Vanishes bad value :=
  r3693_ok.vanishes tab_ready (by decide +kernel)

theorem r3697_vanishes :
    (tab.r3697.full K N tab).Vanishes bad value :=
  r3697_ok.vanishes tab_ready (by decide +kernel)

theorem r3698_vanishes :
    (tab.r3698.full K N tab).Vanishes bad value :=
  r3698_ok.vanishes tab_ready (by decide +kernel)

theorem r3703_vanishes :
    (tab.r3703.full K N tab).Vanishes bad value :=
  r3703_ok.vanishes tab_ready (by decide +kernel)

theorem r3704_vanishes :
    (tab.r3704.full K N tab).Vanishes bad value :=
  r3704_ok.vanishes tab_ready (by decide +kernel)

theorem r3707_vanishes :
    (tab.r3707.full K N tab).Vanishes bad value :=
  r3707_ok.vanishes tab_ready (by decide +kernel)

theorem r3734_vanishes :
    (tab.r3734.full K N tab).Vanishes bad value :=
  r3734_ok.vanishes tab_ready (by decide +kernel)

theorem r3750_vanishes :
    (tab.r3750.full K N tab).Vanishes bad value :=
  r3750_ok.vanishes tab_ready (by decide +kernel)

theorem r3751_vanishes :
    (tab.r3751.full K N tab).Vanishes bad value :=
  r3751_ok.vanishes tab_ready (by decide +kernel)

theorem r3752_vanishes :
    (tab.r3752.full K N tab).Vanishes bad value :=
  r3752_ok.vanishes tab_ready (by decide +kernel)

theorem r3757_vanishes :
    (tab.r3757.full K N tab).Vanishes bad value :=
  r3757_ok.vanishes tab_ready (by decide +kernel)

theorem r3762_vanishes :
    (tab.r3762.full K N tab).Vanishes bad value :=
  r3762_ok.vanishes tab_ready (by decide +kernel)

theorem r3763_vanishes :
    (tab.r3763.full K N tab).Vanishes bad value :=
  r3763_ok.vanishes tab_ready (by decide +kernel)

theorem r3765_vanishes :
    (tab.r3765.full K N tab).Vanishes bad value :=
  r3765_ok.vanishes tab_ready (by decide +kernel)

theorem r3793_vanishes :
    (tab.r3793.full K N tab).Vanishes bad value :=
  r3793_ok.vanishes tab_ready (by decide +kernel)

theorem r3796_vanishes :
    (tab.r3796.full K N tab).Vanishes bad value :=
  r3796_ok.vanishes tab_ready (by decide +kernel)

theorem r3800_vanishes :
    (tab.r3800.full K N tab).Vanishes bad value :=
  r3800_ok.vanishes tab_ready (by decide +kernel)

theorem r3806_vanishes :
    (tab.r3806.full K N tab).Vanishes bad value :=
  r3806_ok.vanishes tab_ready (by decide +kernel)

theorem r3810_vanishes :
    (tab.r3810.full K N tab).Vanishes bad value :=
  r3810_ok.vanishes tab_ready (by decide +kernel)

theorem r3815_vanishes :
    (tab.r3815.full K N tab).Vanishes bad value :=
  r3815_ok.vanishes tab_ready (by decide +kernel)

theorem r3824_vanishes :
    (tab.r3824.full K N tab).Vanishes bad value :=
  r3824_ok.vanishes tab_ready (by decide +kernel)

theorem r3829_vanishes :
    (tab.r3829.full K N tab).Vanishes bad value :=
  r3829_ok.vanishes tab_ready (by decide +kernel)

theorem r3831_vanishes :
    (tab.r3831.full K N tab).Vanishes bad value :=
  r3831_ok.vanishes tab_ready (by decide +kernel)

theorem r3836_vanishes :
    (tab.r3836.full K N tab).Vanishes bad value :=
  r3836_ok.vanishes tab_ready (by decide +kernel)

theorem r3837_vanishes :
    (tab.r3837.full K N tab).Vanishes bad value :=
  r3837_ok.vanishes tab_ready (by decide +kernel)

theorem r3851_vanishes :
    (tab.r3851.full K N tab).Vanishes bad value :=
  r3851_ok.vanishes tab_ready (by decide +kernel)

theorem r3866_vanishes :
    (tab.r3866.full K N tab).Vanishes bad value :=
  r3866_ok.vanishes tab_ready (by decide +kernel)

theorem r3868_vanishes :
    (tab.r3868.full K N tab).Vanishes bad value :=
  r3868_ok.vanishes tab_ready (by decide +kernel)

theorem r3905_vanishes :
    (tab.r3905.full K N tab).Vanishes bad value :=
  r3905_ok.vanishes tab_ready (by decide +kernel)

end QED.FourLoop.LoopC.NumC.System2
