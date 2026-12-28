/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Vanish5
public import QED.FourLoop.LoopB.NumB.System.SolData
public import QED.FourLoop.LoopB.RenumberText
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 5

The stored forms are those of the certificates of the file `Vanish5` in the new order of the
columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match5_0`
number_text match5_0_bits "
1208020000000000000000038040140000c0000000100000000000002000000000000800800000e00200000000000000
40008000000040000000000271d000000080000010600000000000000000000000000000000000000000000000000200
0000000000000000600000000000000000090004000000800200000000040000010000000000000000000a004d4184a0
c01200000000488000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match5_0 : List (ℕ × Form) :=
  [(15, tab.r2160.full K N tab), (19, tab.r2121.full K N tab), (22, tab.r2139.full K N tab), (57,
  tab.r2236.full K N tab), (60, tab.r2161.full K N tab), (70, tab.r2212.full K N tab), (71,
  tab.r2164.full K N tab), (77, tab.r2271.full K N tab), (79, tab.r1979.full K N tab), (82,
  tab.r2058.full K N tab), (87, tab.r2159.full K N tab), (88, tab.r2014.full K N tab), (94,
  tab.r2116.full K N tab), (96, tab.r2141.full K N tab), (98, tab.r2017.full K N tab), (99,
  tab.r2020.full K N tab), (102, tab.r1999.full K N tab), (113, tab.r2226.full K N tab), (115,
  tab.r2001.full K N tab), (192, tab.r2183.full K N tab), (218, tab.r2144.full K N tab), (257,
  tab.r2223.full K N tab), (271, tab.r2107.full K N tab), (298, tab.r2233.full K N tab), (312,
  tab.r2209.full K N tab), (315, tab.r2221.full K N tab), (389, tab.r2193.full K N tab), (390,
  tab.r2192.full K N tab), (465, tab.r1991.full K N tab), (669, tab.r2198.full K N tab), (670,
  tab.r2196.full K N tab), (676, tab.r2010.full K N tab), (703, tab.r2113.full K N tab), (732,
  tab.r2232.full K N tab), (734, tab.r1995.full K N tab), (735, tab.r1996.full K N tab), (736,
  tab.r1992.full K N tab), (740, tab.r2200.full K N tab), (741, tab.r2224.full K N tab), (742,
  tab.r2222.full K N tab), (745, tab.r2220.full K N tab), (790, tab.r2278.full K N tab), (823,
  tab.r1977.full K N tab), (838, tab.r2202.full K N tab), (897, tab.r2056.full K N tab), (909,
  tab.r2110.full K N tab), (910, tab.r2112.full K N tab), (911, tab.r2111.full K N tab), (935,
  tab.r2142.full K N tab), (947, tab.r2219.full K N tab), (997, tab.r2063.full K N tab), (1052,
  tab.r2182.full K N tab), (1086, tab.r2008.full K N tab), (1087, tab.r2007.full K N tab), (1106,
  tab.r2185.full K N tab), (1108, tab.r2009.full K N tab), (1118, tab.r1993.full K N tab), (1127,
  tab.r2204.full K N tab), (1128, tab.r2203.full K N tab), (1129, tab.r2201.full K N tab), (1201,
  tab.r2136.full K N tab), (1211, tab.r1986.full K N tab), (1217, tab.r2118.full K N tab), (1220,
  tab.r2197.full K N tab)]

theorem match5_0_ok : (Nat.beq (bitsOf match5_0) match5_0_bits &&
    matchAll (renum K solPerm) (sol.f) match5_0) = true := by
  decide +kernel

theorem match5_0_vanish : RowsVanish bad value match5_0 :=
  ⟨r2160_vanishes, r2121_vanishes, r2139_vanishes, r2236_vanishes, r2161_vanishes, r2212_vanishes,
  r2164_vanishes, r2271_vanishes, r1979_vanishes, r2058_vanishes, r2159_vanishes, r2014_vanishes,
  r2116_vanishes, r2141_vanishes, r2017_vanishes, r2020_vanishes, r1999_vanishes, r2226_vanishes,
  r2001_vanishes, r2183_vanishes, r2144_vanishes, r2223_vanishes, r2107_vanishes, r2233_vanishes,
  r2209_vanishes, r2221_vanishes, r2193_vanishes, r2192_vanishes, r1991_vanishes, r2198_vanishes,
  r2196_vanishes, r2010_vanishes, r2113_vanishes, r2232_vanishes, r1995_vanishes, r1996_vanishes,
  r1992_vanishes, r2200_vanishes, r2224_vanishes, r2222_vanishes, r2220_vanishes, r2278_vanishes,
  r1977_vanishes, r2202_vanishes, r2056_vanishes, r2110_vanishes, r2112_vanishes, r2111_vanishes,
  r2142_vanishes, r2219_vanishes, r2063_vanishes, r2182_vanishes, r2008_vanishes, r2007_vanishes,
  r2185_vanishes, r2009_vanishes, r1993_vanishes, r2204_vanishes, r2203_vanishes, r2201_vanishes,
  r2136_vanishes, r1986_vanishes, r2118_vanishes, r2197_vanishes, trivial⟩

-- the numbers of the certificates in the list `match5_1`
number_text match5_1_bits "
1810030e0006843800040400040608c00000003140000080010400000014050040100123000000000200005000001d00
0000000000040004c00180000000001a000400003c000000080040000800000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match5_1 : List (ℕ × Form) :=
  [(1267, tab.r1961.full K N tab), (1286, tab.r2090.full K N tab), (1299, tab.r2128.full K N tab),
  (1330, tab.r1981.full K N tab), (1331, tab.r2006.full K N tab), (1332, tab.r2005.full K N tab),
  (1333, tab.r2004.full K N tab), (1354, tab.r2003.full K N tab), (1369, tab.r1997.full K N tab),
  (1371, tab.r2109.full K N tab), (1372, tab.r2195.full K N tab), (1415, tab.r2179.full K N tab),
  (1416, tab.r2173.full K N tab), (1430, tab.r2134.full K N tab), (1431, tab.r2130.full K N tab),
  (1434, tab.r1988.full K N tab), (1450, tab.r2199.full K N tab), (1504, tab.r2120.full K N tab),
  (1506, tab.r2231.full K N tab), (1507, tab.r1989.full K N tab), (1508, tab.r1987.full K N tab),
  (1532, tab.r2011.full K N tab), (1534, tab.r2194.full K N tab), (1553, tab.r2174.full K N tab),
  (1592, tab.r2129.full K N tab), (1593, tab.r2230.full K N tab), (1597, tab.r2191.full K N tab),
  (1600, tab.r2190.full K N tab), (1612, tab.r1994.full K N tab), (1622, tab.r2052.full K N tab),
  (1632, tab.r2137.full K N tab), (1634, tab.r2053.full K N tab), (1642, tab.r1982.full K N tab),
  (1644, tab.r2188.full K N tab), (1674, tab.r2265.full K N tab), (1680, tab.r1975.full K N tab),
  (1695, tab.r2184.full K N tab), (1718, tab.r2055.full K N tab), (1720, tab.r2119.full K N tab),
  (1724, tab.r1980.full K N tab), (1725, tab.r2015.full K N tab), (1758, tab.r2216.full K N tab),
  (1759, tab.r2218.full K N tab), (1763, tab.r1976.full K N tab), (1769, tab.r2228.full K N tab),
  (1770, tab.r2227.full K N tab), (1778, tab.r2217.full K N tab), (1794, tab.r2238.full K N tab),
  (1802, tab.r2167.full K N tab), (1819, tab.r1990.full K N tab), (1820, tab.r2108.full K N tab),
  (1821, tab.r1983.full K N tab), (1826, tab.r2074.full K N tab), (1831, tab.r2106.full K N tab),
  (1833, tab.r2102.full K N tab), (1834, tab.r2096.full K N tab), (1849, tab.r2091.full K N tab),
  (1850, tab.r2104.full K N tab), (1851, tab.r2100.full K N tab), (1856, tab.r2051.full K N tab),
  (1857, tab.r2049.full K N tab), (1868, tab.r2045.full K N tab), (1875, tab.r2181.full K N tab),
  (1876, tab.r2050.full K N tab)]

theorem match5_1_ok : (Nat.beq (bitsOf match5_1) match5_1_bits &&
    matchAll (renum K solPerm) (sol.f) match5_1) = true := by
  decide +kernel

theorem match5_1_vanish : RowsVanish bad value match5_1 :=
  ⟨r1961_vanishes, r2090_vanishes, r2128_vanishes, r1981_vanishes, r2006_vanishes, r2005_vanishes,
  r2004_vanishes, r2003_vanishes, r1997_vanishes, r2109_vanishes, r2195_vanishes, r2179_vanishes,
  r2173_vanishes, r2134_vanishes, r2130_vanishes, r1988_vanishes, r2199_vanishes, r2120_vanishes,
  r2231_vanishes, r1989_vanishes, r1987_vanishes, r2011_vanishes, r2194_vanishes, r2174_vanishes,
  r2129_vanishes, r2230_vanishes, r2191_vanishes, r2190_vanishes, r1994_vanishes, r2052_vanishes,
  r2137_vanishes, r2053_vanishes, r1982_vanishes, r2188_vanishes, r2265_vanishes, r1975_vanishes,
  r2184_vanishes, r2055_vanishes, r2119_vanishes, r1980_vanishes, r2015_vanishes, r2216_vanishes,
  r2218_vanishes, r1976_vanishes, r2228_vanishes, r2227_vanishes, r2217_vanishes, r2238_vanishes,
  r2167_vanishes, r1990_vanishes, r2108_vanishes, r1983_vanishes, r2074_vanishes, r2106_vanishes,
  r2102_vanishes, r2096_vanishes, r2091_vanishes, r2104_vanishes, r2100_vanishes, r2051_vanishes,
  r2049_vanishes, r2045_vanishes, r2181_vanishes, r2050_vanishes, trivial⟩

-- the numbers of the certificates in the list `match5_2`
number_text match5_2_bits "
40c4000082080c0830200000000050008e16000040118000000130c010e000018004034c100a001cc1000d0020006200
1c3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match5_2 : List (ℕ × Form) :=
  [(1908, tab.r2041.full K N tab), (1909, tab.r2040.full K N tab), (1914, tab.r2127.full K N tab),
  (1915, tab.r2126.full K N tab), (1916, tab.r2123.full K N tab), (1929, tab.r2054.full K N tab),
  (1933, tab.r2043.full K N tab), (1934, tab.r2189.full K N tab), (1949, tab.r2048.full K N tab),
  (1960, tab.r2047.full K N tab), (1962, tab.r2276.full K N tab), (1963, tab.r2031.full K N tab),
  (1976, tab.r2105.full K N tab), (1982, tab.r2039.full K N tab), (1983, tab.r2094.full K N tab),
  (1986, tab.r2098.full K N tab), (1987, tab.r2089.full K N tab), (1988, tab.r2097.full K N tab),
  (2001, tab.r2087.full K N tab), (2003, tab.r2180.full K N tab), (2012, tab.r2082.full K N tab),
  (2018, tab.r2084.full K N tab), (2019, tab.r2057.full K N tab), (2022, tab.r2099.full K N tab),
  (2024, tab.r2095.full K N tab), (2025, tab.r2083.full K N tab), (2034, tab.r2088.full K N tab),
  (2047, tab.r2275.full K N tab), (2048, tab.r2032.full K N tab), (2069, tab.r2046.full K N tab),
  (2070, tab.r2044.full K N tab), (2071, tab.r2242.full K N tab), (2076, tab.r2186.full K N tab),
  (2086, tab.r2267.full K N tab), (2087, tab.r2070.full K N tab), (2092, tab.r2029.full K N tab),
  (2093, tab.r2085.full K N tab), (2096, tab.r2035.full K N tab), (2127, tab.r2028.full K N tab),
  (2128, tab.r2024.full K N tab), (2132, tab.r2124.full K N tab), (2142, tab.r2244.full K N tab),
  (2161, tab.r2022.full K N tab), (2162, tab.r2018.full K N tab), (2164, tab.r1984.full K N tab),
  (2169, tab.r2019.full K N tab), (2170, tab.r2021.full K N tab), (2171, tab.r2037.full K N tab),
  (2175, tab.r2266.full K N tab), (2188, tab.r2117.full K N tab), (2190, tab.r2258.full K N tab),
  (2229, tab.r1985.full K N tab), (2236, tab.r2038.full K N tab), (2237, tab.r2036.full K N tab),
  (2243, tab.r2027.full K N tab), (2250, tab.r1974.full K N tab), (2251, tab.r1973.full K N tab),
  (2259, tab.r2175.full K N tab), (2265, tab.r2030.full K N tab), (2271, tab.r2034.full K N tab),
  (2290, tab.r2277.full K N tab), (2294, tab.r2114.full K N tab), (2295, tab.r2272.full K N tab),
  (2302, tab.r2262.full K N tab)]

theorem match5_2_ok : (Nat.beq (bitsOf match5_2) match5_2_bits &&
    matchAll (renum K solPerm) (sol.f) match5_2) = true := by
  decide +kernel

theorem match5_2_vanish : RowsVanish bad value match5_2 :=
  ⟨r2041_vanishes, r2040_vanishes, r2127_vanishes, r2126_vanishes, r2123_vanishes, r2054_vanishes,
  r2043_vanishes, r2189_vanishes, r2048_vanishes, r2047_vanishes, r2276_vanishes, r2031_vanishes,
  r2105_vanishes, r2039_vanishes, r2094_vanishes, r2098_vanishes, r2089_vanishes, r2097_vanishes,
  r2087_vanishes, r2180_vanishes, r2082_vanishes, r2084_vanishes, r2057_vanishes, r2099_vanishes,
  r2095_vanishes, r2083_vanishes, r2088_vanishes, r2275_vanishes, r2032_vanishes, r2046_vanishes,
  r2044_vanishes, r2242_vanishes, r2186_vanishes, r2267_vanishes, r2070_vanishes, r2029_vanishes,
  r2085_vanishes, r2035_vanishes, r2028_vanishes, r2024_vanishes, r2124_vanishes, r2244_vanishes,
  r2022_vanishes, r2018_vanishes, r1984_vanishes, r2019_vanishes, r2021_vanishes, r2037_vanishes,
  r2266_vanishes, r2117_vanishes, r2258_vanishes, r1985_vanishes, r2038_vanishes, r2036_vanishes,
  r2027_vanishes, r1974_vanishes, r1973_vanishes, r2175_vanishes, r2030_vanishes, r2034_vanishes,
  r2277_vanishes, r2114_vanishes, r2272_vanishes, r2262_vanishes, trivial⟩

-- the numbers of the certificates in the list `match5_3`
number_text match5_3_bits "
30c000000080000000000000804000000000000000000080000000001040020000000000000000000000042000020a80
0000000000008100008000000040802000800818004c002311020318e020000120200081000100208108000020080009
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match5_3 : List (ℕ × Form) :=
  [(2304, tab.r2178.full K N tab), (2307, tab.r2172.full K N tab), (2323, tab.r2274.full K N tab),
  (2333, tab.r2252.full K N tab), (2355, tab.r2268.full K N tab), (2360, tab.r2023.full K N tab),
  (2367, tab.r1967.full K N tab), (2373, tab.r2248.full K N tab), (2384, tab.r2166.full K N tab),
  (2400, tab.r2254.full K N tab), (2407, tab.r2168.full K N tab), (2421, tab.r2177.full K N tab),
  (2429, tab.r1968.full K N tab), (2432, tab.r2016.full K N tab), (2453, tab.r2170.full K N tab),
  (2461, tab.r2263.full K N tab), (2462, tab.r2247.full K N tab), (2463, tab.r2257.full K N tab),
  (2467, tab.r2256.full K N tab), (2468, tab.r2255.full K N tab), (2472, tab.r2243.full K N tab),
  (2473, tab.r1972.full K N tab), (2481, tab.r2261.full K N tab), (2488, tab.r2251.full K N tab),
  (2492, tab.r2125.full K N tab), (2496, tab.r2169.full K N tab), (2497, tab.r1971.full K N tab),
  (2501, tab.r2245.full K N tab), (2514, tab.r2264.full K N tab), (2515, tab.r2253.full K N tab),
  (2518, tab.r2246.full K N tab), (2531, tab.r2132.full K N tab), (2532, tab.r2133.full K N tab),
  (2539, tab.r2237.full K N tab), (2551, tab.r1966.full K N tab), (2565, tab.r2229.full K N tab),
  (2575, tab.r2240.full K N tab), (2582, tab.r2165.full K N tab), (2615, tab.r2163.full K N tab),
  (2632, tab.r2250.full K N tab), (2639, tab.r2131.full K N tab), (2695, tab.r2122.full K N tab),
  (2697, tab.r2235.full K N tab), (2699, tab.r2187.full K N tab), (2705, tab.r2115.full K N tab),
  (2725, tab.r2241.full K N tab), (2730, tab.r2260.full K N tab), (2825, tab.r1962.full K N tab),
  (2838, tab.r1970.full K N tab), (2844, tab.r1964.full K N tab), (2887, tab.r2225.full K N tab),
  (2966, tab.r2042.full K N tab), (2975, tab.r2081.full K N tab), (3031, tab.r2171.full K N tab),
  (3062, tab.r2214.full K N tab), (3063, tab.r2215.full K N tab), (3068, tab.r2153.full K N tab),
  (3069, tab.r2213.full K N tab)]

theorem match5_3_ok : (Nat.beq (bitsOf match5_3) match5_3_bits &&
    matchAll (renum K solPerm) (sol.f) match5_3) = true := by
  decide +kernel

theorem match5_3_vanish : RowsVanish bad value match5_3 :=
  ⟨r2178_vanishes, r2172_vanishes, r2274_vanishes, r2252_vanishes, r2268_vanishes, r2023_vanishes,
  r1967_vanishes, r2248_vanishes, r2166_vanishes, r2254_vanishes, r2168_vanishes, r2177_vanishes,
  r1968_vanishes, r2016_vanishes, r2170_vanishes, r2263_vanishes, r2247_vanishes, r2257_vanishes,
  r2256_vanishes, r2255_vanishes, r2243_vanishes, r1972_vanishes, r2261_vanishes, r2251_vanishes,
  r2125_vanishes, r2169_vanishes, r1971_vanishes, r2245_vanishes, r2264_vanishes, r2253_vanishes,
  r2246_vanishes, r2132_vanishes, r2133_vanishes, r2237_vanishes, r1966_vanishes, r2229_vanishes,
  r2240_vanishes, r2165_vanishes, r2163_vanishes, r2250_vanishes, r2131_vanishes, r2122_vanishes,
  r2235_vanishes, r2187_vanishes, r2115_vanishes, r2241_vanishes, r2260_vanishes, r1962_vanishes,
  r1970_vanishes, r1964_vanishes, r2225_vanishes, r2042_vanishes, r2081_vanishes, r2171_vanishes,
  r2214_vanishes, r2215_vanishes, r2153_vanishes, r2213_vanishes, trivial⟩

theorem match5 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match5_0_bits match5_1_bits) (Nat.lor match5_2_bits match5_3_bits)) :=
  (((Bits.of_list _ match5_0_ok (match5_0_vanish))).or
    ((Bits.of_list _ match5_1_ok (match5_1_vanish)))).or
    (((Bits.of_list _ match5_2_ok (match5_2_vanish))).or
    ((Bits.of_list _ match5_3_ok (match5_3_vanish))))

end QED.FourLoop.LoopB.NumB.System
