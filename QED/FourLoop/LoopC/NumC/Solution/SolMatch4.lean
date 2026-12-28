/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System.Vanish4
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion1
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 4

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System.Vanish4` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match4_0`
number_text match4_0_bits "
800000800000000800200000380000000800000006000000010040040000000001800004000000000018040000000000
000000000060007c808000400000000080000009c407a200000000700001180000000000000000100000000000000073
000301000000000000000000000000000000000000400001880000000008000000000000000000000000000000801000
0200000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match4_0 : List (ℕ × Form) :=
  [(21, System.tab.r1882.full System.K N System.tab), (40, System.tab.r1917.full System.K N
  System.tab), (51, System.tab.r1885.full System.K N System.tab), (175, System.tab.r1962.full
  System.K N System.tab), (215, System.tab.r2065.full System.K N System.tab), (219,
  System.tab.r1731.full System.K N System.tab), (220, System.tab.r2062.full System.K N
  System.tab), (242, System.tab.r1908.full System.K N System.tab), (388, System.tab.r2068.full
  System.K N System.tab), (396, System.tab.r1732.full System.K N System.tab), (397,
  System.tab.r1720.full System.K N System.tab), (412, System.tab.r1823.full System.K N
  System.tab), (413, System.tab.r1787.full System.K N System.tab), (416, System.tab.r1892.full
  System.K N System.tab), (417, System.tab.r1889.full System.K N System.tab), (418,
  System.tab.r1888.full System.K N System.tab), (480, System.tab.r1739.full System.K N
  System.tab), (551, System.tab.r2060.full System.K N System.tab), (552, System.tab.r2057.full
  System.K N System.tab), (556, System.tab.r2054.full System.K N System.tab), (576,
  System.tab.r2055.full System.K N System.tab), (577, System.tab.r1726.full System.K N
  System.tab), (578, System.tab.r1724.full System.K N System.tab), (613, System.tab.r1764.full
  System.K N System.tab), (617, System.tab.r1891.full System.K N System.tab), (619,
  System.tab.r1836.full System.K N System.tab), (620, System.tab.r1842.full System.K N
  System.tab), (621, System.tab.r1800.full System.K N System.tab), (622, System.tab.r2067.full
  System.K N System.tab), (630, System.tab.r1951.full System.K N System.tab), (634,
  System.tab.r1958.full System.K N System.tab), (635, System.tab.r1822.full System.K N
  System.tab), (636, System.tab.r1820.full System.K N System.tab), (639, System.tab.r1880.full
  System.K N System.tab), (667, System.tab.r2127.full System.K N System.tab), (706,
  System.tab.r2017.full System.K N System.tab), (723, System.tab.r1867.full System.K N
  System.tab), (731, System.tab.r1738.full System.K N System.tab), (734, System.tab.r1804.full
  System.K N System.tab), (735, System.tab.r1745.full System.K N System.tab), (736,
  System.tab.r1736.full System.K N System.tab), (737, System.tab.r1735.full System.K N
  System.tab), (738, System.tab.r1737.full System.K N System.tab), (753, System.tab.r2000.full
  System.K N System.tab), (754, System.tab.r1957.full System.K N System.tab), (838,
  System.tab.r1762.full System.K N System.tab), (847, System.tab.r1695.full System.K N
  System.tab), (848, System.tab.r1693.full System.K N System.tab), (894, System.tab.r2045.full
  System.K N System.tab), (915, System.tab.r2053.full System.K N System.tab), (916,
  System.tab.r2069.full System.K N System.tab), (958, System.tab.r1919.full System.K N
  System.tab), (970, System.tab.r1848.full System.K N System.tab), (980, System.tab.r1744.full
  System.K N System.tab), (1013, System.tab.r1716.full System.K N System.tab), (1014,
  System.tab.r2120.full System.K N System.tab), (1047, System.tab.r2041.full System.K N
  System.tab), (1079, System.tab.r1725.full System.K N System.tab), (1080, System.tab.r1723.full
  System.K N System.tab), (1081, System.tab.r1721.full System.K N System.tab), (1105,
  System.tab.r1694.full System.K N System.tab), (1119, System.tab.r1991.full System.K N
  System.tab), (1155, System.tab.r2072.full System.K N System.tab), (1179, System.tab.r1879.full
  System.K N System.tab)]

theorem match4_0_ok : (Nat.beq (bitsOf match4_0) match4_0_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match4_0) = true := by
  decide +kernel

theorem match4_0_vanish : RowsVanish bad System.value match4_0 :=
  ⟨System.r1882_vanishes, System.r1917_vanishes, System.r1885_vanishes, System.r1962_vanishes,
  System.r2065_vanishes, System.r1731_vanishes, System.r2062_vanishes, System.r1908_vanishes,
  System.r2068_vanishes, System.r1732_vanishes, System.r1720_vanishes, System.r1823_vanishes,
  System.r1787_vanishes, System.r1892_vanishes, System.r1889_vanishes, System.r1888_vanishes,
  System.r1739_vanishes, System.r2060_vanishes, System.r2057_vanishes, System.r2054_vanishes,
  System.r2055_vanishes, System.r1726_vanishes, System.r1724_vanishes, System.r1764_vanishes,
  System.r1891_vanishes, System.r1836_vanishes, System.r1842_vanishes, System.r1800_vanishes,
  System.r2067_vanishes, System.r1951_vanishes, System.r1958_vanishes, System.r1822_vanishes,
  System.r1820_vanishes, System.r1880_vanishes, System.r2127_vanishes, System.r2017_vanishes,
  System.r1867_vanishes, System.r1738_vanishes, System.r1804_vanishes, System.r1745_vanishes,
  System.r1736_vanishes, System.r1735_vanishes, System.r1737_vanishes, System.r2000_vanishes,
  System.r1957_vanishes, System.r1762_vanishes, System.r1695_vanishes, System.r1693_vanishes,
  System.r2045_vanishes, System.r2053_vanishes, System.r2069_vanishes, System.r1919_vanishes,
  System.r1848_vanishes, System.r1744_vanishes, System.r1716_vanishes, System.r2120_vanishes,
  System.r2041_vanishes, System.r1725_vanishes, System.r1723_vanishes, System.r1721_vanishes,
  System.r1694_vanishes, System.r1991_vanishes, System.r2072_vanishes, System.r1879_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match4_1`
number_text match4_1_bits "
1c00020004000004000080000000280000031f800e0680000040000010010900000101f0000000000044000000081e00
040030000f3c00400000000000001e000080000000000000000000000000000000000000c00000000000000000082400
000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match4_1 : List (ℕ × Form) :=
  [(1190, System.tab.r1961.full System.K N System.tab), (1218, System.tab.r2014.full System.K N
  System.tab), (1221, System.tab.r1963.full System.K N System.tab), (1227, System.tab.r1783.full
  System.K N System.tab), (1302, System.tab.r2124.full System.K N System.tab), (1303,
  System.tab.r2126.full System.K N System.tab), (1455, System.tab.r1975.full System.K N
  System.tab), (1473, System.tab.r2061.full System.K N System.tab), (1474, System.tab.r2046.full
  System.K N System.tab), (1475, System.tab.r2043.full System.K N System.tab), (1476,
  System.tab.r2071.full System.K N System.tab), (1534, System.tab.r1960.full System.K N
  System.tab), (1546, System.tab.r1927.full System.K N System.tab), (1547, System.tab.r1915.full
  System.K N System.tab), (1548, System.tab.r1918.full System.K N System.tab), (1549,
  System.tab.r1907.full System.K N System.tab), (1552, System.tab.r1905.full System.K N
  System.tab), (1553, System.tab.r1904.full System.K N System.tab), (1554, System.tab.r1903.full
  System.K N System.tab), (1555, System.tab.r1865.full System.K N System.tab), (1572,
  System.tab.r1763.full System.K N System.tab), (1573, System.tab.r1760.full System.K N
  System.tab), (1586, System.tab.r1869.full System.K N System.tab), (1601, System.tab.r1825.full
  System.K N System.tab), (1602, System.tab.r1964.full System.K N System.tab), (1603,
  System.tab.r1824.full System.K N System.tab), (1604, System.tab.r1771.full System.K N
  System.tab), (1611, System.tab.r2103.full System.K N System.tab), (1642, System.tab.r2128.full
  System.K N System.tab), (1646, System.tab.r1883.full System.K N System.tab), (1692,
  System.tab.r1902.full System.K N System.tab), (1693, System.tab.r1901.full System.K N
  System.tab), (1694, System.tab.r1906.full System.K N System.tab), (1695, System.tab.r1875.full
  System.K N System.tab), (1696, System.tab.r1873.full System.K N System.tab), (1704,
  System.tab.r1910.full System.K N System.tab), (1728, System.tab.r2125.full System.K N
  System.tab), (1731, System.tab.r1926.full System.K N System.tab), (1736, System.tab.r1932.full
  System.K N System.tab), (1748, System.tab.r1920.full System.K N System.tab), (1774,
  System.tab.r2040.full System.K N System.tab), (1799, System.tab.r2104.full System.K N
  System.tab), (1801, System.tab.r1965.full System.K N System.tab), (1802, System.tab.r1898.full
  System.K N System.tab), (1809, System.tab.r1838.full System.K N System.tab), (1810,
  System.tab.r1809.full System.K N System.tab), (1811, System.tab.r1942.full System.K N
  System.tab), (1823, System.tab.r2073.full System.K N System.tab), (1824, System.tab.r2048.full
  System.K N System.tab), (1825, System.tab.r2047.full System.K N System.tab), (1826,
  System.tab.r2059.full System.K N System.tab), (1827, System.tab.r2058.full System.K N
  System.tab), (1828, System.tab.r2044.full System.K N System.tab), (1832, System.tab.r1897.full
  System.K N System.tab), (1833, System.tab.r1874.full System.K N System.tab), (1859,
  System.tab.r1912.full System.K N System.tab), (1861, System.tab.r1761.full System.K N
  System.tab), (1895, System.tab.r1939.full System.K N System.tab), (1914, System.tab.r1772.full
  System.K N System.tab), (1938, System.tab.r1933.full System.K N System.tab), (1953,
  System.tab.r1861.full System.K N System.tab), (1970, System.tab.r1899.full System.K N
  System.tab), (1971, System.tab.r1893.full System.K N System.tab), (1972, System.tab.r1895.full
  System.K N System.tab)]

theorem match4_1_ok : (Nat.beq (bitsOf match4_1) match4_1_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match4_1) = true := by
  decide +kernel

theorem match4_1_vanish : RowsVanish bad System.value match4_1 :=
  ⟨System.r1961_vanishes, System.r2014_vanishes, System.r1963_vanishes, System.r1783_vanishes,
  System.r2124_vanishes, System.r2126_vanishes, System.r1975_vanishes, System.r2061_vanishes,
  System.r2046_vanishes, System.r2043_vanishes, System.r2071_vanishes, System.r1960_vanishes,
  System.r1927_vanishes, System.r1915_vanishes, System.r1918_vanishes, System.r1907_vanishes,
  System.r1905_vanishes, System.r1904_vanishes, System.r1903_vanishes, System.r1865_vanishes,
  System.r1763_vanishes, System.r1760_vanishes, System.r1869_vanishes, System.r1825_vanishes,
  System.r1964_vanishes, System.r1824_vanishes, System.r1771_vanishes, System.r2103_vanishes,
  System.r2128_vanishes, System.r1883_vanishes, System.r1902_vanishes, System.r1901_vanishes,
  System.r1906_vanishes, System.r1875_vanishes, System.r1873_vanishes, System.r1910_vanishes,
  System.r2125_vanishes, System.r1926_vanishes, System.r1932_vanishes, System.r1920_vanishes,
  System.r2040_vanishes, System.r2104_vanishes, System.r1965_vanishes, System.r1898_vanishes,
  System.r1838_vanishes, System.r1809_vanishes, System.r1942_vanishes, System.r2073_vanishes,
  System.r2048_vanishes, System.r2047_vanishes, System.r2059_vanishes, System.r2058_vanishes,
  System.r2044_vanishes, System.r1897_vanishes, System.r1874_vanishes, System.r1912_vanishes,
  System.r1761_vanishes, System.r1939_vanishes, System.r1772_vanishes, System.r1933_vanishes,
  System.r1861_vanishes, System.r1899_vanishes, System.r1893_vanishes, System.r1895_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match4_2`
number_text match4_2_bits "
100000000021700000000000000100000003a0002f888000006c020000000900000000601100080400000000020171c0
00000030000410004000004010c0002000000000000000000004401010c0000040000810180400010200000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00"

/-- Certificates with the numbers of their relations. -/
noncomputable def match4_2 : List (ℕ × Form) :=
  [(1985, System.tab.r2007.full System.K N System.tab), (1992, System.tab.r1900.full System.K N
  System.tab), (2010, System.tab.r1858.full System.K N System.tab), (2019, System.tab.r1928.full
  System.K N System.tab), (2020, System.tab.r1916.full System.K N System.tab), (2028,
  System.tab.r1751.full System.K N System.tab), (2035, System.tab.r1937.full System.K N
  System.tab), (2054, System.tab.r2131.full System.K N System.tab), (2078, System.tab.r1894.full
  System.K N System.tab), (2079, System.tab.r1862.full System.K N System.tab), (2084,
  System.tab.r2033.full System.K N System.tab), (2092, System.tab.r1860.full System.K N
  System.tab), (2102, System.tab.r2035.full System.K N System.tab), (2106, System.tab.r2036.full
  System.K N System.tab), (2189, System.tab.r2102.full System.K N System.tab), (2206,
  System.tab.r1914.full System.K N System.tab), (2207, System.tab.r2034.full System.K N
  System.tab), (2212, System.tab.r1887.full System.K N System.tab), (2222, System.tab.r1979.full
  System.K N System.tab), (2246, System.tab.r2094.full System.K N System.tab), (2260,
  System.tab.r1872.full System.K N System.tab), (2266, System.tab.r1980.full System.K N
  System.tab), (2284, System.tab.r1886.full System.K N System.tab), (2285, System.tab.r1884.full
  System.K N System.tab), (2318, System.tab.r1817.full System.K N System.tab), (2319,
  System.tab.r1815.full System.K N System.tab), (2320, System.tab.r1816.full System.K N
  System.tab), (2324, System.tab.r1792.full System.K N System.tab), (2325, System.tab.r1808.full
  System.K N System.tab), (2326, System.tab.r1775.full System.K N System.tab), (2328,
  System.tab.r1757.full System.K N System.tab), (2337, System.tab.r2132.full System.K N
  System.tab), (2378, System.tab.r2011.full System.K N System.tab), (2387, System.tab.r2095.full
  System.K N System.tab), (2400, System.tab.r2015.full System.K N System.tab), (2404,
  System.tab.r1871.full System.K N System.tab), (2413, System.tab.r1811.full System.K N
  System.tab), (2414, System.tab.r1810.full System.K N System.tab), (2448, System.tab.r1752.full
  System.K N System.tab), (2451, System.tab.r2119.full System.K N System.tab), (2481,
  System.tab.r1866.full System.K N System.tab), (2490, System.tab.r2118.full System.K N
  System.tab), (2491, System.tab.r2133.full System.K N System.tab), (2493, System.tab.r2101.full
  System.K N System.tab), (2494, System.tab.r2090.full System.K N System.tab), (2519,
  System.tab.r1909.full System.K N System.tab), (2523, System.tab.r1857.full System.K N
  System.tab), (2527, System.tab.r1812.full System.K N System.tab), (2528, System.tab.r1753.full
  System.K N System.tab), (2529, System.tab.r1750.full System.K N System.tab), (2530,
  System.tab.r1748.full System.K N System.tab), (2531, System.tab.r1749.full System.K N
  System.tab), (2533, System.tab.r1807.full System.K N System.tab), (2549, System.tab.r2030.full
  System.K N System.tab), (2551, System.tab.r1855.full System.K N System.tab), (2552,
  System.tab.r2006.full System.K N System.tab), (2553, System.tab.r2020.full System.K N
  System.tab), (2584, System.tab.r1765.full System.K N System.tab), (2644, System.tab.r1870.full
  System.K N System.tab), (2645, System.tab.r1849.full System.K N System.tab), (2646,
  System.tab.r1850.full System.K N System.tab), (2648, System.tab.r1852.full System.K N
  System.tab), (2653, System.tab.r1766.full System.K N System.tab), (2692, System.tab.r2032.full
  System.K N System.tab)]

theorem match4_2_ok : (Nat.beq (bitsOf match4_2) match4_2_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match4_2) = true := by
  decide +kernel

theorem match4_2_vanish : RowsVanish bad System.value match4_2 :=
  ⟨System.r2007_vanishes, System.r1900_vanishes, System.r1858_vanishes, System.r1928_vanishes,
  System.r1916_vanishes, System.r1751_vanishes, System.r1937_vanishes, System.r2131_vanishes,
  System.r1894_vanishes, System.r1862_vanishes, System.r2033_vanishes, System.r1860_vanishes,
  System.r2035_vanishes, System.r2036_vanishes, System.r2102_vanishes, System.r1914_vanishes,
  System.r2034_vanishes, System.r1887_vanishes, System.r1979_vanishes, System.r2094_vanishes,
  System.r1872_vanishes, System.r1980_vanishes, System.r1886_vanishes, System.r1884_vanishes,
  System.r1817_vanishes, System.r1815_vanishes, System.r1816_vanishes, System.r1792_vanishes,
  System.r1808_vanishes, System.r1775_vanishes, System.r1757_vanishes, System.r2132_vanishes,
  System.r2011_vanishes, System.r2095_vanishes, System.r2015_vanishes, System.r1871_vanishes,
  System.r1811_vanishes, System.r1810_vanishes, System.r1752_vanishes, System.r2119_vanishes,
  System.r1866_vanishes, System.r2118_vanishes, System.r2133_vanishes, System.r2101_vanishes,
  System.r2090_vanishes, System.r1909_vanishes, System.r1857_vanishes, System.r1812_vanishes,
  System.r1753_vanishes, System.r1750_vanishes, System.r1748_vanishes, System.r1749_vanishes,
  System.r1807_vanishes, System.r2030_vanishes, System.r1855_vanishes, System.r2006_vanishes,
  System.r2020_vanishes, System.r1765_vanishes, System.r1870_vanishes, System.r1849_vanishes,
  System.r1850_vanishes, System.r1852_vanishes, System.r1766_vanishes, System.r2032_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match4_3`
number_text match4_3_bits "
400000000000180000000000100000000828000000180091104614000000000000020000020000200000880000000000
0000808083402000004000847c40000000000000040d8000200000200000800000014010140642100000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match4_3 : List (ℕ × Form) :=
  [(2716, System.tab.r2037.full System.K N System.tab), (2721, System.tab.r2038.full System.K N
  System.tab), (2726, System.tab.r2117.full System.K N System.tab), (2729, System.tab.r2085.full
  System.K N System.tab), (2730, System.tab.r2039.full System.K N System.tab), (2738,
  System.tab.r2111.full System.K N System.tab), (2740, System.tab.r2110.full System.K N
  System.tab), (2748, System.tab.r2012.full System.K N System.tab), (2758, System.tab.r2019.full
  System.K N System.tab), (2760, System.tab.r2016.full System.K N System.tab), (2791,
  System.tab.r1890.full System.K N System.tab), (2813, System.tab.r2098.full System.K N
  System.tab), (2837, System.tab.r2089.full System.K N System.tab), (2855, System.tab.r2108.full
  System.K N System.tab), (2856, System.tab.r2096.full System.K N System.tab), (2858,
  System.tab.r2134.full System.K N System.tab), (2859, System.tab.r2115.full System.K N
  System.tab), (2866, System.tab.r2130.full System.K N System.tab), (2926, System.tab.r2135.full
  System.K N System.tab), (2930, System.tab.r2093.full System.K N System.tab), (2931,
  System.tab.r2083.full System.K N System.tab), (2932, System.tab.r2087.full System.K N
  System.tab), (2933, System.tab.r2099.full System.K N System.tab), (2934, System.tab.r2088.full
  System.K N System.tab), (2938, System.tab.r2116.full System.K N System.tab), (2943,
  System.tab.r2086.full System.K N System.tab), (2958, System.tab.r2082.full System.K N
  System.tab), (2981, System.tab.r2031.full System.K N System.tab), (2990, System.tab.r2129.full
  System.K N System.tab), (2992, System.tab.r2091.full System.K N System.tab), (2993,
  System.tab.r2080.full System.K N System.tab), (2999, System.tab.r2077.full System.K N
  System.tab), (3007, System.tab.r2100.full System.K N System.tab), (3015, System.tab.r2097.full
  System.K N System.tab), (3075, System.tab.r1853.full System.K N System.tab), (3079,
  System.tab.r2010.full System.K N System.tab), (3101, System.tab.r2092.full System.K N
  System.tab), (3121, System.tab.r2004.full System.K N System.tab), (3145, System.tab.r2081.full
  System.K N System.tab), (3202, System.tab.r2021.full System.K N System.tab), (3204,
  System.tab.r2024.full System.K N System.tab), (3209, System.tab.r2003.full System.K N
  System.tab), (3210, System.tab.r2028.full System.K N System.tab), (3214, System.tab.r2027.full
  System.K N System.tab), (3220, System.tab.r2002.full System.K N System.tab), (3224,
  System.tab.r2008.full System.K N System.tab), (3228, System.tab.r2025.full System.K N
  System.tab), (3231, System.tab.r2022.full System.K N System.tab), (3243, System.tab.r2026.full
  System.K N System.tab), (3244, System.tab.r2023.full System.K N System.tab), (3275,
  System.tab.r2113.full System.K N System.tab), (3277, System.tab.r2106.full System.K N
  System.tab), (3283, System.tab.r2009.full System.K N System.tab), (3316, System.tab.r2005.full
  System.K N System.tab), (3363, System.tab.r2013.full System.K N System.tab), (3364,
  System.tab.r2029.full System.K N System.tab), (3414, System.tab.r1843.full System.K N
  System.tab)]

theorem match4_3_ok : (Nat.beq (bitsOf match4_3) match4_3_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match4_3) = true := by
  decide +kernel

theorem match4_3_vanish : RowsVanish bad System.value match4_3 :=
  ⟨System.r2037_vanishes, System.r2038_vanishes, System.r2117_vanishes, System.r2085_vanishes,
  System.r2039_vanishes, System.r2111_vanishes, System.r2110_vanishes, System.r2012_vanishes,
  System.r2019_vanishes, System.r2016_vanishes, System.r1890_vanishes, System.r2098_vanishes,
  System.r2089_vanishes, System.r2108_vanishes, System.r2096_vanishes, System.r2134_vanishes,
  System.r2115_vanishes, System.r2130_vanishes, System.r2135_vanishes, System.r2093_vanishes,
  System.r2083_vanishes, System.r2087_vanishes, System.r2099_vanishes, System.r2088_vanishes,
  System.r2116_vanishes, System.r2086_vanishes, System.r2082_vanishes, System.r2031_vanishes,
  System.r2129_vanishes, System.r2091_vanishes, System.r2080_vanishes, System.r2077_vanishes,
  System.r2100_vanishes, System.r2097_vanishes, System.r1853_vanishes, System.r2010_vanishes,
  System.r2092_vanishes, System.r2004_vanishes, System.r2081_vanishes, System.r2021_vanishes,
  System.r2024_vanishes, System.r2003_vanishes, System.r2028_vanishes, System.r2027_vanishes,
  System.r2002_vanishes, System.r2008_vanishes, System.r2025_vanishes, System.r2022_vanishes,
  System.r2026_vanishes, System.r2023_vanishes, System.r2113_vanishes, System.r2106_vanishes,
  System.r2009_vanishes, System.r2005_vanishes, System.r2013_vanishes, System.r2029_vanishes,
  System.r1843_vanishes, trivial⟩

theorem match4 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match4_0_bits match4_1_bits) (Nat.lor match4_2_bits match4_3_bits)) :=
  (((Bits.of_portion portion1 _ match4_0_ok (match4_0_vanish))).or
    ((Bits.of_portion portion1 _ match4_1_ok (match4_1_vanish)))).or
    (((Bits.of_portion portion1 _ match4_2_ok (match4_2_vanish))).or
    ((Bits.of_portion portion1 _ match4_3_ok (match4_3_vanish))))

end QED.FourLoop.LoopC.NumC.Solution
