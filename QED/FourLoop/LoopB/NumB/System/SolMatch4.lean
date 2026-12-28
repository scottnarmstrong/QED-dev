/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Vanish4
public import QED.FourLoop.LoopB.NumB.System.SolData
public import QED.FourLoop.LoopB.RenumberText
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 4

The stored forms are those of the certificates of the file `Vanish4` in the new order of the
columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match4_0`
number_text match4_0_bits "
7c0604e000020500000000000000000102060010040090000003a0003808000000000001000050080000000000000000
0140d4000000002000000005404107440001d000100200000000000090011032"

/-- Certificates with the numbers of their relations. -/
noncomputable def match4_0 : List (ℕ × Form) :=
  [(1, tab.r1659.full K N tab), (4, tab.r1677.full K N tab), (5, tab.r1678.full K N tab), (12,
  tab.r1913.full K N tab), (16, tab.r1919.full K N tab), (28, tab.r1722.full K N tab), (31,
  tab.r1725.full K N tab), (81, tab.r1953.full K N tab), (92, tab.r1925.full K N tab), (108,
  tab.r1954.full K N tab), (110, tab.r1928.full K N tab), (111, tab.r1929.full K N tab), (112,
  tab.r1931.full K N tab), (130, tab.r1790.full K N tab), (134, tab.r1826.full K N tab), (136,
  tab.r1914.full K N tab), (137, tab.r1679.full K N tab), (138, tab.r1685.full K N tab), (144,
  tab.r1848.full K N tab), (150, tab.r1663.full K N tab), (158, tab.r1660.full K N tab), (160,
  tab.r1665.full K N tab), (162, tab.r1662.full K N tab), (197, tab.r1777.full K N tab), (234,
  tab.r1922.full K N tab), (236, tab.r1846.full K N tab), (238, tab.r1779.full K N tab), (239,
  tab.r1775.full K N tab), (246, tab.r1739.full K N tab), (248, tab.r1740.full K N tab), (323,
  tab.r1664.full K N tab), (332, tab.r1653.full K N tab), (334, tab.r1785.full K N tab), (352,
  tab.r1712.full K N tab), (403, tab.r1774.full K N tab), (411, tab.r1734.full K N tab), (412,
  tab.r1737.full K N tab), (413, tab.r1655.full K N tab), (429, tab.r1817.full K N tab), (431,
  tab.r1844.full K N tab), (432, tab.r1843.full K N tab), (433, tab.r1731.full K N tab), (460,
  tab.r1711.full K N tab), (463, tab.r1845.full K N tab), (474, tab.r1709.full K N tab), (484,
  tab.r1812.full K N tab), (497, tab.r1827.full K N tab), (498, tab.r1840.full K N tab), (505,
  tab.r1754.full K N tab), (512, tab.r1727.full K N tab), (584, tab.r1835.full K N tab), (586,
  tab.r1821.full K N tab), (593, tab.r1650.full K N tab), (613, tab.r1735.full K N tab), (614,
  tab.r1730.full K N tab), (615, tab.r1708.full K N tab), (618, tab.r1671.full K N tab), (625,
  tab.r1814.full K N tab), (626, tab.r1813.full K N tab), (634, tab.r1680.full K N tab), (635,
  tab.r1877.full K N tab), (636, tab.r1759.full K N tab), (637, tab.r1706.full K N tab), (638,
  tab.r1707.full K N tab)]

theorem match4_0_ok : (Nat.beq (bitsOf match4_0) match4_0_bits &&
    matchAll (renum K solPerm) (sol.f) match4_0) = true := by
  decide +kernel

theorem match4_0_vanish : RowsVanish bad value match4_0 :=
  ⟨r1659_vanishes, r1677_vanishes, r1678_vanishes, r1913_vanishes, r1919_vanishes, r1722_vanishes,
  r1725_vanishes, r1953_vanishes, r1925_vanishes, r1954_vanishes, r1928_vanishes, r1929_vanishes,
  r1931_vanishes, r1790_vanishes, r1826_vanishes, r1914_vanishes, r1679_vanishes, r1685_vanishes,
  r1848_vanishes, r1663_vanishes, r1660_vanishes, r1665_vanishes, r1662_vanishes, r1777_vanishes,
  r1922_vanishes, r1846_vanishes, r1779_vanishes, r1775_vanishes, r1739_vanishes, r1740_vanishes,
  r1664_vanishes, r1653_vanishes, r1785_vanishes, r1712_vanishes, r1774_vanishes, r1734_vanishes,
  r1737_vanishes, r1655_vanishes, r1817_vanishes, r1844_vanishes, r1843_vanishes, r1731_vanishes,
  r1711_vanishes, r1845_vanishes, r1709_vanishes, r1812_vanishes, r1827_vanishes, r1840_vanishes,
  r1754_vanishes, r1727_vanishes, r1835_vanishes, r1821_vanishes, r1650_vanishes, r1735_vanishes,
  r1730_vanishes, r1708_vanishes, r1671_vanishes, r1814_vanishes, r1813_vanishes, r1680_vanishes,
  r1877_vanishes, r1759_vanishes, r1706_vanishes, r1707_vanishes, trivial⟩

-- the numbers of the certificates in the list `match4_1`
number_text match4_1_bits "
100801a0080000000400000120000008000420000000000000000ae00000004000000e1410081c000000002000202125
c08004000008055948802020000040000000000117006008000080000026000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match4_1 : List (ℕ × Form) :=
  [(641, tab.r1911.full K N tab), (642, tab.r1841.full K N tab), (645, tab.r1676.full K N tab),
  (671, tab.r1920.full K N tab), (691, tab.r1724.full K N tab), (701, tab.r1751.full K N tab),
  (702, tab.r1752.full K N tab), (712, tab.r1936.full K N tab), (713, tab.r1935.full K N tab),
  (714, tab.r1934.full K N tab), (716, tab.r1825.full K N tab), (720, tab.r1765.full K N tab),
  (766, tab.r1770.full K N tab), (789, tab.r1816.full K N tab), (797, tab.r1733.full K N tab),
  (807, tab.r1705.full K N tab), (811, tab.r1704.full K N tab), (814, tab.r1701.full K N tab),
  (816, tab.r1675.full K N tab), (819, tab.r1842.full K N tab), (820, tab.r1932.full K N tab),
  (822, tab.r1952.full K N tab), (824, tab.r1672.full K N tab), (826, tab.r1682.full K N tab),
  (835, tab.r1702.full K N tab), (858, tab.r1818.full K N tab), (871, tab.r1836.full K N tab),
  (878, tab.r1763.full K N tab), (879, tab.r1757.full K N tab), (880, tab.r1758.full K N tab),
  (882, tab.r1839.full K N tab), (885, tab.r1824.full K N tab), (888, tab.r1762.full K N tab),
  (893, tab.r1755.full K N tab), (901, tab.r1736.full K N tab), (917, tab.r1887.full K N tab),
  (954, tab.r1909.full K N tab), (955, tab.r1908.full K N tab), (956, tab.r1897.full K N tab),
  (963, tab.r1823.full K N tab), (972, tab.r1792.full K N tab), (978, tab.r1732.full K N tab),
  (980, tab.r1729.full K N tab), (985, tab.r1681.full K N tab), (986, tab.r1695.full K N tab),
  (987, tab.r1693.full K N tab), (1014, tab.r1807.full K N tab), (1045, tab.r1764.full K N tab),
  (1046, tab.r1760.full K N tab), (1047, tab.r1756.full K N tab), (1049, tab.r1830.full K N tab),
  (1051, tab.r1749.full K N tab), (1117, tab.r1690.full K N tab), (1122, tab.r1703.full K N tab),
  (1139, tab.r1809.full K N tab), (1165, tab.r1766.full K N tab), (1168, tab.r1892.full K N tab),
  (1194, tab.r1782.full K N tab), (1227, tab.r1859.full K N tab), (1237, tab.r1930.full K N tab),
  (1239, tab.r1699.full K N tab), (1240, tab.r1917.full K N tab), (1251, tab.r1912.full K N tab),
  (1260, tab.r1789.full K N tab)]

theorem match4_1_ok : (Nat.beq (bitsOf match4_1) match4_1_bits &&
    matchAll (renum K solPerm) (sol.f) match4_1) = true := by
  decide +kernel

theorem match4_1_vanish : RowsVanish bad value match4_1 :=
  ⟨r1911_vanishes, r1841_vanishes, r1676_vanishes, r1920_vanishes, r1724_vanishes, r1751_vanishes,
  r1752_vanishes, r1936_vanishes, r1935_vanishes, r1934_vanishes, r1825_vanishes, r1765_vanishes,
  r1770_vanishes, r1816_vanishes, r1733_vanishes, r1705_vanishes, r1704_vanishes, r1701_vanishes,
  r1675_vanishes, r1842_vanishes, r1932_vanishes, r1952_vanishes, r1672_vanishes, r1682_vanishes,
  r1702_vanishes, r1818_vanishes, r1836_vanishes, r1763_vanishes, r1757_vanishes, r1758_vanishes,
  r1839_vanishes, r1824_vanishes, r1762_vanishes, r1755_vanishes, r1736_vanishes, r1887_vanishes,
  r1909_vanishes, r1908_vanishes, r1897_vanishes, r1823_vanishes, r1792_vanishes, r1732_vanishes,
  r1729_vanishes, r1681_vanishes, r1695_vanishes, r1693_vanishes, r1807_vanishes, r1764_vanishes,
  r1760_vanishes, r1756_vanishes, r1830_vanishes, r1749_vanishes, r1690_vanishes, r1703_vanishes,
  r1809_vanishes, r1766_vanishes, r1892_vanishes, r1782_vanishes, r1859_vanishes, r1930_vanishes,
  r1699_vanishes, r1917_vanishes, r1912_vanishes, r1789_vanishes, trivial⟩

-- the numbers of the certificates in the list `match4_2`
number_text match4_2_bits "
80002d41901e000190002010000000144d0080680212000000004040000000080400000000708000c000000200100090
0100001600202c0000000011000000000800000188041842000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match4_2 : List (ℕ × Form) :=
  [(1261, tab.r1801.full K N tab), (1266, tab.r1697.full K N tab), (1271, tab.r1689.full K N tab),
  (1272, tab.r1808.full K N tab), (1278, tab.r1895.full K N tab), (1287, tab.r1769.full K N tab),
  (1291, tab.r1796.full K N tab), (1292, tab.r1896.full K N tab), (1319, tab.r1747.full K N tab),
  (1356, tab.r1767.full K N tab), (1360, tab.r1907.full K N tab), (1398, tab.r1832.full K N tab),
  (1399, tab.r1833.full K N tab), (1401, tab.r1750.full K N tab), (1409, tab.r1828.full K N tab),
  (1421, tab.r1902.full K N tab), (1422, tab.r1891.full K N tab), (1424, tab.r1864.full K N tab),
  (1444, tab.r1753.full K N tab), (1456, tab.r1698.full K N tab), (1459, tab.r1791.full K N tab),
  (1472, tab.r1903.full K N tab), (1485, tab.r1916.full K N tab), (1514, tab.r1686.full K N tab),
  (1515, tab.r1798.full K N tab), (1531, tab.r1918.full K N tab), (1536, tab.r1803.full K N tab),
  (1537, tab.r1811.full K N tab), (1538, tab.r1810.full K N tab), (1574, tab.r1927.full K N tab),
  (1583, tab.r1894.full K N tab), (1618, tab.r1854.full K N tab), (1626, tab.r1905.full K N tab),
  (1661, tab.r1806.full K N tab), (1664, tab.r1694.full K N tab), (1669, tab.r1691.full K N tab),
  (1679, tab.r1837.full K N tab), (1681, tab.r1787.full K N tab), (1682, tab.r1786.full K N tab),
  (1691, tab.r1795.full K N tab), (1700, tab.r1890.full K N tab), (1702, tab.r1868.full K N tab),
  (1703, tab.r1886.full K N tab), (1706, tab.r1860.full K N tab), (1710, tab.r1822.full K N tab),
  (1712, tab.r1850.full K N tab), (1744, tab.r1688.full K N tab), (1753, tab.r1872.full K N tab),
  (1768, tab.r1926.full K N tab), (1771, tab.r1933.full K N tab), (1772, tab.r1852.full K N tab),
  (1789, tab.r1805.full K N tab), (1790, tab.r1800.full K N tab), (1791, tab.r1804.full K N tab),
  (1792, tab.r1797.full K N tab), (1800, tab.r1829.full K N tab), (1803, tab.r1838.full K N tab),
  (1804, tab.r1831.full K N tab), (1810, tab.r1687.full K N tab), (1812, tab.r1893.full K N tab),
  (1814, tab.r1873.full K N tab), (1815, tab.r1882.full K N tab), (1817, tab.r1899.full K N tab),
  (1835, tab.r1748.full K N tab)]

theorem match4_2_ok : (Nat.beq (bitsOf match4_2) match4_2_bits &&
    matchAll (renum K solPerm) (sol.f) match4_2) = true := by
  decide +kernel

theorem match4_2_vanish : RowsVanish bad value match4_2 :=
  ⟨r1801_vanishes, r1697_vanishes, r1689_vanishes, r1808_vanishes, r1895_vanishes, r1769_vanishes,
  r1796_vanishes, r1896_vanishes, r1747_vanishes, r1767_vanishes, r1907_vanishes, r1832_vanishes,
  r1833_vanishes, r1750_vanishes, r1828_vanishes, r1902_vanishes, r1891_vanishes, r1864_vanishes,
  r1753_vanishes, r1698_vanishes, r1791_vanishes, r1903_vanishes, r1916_vanishes, r1686_vanishes,
  r1798_vanishes, r1918_vanishes, r1803_vanishes, r1811_vanishes, r1810_vanishes, r1927_vanishes,
  r1894_vanishes, r1854_vanishes, r1905_vanishes, r1806_vanishes, r1694_vanishes, r1691_vanishes,
  r1837_vanishes, r1787_vanishes, r1786_vanishes, r1795_vanishes, r1890_vanishes, r1868_vanishes,
  r1886_vanishes, r1860_vanishes, r1822_vanishes, r1850_vanishes, r1688_vanishes, r1872_vanishes,
  r1926_vanishes, r1933_vanishes, r1852_vanishes, r1805_vanishes, r1800_vanishes, r1804_vanishes,
  r1797_vanishes, r1829_vanishes, r1838_vanishes, r1831_vanishes, r1687_vanishes, r1893_vanishes,
  r1873_vanishes, r1882_vanishes, r1899_vanishes, r1748_vanishes, trivial⟩

-- the numbers of the certificates in the list `match4_3`
number_text match4_3_bits "
200000000000000000000000000000020000088000000000000000020000000000000004601400000004000000000000
000080002000000000020000000002000080000000400000000000008000000804000000000102000201000000402000
04000000030004000000800000000000000008001084009000000010000200802000000000c000000200000000048000
040021000000c0bd80000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match4_3 : List (ℕ × Form) :=
  [(1839, tab.r1858.full K N tab), (1840, tab.r1853.full K N tab), (1842, tab.r1793.full K N tab),
  (1843, tab.r1898.full K N tab), (1844, tab.r1878.full K N tab), (1845, tab.r1904.full K N tab),
  (1847, tab.r1855.full K N tab), (1854, tab.r1768.full K N tab), (1855, tab.r1906.full K N tab),
  (1880, tab.r1948.full K N tab), (1885, tab.r1881.full K N tab), (1898, tab.r1945.full K N tab),
  (1919, tab.r1856.full K N tab), (1922, tab.r1857.full K N tab), (1961, tab.r1726.full K N tab),
  (1990, tab.r1802.full K N tab), (1991, tab.r1794.full K N tab), (2029, tab.r1700.full K N tab),
  (2039, tab.r1799.full K N tab), (2049, tab.r1723.full K N tab), (2068, tab.r1924.full K N tab),
  (2100, tab.r1942.full K N tab), (2103, tab.r1901.full K N tab), (2114, tab.r1883.full K N tab),
  (2119, tab.r1950.full K N tab), (2124, tab.r1865.full K N tab), (2139, tab.r1951.full K N tab),
  (2207, tab.r1888.full K N tab), (2234, tab.r1949.full K N tab), (2248, tab.r1874.full K N tab),
  (2249, tab.r1943.full K N tab), (2282, tab.r1947.full K N tab), (2301, tab.r1923.full K N tab),
  (2310, tab.r1889.full K N tab), (2336, tab.r1867.full K N tab), (2345, tab.r1900.full K N tab),
  (2361, tab.r1885.full K N tab), (2368, tab.r1944.full K N tab), (2410, tab.r1870.full K N tab),
  (2419, tab.r1875.full K N tab), (2447, tab.r1871.full K N tab), (2502, tab.r1880.full K N tab),
  (2535, tab.r1939.full K N tab), (2553, tab.r1941.full K N tab), (2593, tab.r1940.full K N tab),
  (2637, tab.r1956.full K N tab), (2655, tab.r1884.full K N tab), (2722, tab.r1958.full K N tab),
  (2754, tab.r1957.full K N tab), (2756, tab.r1851.full K N tab), (2765, tab.r1960.full K N tab),
  (2766, tab.r1959.full K N tab), (2770, tab.r1866.full K N tab), (2833, tab.r1834.full K N tab),
  (2903, tab.r1869.full K N tab), (2907, tab.r1863.full K N tab), (2929, tab.r1879.full K N tab),
  (3053, tab.r1692.full K N tab)]

theorem match4_3_ok : (Nat.beq (bitsOf match4_3) match4_3_bits &&
    matchAll (renum K solPerm) (sol.f) match4_3) = true := by
  decide +kernel

theorem match4_3_vanish : RowsVanish bad value match4_3 :=
  ⟨r1858_vanishes, r1853_vanishes, r1793_vanishes, r1898_vanishes, r1878_vanishes, r1904_vanishes,
  r1855_vanishes, r1768_vanishes, r1906_vanishes, r1948_vanishes, r1881_vanishes, r1945_vanishes,
  r1856_vanishes, r1857_vanishes, r1726_vanishes, r1802_vanishes, r1794_vanishes, r1700_vanishes,
  r1799_vanishes, r1723_vanishes, r1924_vanishes, r1942_vanishes, r1901_vanishes, r1883_vanishes,
  r1950_vanishes, r1865_vanishes, r1951_vanishes, r1888_vanishes, r1949_vanishes, r1874_vanishes,
  r1943_vanishes, r1947_vanishes, r1923_vanishes, r1889_vanishes, r1867_vanishes, r1900_vanishes,
  r1885_vanishes, r1944_vanishes, r1870_vanishes, r1875_vanishes, r1871_vanishes, r1880_vanishes,
  r1939_vanishes, r1941_vanishes, r1940_vanishes, r1956_vanishes, r1884_vanishes, r1958_vanishes,
  r1957_vanishes, r1851_vanishes, r1960_vanishes, r1959_vanishes, r1866_vanishes, r1834_vanishes,
  r1869_vanishes, r1863_vanishes, r1879_vanishes, r1692_vanishes, trivial⟩

theorem match4 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match4_0_bits match4_1_bits) (Nat.lor match4_2_bits match4_3_bits)) :=
  (((Bits.of_list _ match4_0_ok (match4_0_vanish))).or
    ((Bits.of_list _ match4_1_ok (match4_1_vanish)))).or
    (((Bits.of_list _ match4_2_ok (match4_2_vanish))).or
    ((Bits.of_list _ match4_3_ok (match4_3_vanish))))

end QED.FourLoop.LoopB.NumB.System
