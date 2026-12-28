/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System.Ready
public import QED.FourLoop.LoopC.NumC.System.Rows10
public import QED.FourLoop.LoopC.NumC.System.Rows8
public import QED.FourLoop.LoopC.NumC.System.Rows9

/-!
# The relations of the certificates at `d = 4`, part 4

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC.System

variable {bad : Finset ℝ}

theorem r1693_vanishes :
    (tab.r1693.full K N tab).Vanishes bad value :=
  r1693_ok.vanishes tab_ready (by decide +kernel)

theorem r1694_vanishes :
    (tab.r1694.full K N tab).Vanishes bad value :=
  r1694_ok.vanishes tab_ready (by decide +kernel)

theorem r1695_vanishes :
    (tab.r1695.full K N tab).Vanishes bad value :=
  r1695_ok.vanishes tab_ready (by decide +kernel)

theorem r1716_vanishes :
    (tab.r1716.full K N tab).Vanishes bad value :=
  r1716_ok.vanishes tab_ready (by decide +kernel)

theorem r1720_vanishes :
    (tab.r1720.full K N tab).Vanishes bad value :=
  r1720_ok.vanishes tab_ready (by decide +kernel)

theorem r1721_vanishes :
    (tab.r1721.full K N tab).Vanishes bad value :=
  r1721_ok.vanishes tab_ready (by decide +kernel)

theorem r1723_vanishes :
    (tab.r1723.full K N tab).Vanishes bad value :=
  r1723_ok.vanishes tab_ready (by decide +kernel)

theorem r1724_vanishes :
    (tab.r1724.full K N tab).Vanishes bad value :=
  r1724_ok.vanishes tab_ready (by decide +kernel)

theorem r1725_vanishes :
    (tab.r1725.full K N tab).Vanishes bad value :=
  r1725_ok.vanishes tab_ready (by decide +kernel)

theorem r1726_vanishes :
    (tab.r1726.full K N tab).Vanishes bad value :=
  r1726_ok.vanishes tab_ready (by decide +kernel)

theorem r1731_vanishes :
    (tab.r1731.full K N tab).Vanishes bad value :=
  r1731_ok.vanishes tab_ready (by decide +kernel)

theorem r1732_vanishes :
    (tab.r1732.full K N tab).Vanishes bad value :=
  r1732_ok.vanishes tab_ready (by decide +kernel)

theorem r1735_vanishes :
    (tab.r1735.full K N tab).Vanishes bad value :=
  r1735_ok.vanishes tab_ready (by decide +kernel)

theorem r1736_vanishes :
    (tab.r1736.full K N tab).Vanishes bad value :=
  r1736_ok.vanishes tab_ready (by decide +kernel)

theorem r1737_vanishes :
    (tab.r1737.full K N tab).Vanishes bad value :=
  r1737_ok.vanishes tab_ready (by decide +kernel)

theorem r1738_vanishes :
    (tab.r1738.full K N tab).Vanishes bad value :=
  r1738_ok.vanishes tab_ready (by decide +kernel)

theorem r1739_vanishes :
    (tab.r1739.full K N tab).Vanishes bad value :=
  r1739_ok.vanishes tab_ready (by decide +kernel)

theorem r1744_vanishes :
    (tab.r1744.full K N tab).Vanishes bad value :=
  r1744_ok.vanishes tab_ready (by decide +kernel)

theorem r1745_vanishes :
    (tab.r1745.full K N tab).Vanishes bad value :=
  r1745_ok.vanishes tab_ready (by decide +kernel)

theorem r1748_vanishes :
    (tab.r1748.full K N tab).Vanishes bad value :=
  r1748_ok.vanishes tab_ready (by decide +kernel)

theorem r1749_vanishes :
    (tab.r1749.full K N tab).Vanishes bad value :=
  r1749_ok.vanishes tab_ready (by decide +kernel)

theorem r1750_vanishes :
    (tab.r1750.full K N tab).Vanishes bad value :=
  r1750_ok.vanishes tab_ready (by decide +kernel)

theorem r1751_vanishes :
    (tab.r1751.full K N tab).Vanishes bad value :=
  r1751_ok.vanishes tab_ready (by decide +kernel)

theorem r1752_vanishes :
    (tab.r1752.full K N tab).Vanishes bad value :=
  r1752_ok.vanishes tab_ready (by decide +kernel)

theorem r1753_vanishes :
    (tab.r1753.full K N tab).Vanishes bad value :=
  r1753_ok.vanishes tab_ready (by decide +kernel)

theorem r1757_vanishes :
    (tab.r1757.full K N tab).Vanishes bad value :=
  r1757_ok.vanishes tab_ready (by decide +kernel)

theorem r1760_vanishes :
    (tab.r1760.full K N tab).Vanishes bad value :=
  r1760_ok.vanishes tab_ready (by decide +kernel)

theorem r1761_vanishes :
    (tab.r1761.full K N tab).Vanishes bad value :=
  r1761_ok.vanishes tab_ready (by decide +kernel)

theorem r1762_vanishes :
    (tab.r1762.full K N tab).Vanishes bad value :=
  r1762_ok.vanishes tab_ready (by decide +kernel)

theorem r1763_vanishes :
    (tab.r1763.full K N tab).Vanishes bad value :=
  r1763_ok.vanishes tab_ready (by decide +kernel)

theorem r1764_vanishes :
    (tab.r1764.full K N tab).Vanishes bad value :=
  r1764_ok.vanishes tab_ready (by decide +kernel)

theorem r1765_vanishes :
    (tab.r1765.full K N tab).Vanishes bad value :=
  r1765_ok.vanishes tab_ready (by decide +kernel)

theorem r1766_vanishes :
    (tab.r1766.full K N tab).Vanishes bad value :=
  r1766_ok.vanishes tab_ready (by decide +kernel)

theorem r1771_vanishes :
    (tab.r1771.full K N tab).Vanishes bad value :=
  r1771_ok.vanishes tab_ready (by decide +kernel)

theorem r1772_vanishes :
    (tab.r1772.full K N tab).Vanishes bad value :=
  r1772_ok.vanishes tab_ready (by decide +kernel)

theorem r1775_vanishes :
    (tab.r1775.full K N tab).Vanishes bad value :=
  r1775_ok.vanishes tab_ready (by decide +kernel)

theorem r1783_vanishes :
    (tab.r1783.full K N tab).Vanishes bad value :=
  r1783_ok.vanishes tab_ready (by decide +kernel)

theorem r1787_vanishes :
    (tab.r1787.full K N tab).Vanishes bad value :=
  r1787_ok.vanishes tab_ready (by decide +kernel)

theorem r1792_vanishes :
    (tab.r1792.full K N tab).Vanishes bad value :=
  r1792_ok.vanishes tab_ready (by decide +kernel)

theorem r1800_vanishes :
    (tab.r1800.full K N tab).Vanishes bad value :=
  r1800_ok.vanishes tab_ready (by decide +kernel)

theorem r1804_vanishes :
    (tab.r1804.full K N tab).Vanishes bad value :=
  r1804_ok.vanishes tab_ready (by decide +kernel)

theorem r1807_vanishes :
    (tab.r1807.full K N tab).Vanishes bad value :=
  r1807_ok.vanishes tab_ready (by decide +kernel)

theorem r1808_vanishes :
    (tab.r1808.full K N tab).Vanishes bad value :=
  r1808_ok.vanishes tab_ready (by decide +kernel)

theorem r1809_vanishes :
    (tab.r1809.full K N tab).Vanishes bad value :=
  r1809_ok.vanishes tab_ready (by decide +kernel)

theorem r1810_vanishes :
    (tab.r1810.full K N tab).Vanishes bad value :=
  r1810_ok.vanishes tab_ready (by decide +kernel)

theorem r1811_vanishes :
    (tab.r1811.full K N tab).Vanishes bad value :=
  r1811_ok.vanishes tab_ready (by decide +kernel)

theorem r1812_vanishes :
    (tab.r1812.full K N tab).Vanishes bad value :=
  r1812_ok.vanishes tab_ready (by decide +kernel)

theorem r1815_vanishes :
    (tab.r1815.full K N tab).Vanishes bad value :=
  r1815_ok.vanishes tab_ready (by decide +kernel)

theorem r1816_vanishes :
    (tab.r1816.full K N tab).Vanishes bad value :=
  r1816_ok.vanishes tab_ready (by decide +kernel)

theorem r1817_vanishes :
    (tab.r1817.full K N tab).Vanishes bad value :=
  r1817_ok.vanishes tab_ready (by decide +kernel)

theorem r1820_vanishes :
    (tab.r1820.full K N tab).Vanishes bad value :=
  r1820_ok.vanishes tab_ready (by decide +kernel)

theorem r1822_vanishes :
    (tab.r1822.full K N tab).Vanishes bad value :=
  r1822_ok.vanishes tab_ready (by decide +kernel)

theorem r1823_vanishes :
    (tab.r1823.full K N tab).Vanishes bad value :=
  r1823_ok.vanishes tab_ready (by decide +kernel)

theorem r1824_vanishes :
    (tab.r1824.full K N tab).Vanishes bad value :=
  r1824_ok.vanishes tab_ready (by decide +kernel)

theorem r1825_vanishes :
    (tab.r1825.full K N tab).Vanishes bad value :=
  r1825_ok.vanishes tab_ready (by decide +kernel)

theorem r1836_vanishes :
    (tab.r1836.full K N tab).Vanishes bad value :=
  r1836_ok.vanishes tab_ready (by decide +kernel)

theorem r1838_vanishes :
    (tab.r1838.full K N tab).Vanishes bad value :=
  r1838_ok.vanishes tab_ready (by decide +kernel)

theorem r1842_vanishes :
    (tab.r1842.full K N tab).Vanishes bad value :=
  r1842_ok.vanishes tab_ready (by decide +kernel)

theorem r1843_vanishes :
    (tab.r1843.full K N tab).Vanishes bad value :=
  r1843_ok.vanishes tab_ready (by decide +kernel)

theorem r1848_vanishes :
    (tab.r1848.full K N tab).Vanishes bad value :=
  r1848_ok.vanishes tab_ready (by decide +kernel)

theorem r1849_vanishes :
    (tab.r1849.full K N tab).Vanishes bad value :=
  r1849_ok.vanishes tab_ready (by decide +kernel)

theorem r1850_vanishes :
    (tab.r1850.full K N tab).Vanishes bad value :=
  r1850_ok.vanishes tab_ready (by decide +kernel)

theorem r1852_vanishes :
    (tab.r1852.full K N tab).Vanishes bad value :=
  r1852_ok.vanishes tab_ready (by decide +kernel)

theorem r1853_vanishes :
    (tab.r1853.full K N tab).Vanishes bad value :=
  r1853_ok.vanishes tab_ready (by decide +kernel)

theorem r1855_vanishes :
    (tab.r1855.full K N tab).Vanishes bad value :=
  r1855_ok.vanishes tab_ready (by decide +kernel)

theorem r1857_vanishes :
    (tab.r1857.full K N tab).Vanishes bad value :=
  r1857_ok.vanishes tab_ready (by decide +kernel)

theorem r1858_vanishes :
    (tab.r1858.full K N tab).Vanishes bad value :=
  r1858_ok.vanishes tab_ready (by decide +kernel)

theorem r1860_vanishes :
    (tab.r1860.full K N tab).Vanishes bad value :=
  r1860_ok.vanishes tab_ready (by decide +kernel)

theorem r1861_vanishes :
    (tab.r1861.full K N tab).Vanishes bad value :=
  r1861_ok.vanishes tab_ready (by decide +kernel)

theorem r1862_vanishes :
    (tab.r1862.full K N tab).Vanishes bad value :=
  r1862_ok.vanishes tab_ready (by decide +kernel)

theorem r1865_vanishes :
    (tab.r1865.full K N tab).Vanishes bad value :=
  r1865_ok.vanishes tab_ready (by decide +kernel)

theorem r1866_vanishes :
    (tab.r1866.full K N tab).Vanishes bad value :=
  r1866_ok.vanishes tab_ready (by decide +kernel)

theorem r1867_vanishes :
    (tab.r1867.full K N tab).Vanishes bad value :=
  r1867_ok.vanishes tab_ready (by decide +kernel)

theorem r1869_vanishes :
    (tab.r1869.full K N tab).Vanishes bad value :=
  r1869_ok.vanishes tab_ready (by decide +kernel)

theorem r1870_vanishes :
    (tab.r1870.full K N tab).Vanishes bad value :=
  r1870_ok.vanishes tab_ready (by decide +kernel)

theorem r1871_vanishes :
    (tab.r1871.full K N tab).Vanishes bad value :=
  r1871_ok.vanishes tab_ready (by decide +kernel)

theorem r1872_vanishes :
    (tab.r1872.full K N tab).Vanishes bad value :=
  r1872_ok.vanishes tab_ready (by decide +kernel)

theorem r1873_vanishes :
    (tab.r1873.full K N tab).Vanishes bad value :=
  r1873_ok.vanishes tab_ready (by decide +kernel)

theorem r1874_vanishes :
    (tab.r1874.full K N tab).Vanishes bad value :=
  r1874_ok.vanishes tab_ready (by decide +kernel)

theorem r1875_vanishes :
    (tab.r1875.full K N tab).Vanishes bad value :=
  r1875_ok.vanishes tab_ready (by decide +kernel)

theorem r1879_vanishes :
    (tab.r1879.full K N tab).Vanishes bad value :=
  r1879_ok.vanishes tab_ready (by decide +kernel)

theorem r1880_vanishes :
    (tab.r1880.full K N tab).Vanishes bad value :=
  r1880_ok.vanishes tab_ready (by decide +kernel)

theorem r1882_vanishes :
    (tab.r1882.full K N tab).Vanishes bad value :=
  r1882_ok.vanishes tab_ready (by decide +kernel)

theorem r1883_vanishes :
    (tab.r1883.full K N tab).Vanishes bad value :=
  r1883_ok.vanishes tab_ready (by decide +kernel)

theorem r1884_vanishes :
    (tab.r1884.full K N tab).Vanishes bad value :=
  r1884_ok.vanishes tab_ready (by decide +kernel)

theorem r1885_vanishes :
    (tab.r1885.full K N tab).Vanishes bad value :=
  r1885_ok.vanishes tab_ready (by decide +kernel)

theorem r1886_vanishes :
    (tab.r1886.full K N tab).Vanishes bad value :=
  r1886_ok.vanishes tab_ready (by decide +kernel)

theorem r1887_vanishes :
    (tab.r1887.full K N tab).Vanishes bad value :=
  r1887_ok.vanishes tab_ready (by decide +kernel)

theorem r1888_vanishes :
    (tab.r1888.full K N tab).Vanishes bad value :=
  r1888_ok.vanishes tab_ready (by decide +kernel)

theorem r1889_vanishes :
    (tab.r1889.full K N tab).Vanishes bad value :=
  r1889_ok.vanishes tab_ready (by decide +kernel)

theorem r1890_vanishes :
    (tab.r1890.full K N tab).Vanishes bad value :=
  r1890_ok.vanishes tab_ready (by decide +kernel)

theorem r1891_vanishes :
    (tab.r1891.full K N tab).Vanishes bad value :=
  r1891_ok.vanishes tab_ready (by decide +kernel)

theorem r1892_vanishes :
    (tab.r1892.full K N tab).Vanishes bad value :=
  r1892_ok.vanishes tab_ready (by decide +kernel)

theorem r1893_vanishes :
    (tab.r1893.full K N tab).Vanishes bad value :=
  r1893_ok.vanishes tab_ready (by decide +kernel)

theorem r1894_vanishes :
    (tab.r1894.full K N tab).Vanishes bad value :=
  r1894_ok.vanishes tab_ready (by decide +kernel)

theorem r1895_vanishes :
    (tab.r1895.full K N tab).Vanishes bad value :=
  r1895_ok.vanishes tab_ready (by decide +kernel)

theorem r1897_vanishes :
    (tab.r1897.full K N tab).Vanishes bad value :=
  r1897_ok.vanishes tab_ready (by decide +kernel)

theorem r1898_vanishes :
    (tab.r1898.full K N tab).Vanishes bad value :=
  r1898_ok.vanishes tab_ready (by decide +kernel)

theorem r1899_vanishes :
    (tab.r1899.full K N tab).Vanishes bad value :=
  r1899_ok.vanishes tab_ready (by decide +kernel)

theorem r1900_vanishes :
    (tab.r1900.full K N tab).Vanishes bad value :=
  r1900_ok.vanishes tab_ready (by decide +kernel)

theorem r1901_vanishes :
    (tab.r1901.full K N tab).Vanishes bad value :=
  r1901_ok.vanishes tab_ready (by decide +kernel)

theorem r1902_vanishes :
    (tab.r1902.full K N tab).Vanishes bad value :=
  r1902_ok.vanishes tab_ready (by decide +kernel)

theorem r1903_vanishes :
    (tab.r1903.full K N tab).Vanishes bad value :=
  r1903_ok.vanishes tab_ready (by decide +kernel)

theorem r1904_vanishes :
    (tab.r1904.full K N tab).Vanishes bad value :=
  r1904_ok.vanishes tab_ready (by decide +kernel)

theorem r1905_vanishes :
    (tab.r1905.full K N tab).Vanishes bad value :=
  r1905_ok.vanishes tab_ready (by decide +kernel)

theorem r1906_vanishes :
    (tab.r1906.full K N tab).Vanishes bad value :=
  r1906_ok.vanishes tab_ready (by decide +kernel)

theorem r1907_vanishes :
    (tab.r1907.full K N tab).Vanishes bad value :=
  r1907_ok.vanishes tab_ready (by decide +kernel)

theorem r1908_vanishes :
    (tab.r1908.full K N tab).Vanishes bad value :=
  r1908_ok.vanishes tab_ready (by decide +kernel)

theorem r1909_vanishes :
    (tab.r1909.full K N tab).Vanishes bad value :=
  r1909_ok.vanishes tab_ready (by decide +kernel)

theorem r1910_vanishes :
    (tab.r1910.full K N tab).Vanishes bad value :=
  r1910_ok.vanishes tab_ready (by decide +kernel)

theorem r1912_vanishes :
    (tab.r1912.full K N tab).Vanishes bad value :=
  r1912_ok.vanishes tab_ready (by decide +kernel)

theorem r1914_vanishes :
    (tab.r1914.full K N tab).Vanishes bad value :=
  r1914_ok.vanishes tab_ready (by decide +kernel)

theorem r1915_vanishes :
    (tab.r1915.full K N tab).Vanishes bad value :=
  r1915_ok.vanishes tab_ready (by decide +kernel)

theorem r1916_vanishes :
    (tab.r1916.full K N tab).Vanishes bad value :=
  r1916_ok.vanishes tab_ready (by decide +kernel)

theorem r1917_vanishes :
    (tab.r1917.full K N tab).Vanishes bad value :=
  r1917_ok.vanishes tab_ready (by decide +kernel)

theorem r1918_vanishes :
    (tab.r1918.full K N tab).Vanishes bad value :=
  r1918_ok.vanishes tab_ready (by decide +kernel)

theorem r1919_vanishes :
    (tab.r1919.full K N tab).Vanishes bad value :=
  r1919_ok.vanishes tab_ready (by decide +kernel)

theorem r1920_vanishes :
    (tab.r1920.full K N tab).Vanishes bad value :=
  r1920_ok.vanishes tab_ready (by decide +kernel)

theorem r1926_vanishes :
    (tab.r1926.full K N tab).Vanishes bad value :=
  r1926_ok.vanishes tab_ready (by decide +kernel)

theorem r1927_vanishes :
    (tab.r1927.full K N tab).Vanishes bad value :=
  r1927_ok.vanishes tab_ready (by decide +kernel)

theorem r1928_vanishes :
    (tab.r1928.full K N tab).Vanishes bad value :=
  r1928_ok.vanishes tab_ready (by decide +kernel)

theorem r1932_vanishes :
    (tab.r1932.full K N tab).Vanishes bad value :=
  r1932_ok.vanishes tab_ready (by decide +kernel)

theorem r1933_vanishes :
    (tab.r1933.full K N tab).Vanishes bad value :=
  r1933_ok.vanishes tab_ready (by decide +kernel)

theorem r1937_vanishes :
    (tab.r1937.full K N tab).Vanishes bad value :=
  r1937_ok.vanishes tab_ready (by decide +kernel)

theorem r1939_vanishes :
    (tab.r1939.full K N tab).Vanishes bad value :=
  r1939_ok.vanishes tab_ready (by decide +kernel)

theorem r1942_vanishes :
    (tab.r1942.full K N tab).Vanishes bad value :=
  r1942_ok.vanishes tab_ready (by decide +kernel)

theorem r1951_vanishes :
    (tab.r1951.full K N tab).Vanishes bad value :=
  r1951_ok.vanishes tab_ready (by decide +kernel)

theorem r1957_vanishes :
    (tab.r1957.full K N tab).Vanishes bad value :=
  r1957_ok.vanishes tab_ready (by decide +kernel)

theorem r1958_vanishes :
    (tab.r1958.full K N tab).Vanishes bad value :=
  r1958_ok.vanishes tab_ready (by decide +kernel)

theorem r1960_vanishes :
    (tab.r1960.full K N tab).Vanishes bad value :=
  r1960_ok.vanishes tab_ready (by decide +kernel)

theorem r1961_vanishes :
    (tab.r1961.full K N tab).Vanishes bad value :=
  r1961_ok.vanishes tab_ready (by decide +kernel)

theorem r1962_vanishes :
    (tab.r1962.full K N tab).Vanishes bad value :=
  r1962_ok.vanishes tab_ready (by decide +kernel)

theorem r1963_vanishes :
    (tab.r1963.full K N tab).Vanishes bad value :=
  r1963_ok.vanishes tab_ready (by decide +kernel)

theorem r1964_vanishes :
    (tab.r1964.full K N tab).Vanishes bad value :=
  r1964_ok.vanishes tab_ready (by decide +kernel)

theorem r1965_vanishes :
    (tab.r1965.full K N tab).Vanishes bad value :=
  r1965_ok.vanishes tab_ready (by decide +kernel)

theorem r1975_vanishes :
    (tab.r1975.full K N tab).Vanishes bad value :=
  r1975_ok.vanishes tab_ready (by decide +kernel)

theorem r1979_vanishes :
    (tab.r1979.full K N tab).Vanishes bad value :=
  r1979_ok.vanishes tab_ready (by decide +kernel)

theorem r1980_vanishes :
    (tab.r1980.full K N tab).Vanishes bad value :=
  r1980_ok.vanishes tab_ready (by decide +kernel)

theorem r1991_vanishes :
    (tab.r1991.full K N tab).Vanishes bad value :=
  r1991_ok.vanishes tab_ready (by decide +kernel)

theorem r2000_vanishes :
    (tab.r2000.full K N tab).Vanishes bad value :=
  r2000_ok.vanishes tab_ready (by decide +kernel)

theorem r2002_vanishes :
    (tab.r2002.full K N tab).Vanishes bad value :=
  r2002_ok.vanishes tab_ready (by decide +kernel)

theorem r2003_vanishes :
    (tab.r2003.full K N tab).Vanishes bad value :=
  r2003_ok.vanishes tab_ready (by decide +kernel)

theorem r2004_vanishes :
    (tab.r2004.full K N tab).Vanishes bad value :=
  r2004_ok.vanishes tab_ready (by decide +kernel)

theorem r2005_vanishes :
    (tab.r2005.full K N tab).Vanishes bad value :=
  r2005_ok.vanishes tab_ready (by decide +kernel)

theorem r2006_vanishes :
    (tab.r2006.full K N tab).Vanishes bad value :=
  r2006_ok.vanishes tab_ready (by decide +kernel)

theorem r2007_vanishes :
    (tab.r2007.full K N tab).Vanishes bad value :=
  r2007_ok.vanishes tab_ready (by decide +kernel)

theorem r2008_vanishes :
    (tab.r2008.full K N tab).Vanishes bad value :=
  r2008_ok.vanishes tab_ready (by decide +kernel)

theorem r2009_vanishes :
    (tab.r2009.full K N tab).Vanishes bad value :=
  r2009_ok.vanishes tab_ready (by decide +kernel)

theorem r2010_vanishes :
    (tab.r2010.full K N tab).Vanishes bad value :=
  r2010_ok.vanishes tab_ready (by decide +kernel)

theorem r2011_vanishes :
    (tab.r2011.full K N tab).Vanishes bad value :=
  r2011_ok.vanishes tab_ready (by decide +kernel)

theorem r2012_vanishes :
    (tab.r2012.full K N tab).Vanishes bad value :=
  r2012_ok.vanishes tab_ready (by decide +kernel)

theorem r2013_vanishes :
    (tab.r2013.full K N tab).Vanishes bad value :=
  r2013_ok.vanishes tab_ready (by decide +kernel)

theorem r2014_vanishes :
    (tab.r2014.full K N tab).Vanishes bad value :=
  r2014_ok.vanishes tab_ready (by decide +kernel)

theorem r2015_vanishes :
    (tab.r2015.full K N tab).Vanishes bad value :=
  r2015_ok.vanishes tab_ready (by decide +kernel)

theorem r2016_vanishes :
    (tab.r2016.full K N tab).Vanishes bad value :=
  r2016_ok.vanishes tab_ready (by decide +kernel)

theorem r2017_vanishes :
    (tab.r2017.full K N tab).Vanishes bad value :=
  r2017_ok.vanishes tab_ready (by decide +kernel)

theorem r2019_vanishes :
    (tab.r2019.full K N tab).Vanishes bad value :=
  r2019_ok.vanishes tab_ready (by decide +kernel)

theorem r2020_vanishes :
    (tab.r2020.full K N tab).Vanishes bad value :=
  r2020_ok.vanishes tab_ready (by decide +kernel)

theorem r2021_vanishes :
    (tab.r2021.full K N tab).Vanishes bad value :=
  r2021_ok.vanishes tab_ready (by decide +kernel)

theorem r2022_vanishes :
    (tab.r2022.full K N tab).Vanishes bad value :=
  r2022_ok.vanishes tab_ready (by decide +kernel)

theorem r2023_vanishes :
    (tab.r2023.full K N tab).Vanishes bad value :=
  r2023_ok.vanishes tab_ready (by decide +kernel)

theorem r2024_vanishes :
    (tab.r2024.full K N tab).Vanishes bad value :=
  r2024_ok.vanishes tab_ready (by decide +kernel)

theorem r2025_vanishes :
    (tab.r2025.full K N tab).Vanishes bad value :=
  r2025_ok.vanishes tab_ready (by decide +kernel)

theorem r2026_vanishes :
    (tab.r2026.full K N tab).Vanishes bad value :=
  r2026_ok.vanishes tab_ready (by decide +kernel)

theorem r2027_vanishes :
    (tab.r2027.full K N tab).Vanishes bad value :=
  r2027_ok.vanishes tab_ready (by decide +kernel)

theorem r2028_vanishes :
    (tab.r2028.full K N tab).Vanishes bad value :=
  r2028_ok.vanishes tab_ready (by decide +kernel)

theorem r2029_vanishes :
    (tab.r2029.full K N tab).Vanishes bad value :=
  r2029_ok.vanishes tab_ready (by decide +kernel)

theorem r2030_vanishes :
    (tab.r2030.full K N tab).Vanishes bad value :=
  r2030_ok.vanishes tab_ready (by decide +kernel)

theorem r2031_vanishes :
    (tab.r2031.full K N tab).Vanishes bad value :=
  r2031_ok.vanishes tab_ready (by decide +kernel)

theorem r2032_vanishes :
    (tab.r2032.full K N tab).Vanishes bad value :=
  r2032_ok.vanishes tab_ready (by decide +kernel)

theorem r2033_vanishes :
    (tab.r2033.full K N tab).Vanishes bad value :=
  r2033_ok.vanishes tab_ready (by decide +kernel)

theorem r2034_vanishes :
    (tab.r2034.full K N tab).Vanishes bad value :=
  r2034_ok.vanishes tab_ready (by decide +kernel)

theorem r2035_vanishes :
    (tab.r2035.full K N tab).Vanishes bad value :=
  r2035_ok.vanishes tab_ready (by decide +kernel)

theorem r2036_vanishes :
    (tab.r2036.full K N tab).Vanishes bad value :=
  r2036_ok.vanishes tab_ready (by decide +kernel)

theorem r2037_vanishes :
    (tab.r2037.full K N tab).Vanishes bad value :=
  r2037_ok.vanishes tab_ready (by decide +kernel)

theorem r2038_vanishes :
    (tab.r2038.full K N tab).Vanishes bad value :=
  r2038_ok.vanishes tab_ready (by decide +kernel)

theorem r2039_vanishes :
    (tab.r2039.full K N tab).Vanishes bad value :=
  r2039_ok.vanishes tab_ready (by decide +kernel)

theorem r2040_vanishes :
    (tab.r2040.full K N tab).Vanishes bad value :=
  r2040_ok.vanishes tab_ready (by decide +kernel)

theorem r2041_vanishes :
    (tab.r2041.full K N tab).Vanishes bad value :=
  r2041_ok.vanishes tab_ready (by decide +kernel)

theorem r2043_vanishes :
    (tab.r2043.full K N tab).Vanishes bad value :=
  r2043_ok.vanishes tab_ready (by decide +kernel)

theorem r2044_vanishes :
    (tab.r2044.full K N tab).Vanishes bad value :=
  r2044_ok.vanishes tab_ready (by decide +kernel)

theorem r2045_vanishes :
    (tab.r2045.full K N tab).Vanishes bad value :=
  r2045_ok.vanishes tab_ready (by decide +kernel)

theorem r2046_vanishes :
    (tab.r2046.full K N tab).Vanishes bad value :=
  r2046_ok.vanishes tab_ready (by decide +kernel)

theorem r2047_vanishes :
    (tab.r2047.full K N tab).Vanishes bad value :=
  r2047_ok.vanishes tab_ready (by decide +kernel)

theorem r2048_vanishes :
    (tab.r2048.full K N tab).Vanishes bad value :=
  r2048_ok.vanishes tab_ready (by decide +kernel)

theorem r2053_vanishes :
    (tab.r2053.full K N tab).Vanishes bad value :=
  r2053_ok.vanishes tab_ready (by decide +kernel)

theorem r2054_vanishes :
    (tab.r2054.full K N tab).Vanishes bad value :=
  r2054_ok.vanishes tab_ready (by decide +kernel)

theorem r2055_vanishes :
    (tab.r2055.full K N tab).Vanishes bad value :=
  r2055_ok.vanishes tab_ready (by decide +kernel)

theorem r2057_vanishes :
    (tab.r2057.full K N tab).Vanishes bad value :=
  r2057_ok.vanishes tab_ready (by decide +kernel)

theorem r2058_vanishes :
    (tab.r2058.full K N tab).Vanishes bad value :=
  r2058_ok.vanishes tab_ready (by decide +kernel)

theorem r2059_vanishes :
    (tab.r2059.full K N tab).Vanishes bad value :=
  r2059_ok.vanishes tab_ready (by decide +kernel)

theorem r2060_vanishes :
    (tab.r2060.full K N tab).Vanishes bad value :=
  r2060_ok.vanishes tab_ready (by decide +kernel)

theorem r2061_vanishes :
    (tab.r2061.full K N tab).Vanishes bad value :=
  r2061_ok.vanishes tab_ready (by decide +kernel)

theorem r2062_vanishes :
    (tab.r2062.full K N tab).Vanishes bad value :=
  r2062_ok.vanishes tab_ready (by decide +kernel)

theorem r2065_vanishes :
    (tab.r2065.full K N tab).Vanishes bad value :=
  r2065_ok.vanishes tab_ready (by decide +kernel)

theorem r2067_vanishes :
    (tab.r2067.full K N tab).Vanishes bad value :=
  r2067_ok.vanishes tab_ready (by decide +kernel)

theorem r2068_vanishes :
    (tab.r2068.full K N tab).Vanishes bad value :=
  r2068_ok.vanishes tab_ready (by decide +kernel)

theorem r2069_vanishes :
    (tab.r2069.full K N tab).Vanishes bad value :=
  r2069_ok.vanishes tab_ready (by decide +kernel)

theorem r2071_vanishes :
    (tab.r2071.full K N tab).Vanishes bad value :=
  r2071_ok.vanishes tab_ready (by decide +kernel)

theorem r2072_vanishes :
    (tab.r2072.full K N tab).Vanishes bad value :=
  r2072_ok.vanishes tab_ready (by decide +kernel)

theorem r2073_vanishes :
    (tab.r2073.full K N tab).Vanishes bad value :=
  r2073_ok.vanishes tab_ready (by decide +kernel)

theorem r2077_vanishes :
    (tab.r2077.full K N tab).Vanishes bad value :=
  r2077_ok.vanishes tab_ready (by decide +kernel)

theorem r2080_vanishes :
    (tab.r2080.full K N tab).Vanishes bad value :=
  r2080_ok.vanishes tab_ready (by decide +kernel)

theorem r2081_vanishes :
    (tab.r2081.full K N tab).Vanishes bad value :=
  r2081_ok.vanishes tab_ready (by decide +kernel)

theorem r2082_vanishes :
    (tab.r2082.full K N tab).Vanishes bad value :=
  r2082_ok.vanishes tab_ready (by decide +kernel)

theorem r2083_vanishes :
    (tab.r2083.full K N tab).Vanishes bad value :=
  r2083_ok.vanishes tab_ready (by decide +kernel)

theorem r2085_vanishes :
    (tab.r2085.full K N tab).Vanishes bad value :=
  r2085_ok.vanishes tab_ready (by decide +kernel)

theorem r2086_vanishes :
    (tab.r2086.full K N tab).Vanishes bad value :=
  r2086_ok.vanishes tab_ready (by decide +kernel)

theorem r2087_vanishes :
    (tab.r2087.full K N tab).Vanishes bad value :=
  r2087_ok.vanishes tab_ready (by decide +kernel)

theorem r2088_vanishes :
    (tab.r2088.full K N tab).Vanishes bad value :=
  r2088_ok.vanishes tab_ready (by decide +kernel)

theorem r2089_vanishes :
    (tab.r2089.full K N tab).Vanishes bad value :=
  r2089_ok.vanishes tab_ready (by decide +kernel)

theorem r2090_vanishes :
    (tab.r2090.full K N tab).Vanishes bad value :=
  r2090_ok.vanishes tab_ready (by decide +kernel)

theorem r2091_vanishes :
    (tab.r2091.full K N tab).Vanishes bad value :=
  r2091_ok.vanishes tab_ready (by decide +kernel)

theorem r2092_vanishes :
    (tab.r2092.full K N tab).Vanishes bad value :=
  r2092_ok.vanishes tab_ready (by decide +kernel)

theorem r2093_vanishes :
    (tab.r2093.full K N tab).Vanishes bad value :=
  r2093_ok.vanishes tab_ready (by decide +kernel)

theorem r2094_vanishes :
    (tab.r2094.full K N tab).Vanishes bad value :=
  r2094_ok.vanishes tab_ready (by decide +kernel)

theorem r2095_vanishes :
    (tab.r2095.full K N tab).Vanishes bad value :=
  r2095_ok.vanishes tab_ready (by decide +kernel)

theorem r2096_vanishes :
    (tab.r2096.full K N tab).Vanishes bad value :=
  r2096_ok.vanishes tab_ready (by decide +kernel)

theorem r2097_vanishes :
    (tab.r2097.full K N tab).Vanishes bad value :=
  r2097_ok.vanishes tab_ready (by decide +kernel)

theorem r2098_vanishes :
    (tab.r2098.full K N tab).Vanishes bad value :=
  r2098_ok.vanishes tab_ready (by decide +kernel)

theorem r2099_vanishes :
    (tab.r2099.full K N tab).Vanishes bad value :=
  r2099_ok.vanishes tab_ready (by decide +kernel)

theorem r2100_vanishes :
    (tab.r2100.full K N tab).Vanishes bad value :=
  r2100_ok.vanishes tab_ready (by decide +kernel)

theorem r2101_vanishes :
    (tab.r2101.full K N tab).Vanishes bad value :=
  r2101_ok.vanishes tab_ready (by decide +kernel)

theorem r2102_vanishes :
    (tab.r2102.full K N tab).Vanishes bad value :=
  r2102_ok.vanishes tab_ready (by decide +kernel)

theorem r2103_vanishes :
    (tab.r2103.full K N tab).Vanishes bad value :=
  r2103_ok.vanishes tab_ready (by decide +kernel)

theorem r2104_vanishes :
    (tab.r2104.full K N tab).Vanishes bad value :=
  r2104_ok.vanishes tab_ready (by decide +kernel)

theorem r2106_vanishes :
    (tab.r2106.full K N tab).Vanishes bad value :=
  r2106_ok.vanishes tab_ready (by decide +kernel)

theorem r2108_vanishes :
    (tab.r2108.full K N tab).Vanishes bad value :=
  r2108_ok.vanishes tab_ready (by decide +kernel)

theorem r2110_vanishes :
    (tab.r2110.full K N tab).Vanishes bad value :=
  r2110_ok.vanishes tab_ready (by decide +kernel)

theorem r2111_vanishes :
    (tab.r2111.full K N tab).Vanishes bad value :=
  r2111_ok.vanishes tab_ready (by decide +kernel)

theorem r2113_vanishes :
    (tab.r2113.full K N tab).Vanishes bad value :=
  r2113_ok.vanishes tab_ready (by decide +kernel)

theorem r2115_vanishes :
    (tab.r2115.full K N tab).Vanishes bad value :=
  r2115_ok.vanishes tab_ready (by decide +kernel)

theorem r2116_vanishes :
    (tab.r2116.full K N tab).Vanishes bad value :=
  r2116_ok.vanishes tab_ready (by decide +kernel)

theorem r2117_vanishes :
    (tab.r2117.full K N tab).Vanishes bad value :=
  r2117_ok.vanishes tab_ready (by decide +kernel)

theorem r2118_vanishes :
    (tab.r2118.full K N tab).Vanishes bad value :=
  r2118_ok.vanishes tab_ready (by decide +kernel)

theorem r2119_vanishes :
    (tab.r2119.full K N tab).Vanishes bad value :=
  r2119_ok.vanishes tab_ready (by decide +kernel)

theorem r2120_vanishes :
    (tab.r2120.full K N tab).Vanishes bad value :=
  r2120_ok.vanishes tab_ready (by decide +kernel)

theorem r2123_vanishes :
    (tab.r2123.full K N tab).Vanishes bad value :=
  r2123_ok.vanishes tab_ready (by decide +kernel)

theorem r2124_vanishes :
    (tab.r2124.full K N tab).Vanishes bad value :=
  r2124_ok.vanishes tab_ready (by decide +kernel)

theorem r2125_vanishes :
    (tab.r2125.full K N tab).Vanishes bad value :=
  r2125_ok.vanishes tab_ready (by decide +kernel)

theorem r2126_vanishes :
    (tab.r2126.full K N tab).Vanishes bad value :=
  r2126_ok.vanishes tab_ready (by decide +kernel)

theorem r2127_vanishes :
    (tab.r2127.full K N tab).Vanishes bad value :=
  r2127_ok.vanishes tab_ready (by decide +kernel)

theorem r2128_vanishes :
    (tab.r2128.full K N tab).Vanishes bad value :=
  r2128_ok.vanishes tab_ready (by decide +kernel)

theorem r2129_vanishes :
    (tab.r2129.full K N tab).Vanishes bad value :=
  r2129_ok.vanishes tab_ready (by decide +kernel)

theorem r2130_vanishes :
    (tab.r2130.full K N tab).Vanishes bad value :=
  r2130_ok.vanishes tab_ready (by decide +kernel)

theorem r2131_vanishes :
    (tab.r2131.full K N tab).Vanishes bad value :=
  r2131_ok.vanishes tab_ready (by decide +kernel)

theorem r2132_vanishes :
    (tab.r2132.full K N tab).Vanishes bad value :=
  r2132_ok.vanishes tab_ready (by decide +kernel)

theorem r2133_vanishes :
    (tab.r2133.full K N tab).Vanishes bad value :=
  r2133_ok.vanishes tab_ready (by decide +kernel)

theorem r2134_vanishes :
    (tab.r2134.full K N tab).Vanishes bad value :=
  r2134_ok.vanishes tab_ready (by decide +kernel)

theorem r2135_vanishes :
    (tab.r2135.full K N tab).Vanishes bad value :=
  r2135_ok.vanishes tab_ready (by decide +kernel)

end QED.FourLoop.LoopC.NumC.System
