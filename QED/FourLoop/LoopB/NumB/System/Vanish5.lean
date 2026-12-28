/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Ready
public import QED.FourLoop.LoopB.NumB.System.Rows11
public import QED.FourLoop.LoopB.NumB.System.Rows12
public import QED.FourLoop.LoopB.NumB.System.Rows13
public import QED.FourLoop.LoopB.NumB.System.Rows14

/-!
# The relations of the certificates at `d = 4`, part 5

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

theorem r1961_vanishes : (tab.r1961.full K N tab).Vanishes bad value :=
  r1961_ok.vanishes tab_ready (by decide +kernel)

theorem r1962_vanishes : (tab.r1962.full K N tab).Vanishes bad value :=
  r1962_ok.vanishes tab_ready (by decide +kernel)

theorem r1964_vanishes : (tab.r1964.full K N tab).Vanishes bad value :=
  r1964_ok.vanishes tab_ready (by decide +kernel)

theorem r1966_vanishes : (tab.r1966.full K N tab).Vanishes bad value :=
  r1966_ok.vanishes tab_ready (by decide +kernel)

theorem r1967_vanishes : (tab.r1967.full K N tab).Vanishes bad value :=
  r1967_ok.vanishes tab_ready (by decide +kernel)

theorem r1968_vanishes : (tab.r1968.full K N tab).Vanishes bad value :=
  r1968_ok.vanishes tab_ready (by decide +kernel)

theorem r1970_vanishes : (tab.r1970.full K N tab).Vanishes bad value :=
  r1970_ok.vanishes tab_ready (by decide +kernel)

theorem r1971_vanishes : (tab.r1971.full K N tab).Vanishes bad value :=
  r1971_ok.vanishes tab_ready (by decide +kernel)

theorem r1972_vanishes : (tab.r1972.full K N tab).Vanishes bad value :=
  r1972_ok.vanishes tab_ready (by decide +kernel)

theorem r1973_vanishes : (tab.r1973.full K N tab).Vanishes bad value :=
  r1973_ok.vanishes tab_ready (by decide +kernel)

theorem r1974_vanishes : (tab.r1974.full K N tab).Vanishes bad value :=
  r1974_ok.vanishes tab_ready (by decide +kernel)

theorem r1975_vanishes : (tab.r1975.full K N tab).Vanishes bad value :=
  r1975_ok.vanishes tab_ready (by decide +kernel)

theorem r1976_vanishes : (tab.r1976.full K N tab).Vanishes bad value :=
  r1976_ok.vanishes tab_ready (by decide +kernel)

theorem r1977_vanishes : (tab.r1977.full K N tab).Vanishes bad value :=
  r1977_ok.vanishes tab_ready (by decide +kernel)

theorem r1979_vanishes : (tab.r1979.full K N tab).Vanishes bad value :=
  r1979_ok.vanishes tab_ready (by decide +kernel)

theorem r1980_vanishes : (tab.r1980.full K N tab).Vanishes bad value :=
  r1980_ok.vanishes tab_ready (by decide +kernel)

theorem r1981_vanishes : (tab.r1981.full K N tab).Vanishes bad value :=
  r1981_ok.vanishes tab_ready (by decide +kernel)

theorem r1982_vanishes : (tab.r1982.full K N tab).Vanishes bad value :=
  r1982_ok.vanishes tab_ready (by decide +kernel)

theorem r1983_vanishes : (tab.r1983.full K N tab).Vanishes bad value :=
  r1983_ok.vanishes tab_ready (by decide +kernel)

theorem r1984_vanishes : (tab.r1984.full K N tab).Vanishes bad value :=
  r1984_ok.vanishes tab_ready (by decide +kernel)

theorem r1985_vanishes : (tab.r1985.full K N tab).Vanishes bad value :=
  r1985_ok.vanishes tab_ready (by decide +kernel)

theorem r1986_vanishes : (tab.r1986.full K N tab).Vanishes bad value :=
  r1986_ok.vanishes tab_ready (by decide +kernel)

theorem r1987_vanishes : (tab.r1987.full K N tab).Vanishes bad value :=
  r1987_ok.vanishes tab_ready (by decide +kernel)

theorem r1988_vanishes : (tab.r1988.full K N tab).Vanishes bad value :=
  r1988_ok.vanishes tab_ready (by decide +kernel)

theorem r1989_vanishes : (tab.r1989.full K N tab).Vanishes bad value :=
  r1989_ok.vanishes tab_ready (by decide +kernel)

theorem r1990_vanishes : (tab.r1990.full K N tab).Vanishes bad value :=
  r1990_ok.vanishes tab_ready (by decide +kernel)

theorem r1991_vanishes : (tab.r1991.full K N tab).Vanishes bad value :=
  r1991_ok.vanishes tab_ready (by decide +kernel)

theorem r1992_vanishes : (tab.r1992.full K N tab).Vanishes bad value :=
  r1992_ok.vanishes tab_ready (by decide +kernel)

theorem r1993_vanishes : (tab.r1993.full K N tab).Vanishes bad value :=
  r1993_ok.vanishes tab_ready (by decide +kernel)

theorem r1994_vanishes : (tab.r1994.full K N tab).Vanishes bad value :=
  r1994_ok.vanishes tab_ready (by decide +kernel)

theorem r1995_vanishes : (tab.r1995.full K N tab).Vanishes bad value :=
  r1995_ok.vanishes tab_ready (by decide +kernel)

theorem r1996_vanishes : (tab.r1996.full K N tab).Vanishes bad value :=
  r1996_ok.vanishes tab_ready (by decide +kernel)

theorem r1997_vanishes : (tab.r1997.full K N tab).Vanishes bad value :=
  r1997_ok.vanishes tab_ready (by decide +kernel)

theorem r1999_vanishes : (tab.r1999.full K N tab).Vanishes bad value :=
  r1999_ok.vanishes tab_ready (by decide +kernel)

theorem r2001_vanishes : (tab.r2001.full K N tab).Vanishes bad value :=
  r2001_ok.vanishes tab_ready (by decide +kernel)

theorem r2003_vanishes : (tab.r2003.full K N tab).Vanishes bad value :=
  r2003_ok.vanishes tab_ready (by decide +kernel)

theorem r2004_vanishes : (tab.r2004.full K N tab).Vanishes bad value :=
  r2004_ok.vanishes tab_ready (by decide +kernel)

theorem r2005_vanishes : (tab.r2005.full K N tab).Vanishes bad value :=
  r2005_ok.vanishes tab_ready (by decide +kernel)

theorem r2006_vanishes : (tab.r2006.full K N tab).Vanishes bad value :=
  r2006_ok.vanishes tab_ready (by decide +kernel)

theorem r2007_vanishes : (tab.r2007.full K N tab).Vanishes bad value :=
  r2007_ok.vanishes tab_ready (by decide +kernel)

theorem r2008_vanishes : (tab.r2008.full K N tab).Vanishes bad value :=
  r2008_ok.vanishes tab_ready (by decide +kernel)

theorem r2009_vanishes : (tab.r2009.full K N tab).Vanishes bad value :=
  r2009_ok.vanishes tab_ready (by decide +kernel)

theorem r2010_vanishes : (tab.r2010.full K N tab).Vanishes bad value :=
  r2010_ok.vanishes tab_ready (by decide +kernel)

theorem r2011_vanishes : (tab.r2011.full K N tab).Vanishes bad value :=
  r2011_ok.vanishes tab_ready (by decide +kernel)

theorem r2014_vanishes : (tab.r2014.full K N tab).Vanishes bad value :=
  r2014_ok.vanishes tab_ready (by decide +kernel)

theorem r2015_vanishes : (tab.r2015.full K N tab).Vanishes bad value :=
  r2015_ok.vanishes tab_ready (by decide +kernel)

theorem r2016_vanishes : (tab.r2016.full K N tab).Vanishes bad value :=
  r2016_ok.vanishes tab_ready (by decide +kernel)

theorem r2017_vanishes : (tab.r2017.full K N tab).Vanishes bad value :=
  r2017_ok.vanishes tab_ready (by decide +kernel)

theorem r2018_vanishes : (tab.r2018.full K N tab).Vanishes bad value :=
  r2018_ok.vanishes tab_ready (by decide +kernel)

theorem r2019_vanishes : (tab.r2019.full K N tab).Vanishes bad value :=
  r2019_ok.vanishes tab_ready (by decide +kernel)

theorem r2020_vanishes : (tab.r2020.full K N tab).Vanishes bad value :=
  r2020_ok.vanishes tab_ready (by decide +kernel)

theorem r2021_vanishes : (tab.r2021.full K N tab).Vanishes bad value :=
  r2021_ok.vanishes tab_ready (by decide +kernel)

theorem r2022_vanishes : (tab.r2022.full K N tab).Vanishes bad value :=
  r2022_ok.vanishes tab_ready (by decide +kernel)

theorem r2023_vanishes : (tab.r2023.full K N tab).Vanishes bad value :=
  r2023_ok.vanishes tab_ready (by decide +kernel)

theorem r2024_vanishes : (tab.r2024.full K N tab).Vanishes bad value :=
  r2024_ok.vanishes tab_ready (by decide +kernel)

theorem r2027_vanishes : (tab.r2027.full K N tab).Vanishes bad value :=
  r2027_ok.vanishes tab_ready (by decide +kernel)

theorem r2028_vanishes : (tab.r2028.full K N tab).Vanishes bad value :=
  r2028_ok.vanishes tab_ready (by decide +kernel)

theorem r2029_vanishes : (tab.r2029.full K N tab).Vanishes bad value :=
  r2029_ok.vanishes tab_ready (by decide +kernel)

theorem r2030_vanishes : (tab.r2030.full K N tab).Vanishes bad value :=
  r2030_ok.vanishes tab_ready (by decide +kernel)

theorem r2031_vanishes : (tab.r2031.full K N tab).Vanishes bad value :=
  r2031_ok.vanishes tab_ready (by decide +kernel)

theorem r2032_vanishes : (tab.r2032.full K N tab).Vanishes bad value :=
  r2032_ok.vanishes tab_ready (by decide +kernel)

theorem r2034_vanishes : (tab.r2034.full K N tab).Vanishes bad value :=
  r2034_ok.vanishes tab_ready (by decide +kernel)

theorem r2035_vanishes : (tab.r2035.full K N tab).Vanishes bad value :=
  r2035_ok.vanishes tab_ready (by decide +kernel)

theorem r2036_vanishes : (tab.r2036.full K N tab).Vanishes bad value :=
  r2036_ok.vanishes tab_ready (by decide +kernel)

theorem r2037_vanishes : (tab.r2037.full K N tab).Vanishes bad value :=
  r2037_ok.vanishes tab_ready (by decide +kernel)

theorem r2038_vanishes : (tab.r2038.full K N tab).Vanishes bad value :=
  r2038_ok.vanishes tab_ready (by decide +kernel)

theorem r2039_vanishes : (tab.r2039.full K N tab).Vanishes bad value :=
  r2039_ok.vanishes tab_ready (by decide +kernel)

theorem r2040_vanishes : (tab.r2040.full K N tab).Vanishes bad value :=
  r2040_ok.vanishes tab_ready (by decide +kernel)

theorem r2041_vanishes : (tab.r2041.full K N tab).Vanishes bad value :=
  r2041_ok.vanishes tab_ready (by decide +kernel)

theorem r2042_vanishes : (tab.r2042.full K N tab).Vanishes bad value :=
  r2042_ok.vanishes tab_ready (by decide +kernel)

theorem r2043_vanishes : (tab.r2043.full K N tab).Vanishes bad value :=
  r2043_ok.vanishes tab_ready (by decide +kernel)

theorem r2044_vanishes : (tab.r2044.full K N tab).Vanishes bad value :=
  r2044_ok.vanishes tab_ready (by decide +kernel)

theorem r2045_vanishes : (tab.r2045.full K N tab).Vanishes bad value :=
  r2045_ok.vanishes tab_ready (by decide +kernel)

theorem r2046_vanishes : (tab.r2046.full K N tab).Vanishes bad value :=
  r2046_ok.vanishes tab_ready (by decide +kernel)

theorem r2047_vanishes : (tab.r2047.full K N tab).Vanishes bad value :=
  r2047_ok.vanishes tab_ready (by decide +kernel)

theorem r2048_vanishes : (tab.r2048.full K N tab).Vanishes bad value :=
  r2048_ok.vanishes tab_ready (by decide +kernel)

theorem r2049_vanishes : (tab.r2049.full K N tab).Vanishes bad value :=
  r2049_ok.vanishes tab_ready (by decide +kernel)

theorem r2050_vanishes : (tab.r2050.full K N tab).Vanishes bad value :=
  r2050_ok.vanishes tab_ready (by decide +kernel)

theorem r2051_vanishes : (tab.r2051.full K N tab).Vanishes bad value :=
  r2051_ok.vanishes tab_ready (by decide +kernel)

theorem r2052_vanishes : (tab.r2052.full K N tab).Vanishes bad value :=
  r2052_ok.vanishes tab_ready (by decide +kernel)

theorem r2053_vanishes : (tab.r2053.full K N tab).Vanishes bad value :=
  r2053_ok.vanishes tab_ready (by decide +kernel)

theorem r2054_vanishes : (tab.r2054.full K N tab).Vanishes bad value :=
  r2054_ok.vanishes tab_ready (by decide +kernel)

theorem r2055_vanishes : (tab.r2055.full K N tab).Vanishes bad value :=
  r2055_ok.vanishes tab_ready (by decide +kernel)

theorem r2056_vanishes : (tab.r2056.full K N tab).Vanishes bad value :=
  r2056_ok.vanishes tab_ready (by decide +kernel)

theorem r2057_vanishes : (tab.r2057.full K N tab).Vanishes bad value :=
  r2057_ok.vanishes tab_ready (by decide +kernel)

theorem r2058_vanishes : (tab.r2058.full K N tab).Vanishes bad value :=
  r2058_ok.vanishes tab_ready (by decide +kernel)

theorem r2063_vanishes : (tab.r2063.full K N tab).Vanishes bad value :=
  r2063_ok.vanishes tab_ready (by decide +kernel)

theorem r2070_vanishes : (tab.r2070.full K N tab).Vanishes bad value :=
  r2070_ok.vanishes tab_ready (by decide +kernel)

theorem r2074_vanishes : (tab.r2074.full K N tab).Vanishes bad value :=
  r2074_ok.vanishes tab_ready (by decide +kernel)

theorem r2081_vanishes : (tab.r2081.full K N tab).Vanishes bad value :=
  r2081_ok.vanishes tab_ready (by decide +kernel)

theorem r2082_vanishes : (tab.r2082.full K N tab).Vanishes bad value :=
  r2082_ok.vanishes tab_ready (by decide +kernel)

theorem r2083_vanishes : (tab.r2083.full K N tab).Vanishes bad value :=
  r2083_ok.vanishes tab_ready (by decide +kernel)

theorem r2084_vanishes : (tab.r2084.full K N tab).Vanishes bad value :=
  r2084_ok.vanishes tab_ready (by decide +kernel)

theorem r2085_vanishes : (tab.r2085.full K N tab).Vanishes bad value :=
  r2085_ok.vanishes tab_ready (by decide +kernel)

theorem r2087_vanishes : (tab.r2087.full K N tab).Vanishes bad value :=
  r2087_ok.vanishes tab_ready (by decide +kernel)

theorem r2088_vanishes : (tab.r2088.full K N tab).Vanishes bad value :=
  r2088_ok.vanishes tab_ready (by decide +kernel)

theorem r2089_vanishes : (tab.r2089.full K N tab).Vanishes bad value :=
  r2089_ok.vanishes tab_ready (by decide +kernel)

theorem r2090_vanishes : (tab.r2090.full K N tab).Vanishes bad value :=
  r2090_ok.vanishes tab_ready (by decide +kernel)

theorem r2091_vanishes : (tab.r2091.full K N tab).Vanishes bad value :=
  r2091_ok.vanishes tab_ready (by decide +kernel)

theorem r2094_vanishes : (tab.r2094.full K N tab).Vanishes bad value :=
  r2094_ok.vanishes tab_ready (by decide +kernel)

theorem r2095_vanishes : (tab.r2095.full K N tab).Vanishes bad value :=
  r2095_ok.vanishes tab_ready (by decide +kernel)

theorem r2096_vanishes : (tab.r2096.full K N tab).Vanishes bad value :=
  r2096_ok.vanishes tab_ready (by decide +kernel)

theorem r2097_vanishes : (tab.r2097.full K N tab).Vanishes bad value :=
  r2097_ok.vanishes tab_ready (by decide +kernel)

theorem r2098_vanishes : (tab.r2098.full K N tab).Vanishes bad value :=
  r2098_ok.vanishes tab_ready (by decide +kernel)

theorem r2099_vanishes : (tab.r2099.full K N tab).Vanishes bad value :=
  r2099_ok.vanishes tab_ready (by decide +kernel)

theorem r2100_vanishes : (tab.r2100.full K N tab).Vanishes bad value :=
  r2100_ok.vanishes tab_ready (by decide +kernel)

theorem r2102_vanishes : (tab.r2102.full K N tab).Vanishes bad value :=
  r2102_ok.vanishes tab_ready (by decide +kernel)

theorem r2104_vanishes : (tab.r2104.full K N tab).Vanishes bad value :=
  r2104_ok.vanishes tab_ready (by decide +kernel)

theorem r2105_vanishes : (tab.r2105.full K N tab).Vanishes bad value :=
  r2105_ok.vanishes tab_ready (by decide +kernel)

theorem r2106_vanishes : (tab.r2106.full K N tab).Vanishes bad value :=
  r2106_ok.vanishes tab_ready (by decide +kernel)

theorem r2107_vanishes : (tab.r2107.full K N tab).Vanishes bad value :=
  r2107_ok.vanishes tab_ready (by decide +kernel)

theorem r2108_vanishes : (tab.r2108.full K N tab).Vanishes bad value :=
  r2108_ok.vanishes tab_ready (by decide +kernel)

theorem r2109_vanishes : (tab.r2109.full K N tab).Vanishes bad value :=
  r2109_ok.vanishes tab_ready (by decide +kernel)

theorem r2110_vanishes : (tab.r2110.full K N tab).Vanishes bad value :=
  r2110_ok.vanishes tab_ready (by decide +kernel)

theorem r2111_vanishes : (tab.r2111.full K N tab).Vanishes bad value :=
  r2111_ok.vanishes tab_ready (by decide +kernel)

theorem r2112_vanishes : (tab.r2112.full K N tab).Vanishes bad value :=
  r2112_ok.vanishes tab_ready (by decide +kernel)

theorem r2113_vanishes : (tab.r2113.full K N tab).Vanishes bad value :=
  r2113_ok.vanishes tab_ready (by decide +kernel)

theorem r2114_vanishes : (tab.r2114.full K N tab).Vanishes bad value :=
  r2114_ok.vanishes tab_ready (by decide +kernel)

theorem r2115_vanishes : (tab.r2115.full K N tab).Vanishes bad value :=
  r2115_ok.vanishes tab_ready (by decide +kernel)

theorem r2116_vanishes : (tab.r2116.full K N tab).Vanishes bad value :=
  r2116_ok.vanishes tab_ready (by decide +kernel)

theorem r2117_vanishes : (tab.r2117.full K N tab).Vanishes bad value :=
  r2117_ok.vanishes tab_ready (by decide +kernel)

theorem r2118_vanishes : (tab.r2118.full K N tab).Vanishes bad value :=
  r2118_ok.vanishes tab_ready (by decide +kernel)

theorem r2119_vanishes : (tab.r2119.full K N tab).Vanishes bad value :=
  r2119_ok.vanishes tab_ready (by decide +kernel)

theorem r2120_vanishes : (tab.r2120.full K N tab).Vanishes bad value :=
  r2120_ok.vanishes tab_ready (by decide +kernel)

theorem r2121_vanishes : (tab.r2121.full K N tab).Vanishes bad value :=
  r2121_ok.vanishes tab_ready (by decide +kernel)

theorem r2122_vanishes : (tab.r2122.full K N tab).Vanishes bad value :=
  r2122_ok.vanishes tab_ready (by decide +kernel)

theorem r2123_vanishes : (tab.r2123.full K N tab).Vanishes bad value :=
  r2123_ok.vanishes tab_ready (by decide +kernel)

theorem r2124_vanishes : (tab.r2124.full K N tab).Vanishes bad value :=
  r2124_ok.vanishes tab_ready (by decide +kernel)

theorem r2125_vanishes : (tab.r2125.full K N tab).Vanishes bad value :=
  r2125_ok.vanishes tab_ready (by decide +kernel)

theorem r2126_vanishes : (tab.r2126.full K N tab).Vanishes bad value :=
  r2126_ok.vanishes tab_ready (by decide +kernel)

theorem r2127_vanishes : (tab.r2127.full K N tab).Vanishes bad value :=
  r2127_ok.vanishes tab_ready (by decide +kernel)

theorem r2128_vanishes : (tab.r2128.full K N tab).Vanishes bad value :=
  r2128_ok.vanishes tab_ready (by decide +kernel)

theorem r2129_vanishes : (tab.r2129.full K N tab).Vanishes bad value :=
  r2129_ok.vanishes tab_ready (by decide +kernel)

theorem r2130_vanishes : (tab.r2130.full K N tab).Vanishes bad value :=
  r2130_ok.vanishes tab_ready (by decide +kernel)

theorem r2131_vanishes : (tab.r2131.full K N tab).Vanishes bad value :=
  r2131_ok.vanishes tab_ready (by decide +kernel)

theorem r2132_vanishes : (tab.r2132.full K N tab).Vanishes bad value :=
  r2132_ok.vanishes tab_ready (by decide +kernel)

theorem r2133_vanishes : (tab.r2133.full K N tab).Vanishes bad value :=
  r2133_ok.vanishes tab_ready (by decide +kernel)

theorem r2134_vanishes : (tab.r2134.full K N tab).Vanishes bad value :=
  r2134_ok.vanishes tab_ready (by decide +kernel)

theorem r2136_vanishes : (tab.r2136.full K N tab).Vanishes bad value :=
  r2136_ok.vanishes tab_ready (by decide +kernel)

theorem r2137_vanishes : (tab.r2137.full K N tab).Vanishes bad value :=
  r2137_ok.vanishes tab_ready (by decide +kernel)

theorem r2139_vanishes : (tab.r2139.full K N tab).Vanishes bad value :=
  r2139_ok.vanishes tab_ready (by decide +kernel)

theorem r2141_vanishes : (tab.r2141.full K N tab).Vanishes bad value :=
  r2141_ok.vanishes tab_ready (by decide +kernel)

theorem r2142_vanishes : (tab.r2142.full K N tab).Vanishes bad value :=
  r2142_ok.vanishes tab_ready (by decide +kernel)

theorem r2144_vanishes : (tab.r2144.full K N tab).Vanishes bad value :=
  r2144_ok.vanishes tab_ready (by decide +kernel)

theorem r2153_vanishes : (tab.r2153.full K N tab).Vanishes bad value :=
  r2153_ok.vanishes tab_ready (by decide +kernel)

theorem r2159_vanishes : (tab.r2159.full K N tab).Vanishes bad value :=
  r2159_ok.vanishes tab_ready (by decide +kernel)

theorem r2160_vanishes : (tab.r2160.full K N tab).Vanishes bad value :=
  r2160_ok.vanishes tab_ready (by decide +kernel)

theorem r2161_vanishes : (tab.r2161.full K N tab).Vanishes bad value :=
  r2161_ok.vanishes tab_ready (by decide +kernel)

theorem r2163_vanishes : (tab.r2163.full K N tab).Vanishes bad value :=
  r2163_ok.vanishes tab_ready (by decide +kernel)

theorem r2164_vanishes : (tab.r2164.full K N tab).Vanishes bad value :=
  r2164_ok.vanishes tab_ready (by decide +kernel)

theorem r2165_vanishes : (tab.r2165.full K N tab).Vanishes bad value :=
  r2165_ok.vanishes tab_ready (by decide +kernel)

theorem r2166_vanishes : (tab.r2166.full K N tab).Vanishes bad value :=
  r2166_ok.vanishes tab_ready (by decide +kernel)

theorem r2167_vanishes : (tab.r2167.full K N tab).Vanishes bad value :=
  r2167_ok.vanishes tab_ready (by decide +kernel)

theorem r2168_vanishes : (tab.r2168.full K N tab).Vanishes bad value :=
  r2168_ok.vanishes tab_ready (by decide +kernel)

theorem r2169_vanishes : (tab.r2169.full K N tab).Vanishes bad value :=
  r2169_ok.vanishes tab_ready (by decide +kernel)

theorem r2170_vanishes : (tab.r2170.full K N tab).Vanishes bad value :=
  r2170_ok.vanishes tab_ready (by decide +kernel)

theorem r2171_vanishes : (tab.r2171.full K N tab).Vanishes bad value :=
  r2171_ok.vanishes tab_ready (by decide +kernel)

theorem r2172_vanishes : (tab.r2172.full K N tab).Vanishes bad value :=
  r2172_ok.vanishes tab_ready (by decide +kernel)

theorem r2173_vanishes : (tab.r2173.full K N tab).Vanishes bad value :=
  r2173_ok.vanishes tab_ready (by decide +kernel)

theorem r2174_vanishes : (tab.r2174.full K N tab).Vanishes bad value :=
  r2174_ok.vanishes tab_ready (by decide +kernel)

theorem r2175_vanishes : (tab.r2175.full K N tab).Vanishes bad value :=
  r2175_ok.vanishes tab_ready (by decide +kernel)

theorem r2177_vanishes : (tab.r2177.full K N tab).Vanishes bad value :=
  r2177_ok.vanishes tab_ready (by decide +kernel)

theorem r2178_vanishes : (tab.r2178.full K N tab).Vanishes bad value :=
  r2178_ok.vanishes tab_ready (by decide +kernel)

theorem r2179_vanishes : (tab.r2179.full K N tab).Vanishes bad value :=
  r2179_ok.vanishes tab_ready (by decide +kernel)

theorem r2180_vanishes : (tab.r2180.full K N tab).Vanishes bad value :=
  r2180_ok.vanishes tab_ready (by decide +kernel)

theorem r2181_vanishes : (tab.r2181.full K N tab).Vanishes bad value :=
  r2181_ok.vanishes tab_ready (by decide +kernel)

theorem r2182_vanishes : (tab.r2182.full K N tab).Vanishes bad value :=
  r2182_ok.vanishes tab_ready (by decide +kernel)

theorem r2183_vanishes : (tab.r2183.full K N tab).Vanishes bad value :=
  r2183_ok.vanishes tab_ready (by decide +kernel)

theorem r2184_vanishes : (tab.r2184.full K N tab).Vanishes bad value :=
  r2184_ok.vanishes tab_ready (by decide +kernel)

theorem r2185_vanishes : (tab.r2185.full K N tab).Vanishes bad value :=
  r2185_ok.vanishes tab_ready (by decide +kernel)

theorem r2186_vanishes : (tab.r2186.full K N tab).Vanishes bad value :=
  r2186_ok.vanishes tab_ready (by decide +kernel)

theorem r2187_vanishes : (tab.r2187.full K N tab).Vanishes bad value :=
  r2187_ok.vanishes tab_ready (by decide +kernel)

theorem r2188_vanishes : (tab.r2188.full K N tab).Vanishes bad value :=
  r2188_ok.vanishes tab_ready (by decide +kernel)

theorem r2189_vanishes : (tab.r2189.full K N tab).Vanishes bad value :=
  r2189_ok.vanishes tab_ready (by decide +kernel)

theorem r2190_vanishes : (tab.r2190.full K N tab).Vanishes bad value :=
  r2190_ok.vanishes tab_ready (by decide +kernel)

theorem r2191_vanishes : (tab.r2191.full K N tab).Vanishes bad value :=
  r2191_ok.vanishes tab_ready (by decide +kernel)

theorem r2192_vanishes : (tab.r2192.full K N tab).Vanishes bad value :=
  r2192_ok.vanishes tab_ready (by decide +kernel)

theorem r2193_vanishes : (tab.r2193.full K N tab).Vanishes bad value :=
  r2193_ok.vanishes tab_ready (by decide +kernel)

theorem r2194_vanishes : (tab.r2194.full K N tab).Vanishes bad value :=
  r2194_ok.vanishes tab_ready (by decide +kernel)

theorem r2195_vanishes : (tab.r2195.full K N tab).Vanishes bad value :=
  r2195_ok.vanishes tab_ready (by decide +kernel)

theorem r2196_vanishes : (tab.r2196.full K N tab).Vanishes bad value :=
  r2196_ok.vanishes tab_ready (by decide +kernel)

theorem r2197_vanishes : (tab.r2197.full K N tab).Vanishes bad value :=
  r2197_ok.vanishes tab_ready (by decide +kernel)

theorem r2198_vanishes : (tab.r2198.full K N tab).Vanishes bad value :=
  r2198_ok.vanishes tab_ready (by decide +kernel)

theorem r2199_vanishes : (tab.r2199.full K N tab).Vanishes bad value :=
  r2199_ok.vanishes tab_ready (by decide +kernel)

theorem r2200_vanishes : (tab.r2200.full K N tab).Vanishes bad value :=
  r2200_ok.vanishes tab_ready (by decide +kernel)

theorem r2201_vanishes : (tab.r2201.full K N tab).Vanishes bad value :=
  r2201_ok.vanishes tab_ready (by decide +kernel)

theorem r2202_vanishes : (tab.r2202.full K N tab).Vanishes bad value :=
  r2202_ok.vanishes tab_ready (by decide +kernel)

theorem r2203_vanishes : (tab.r2203.full K N tab).Vanishes bad value :=
  r2203_ok.vanishes tab_ready (by decide +kernel)

theorem r2204_vanishes : (tab.r2204.full K N tab).Vanishes bad value :=
  r2204_ok.vanishes tab_ready (by decide +kernel)

theorem r2209_vanishes : (tab.r2209.full K N tab).Vanishes bad value :=
  r2209_ok.vanishes tab_ready (by decide +kernel)

theorem r2212_vanishes : (tab.r2212.full K N tab).Vanishes bad value :=
  r2212_ok.vanishes tab_ready (by decide +kernel)

theorem r2213_vanishes : (tab.r2213.full K N tab).Vanishes bad value :=
  r2213_ok.vanishes tab_ready (by decide +kernel)

theorem r2214_vanishes : (tab.r2214.full K N tab).Vanishes bad value :=
  r2214_ok.vanishes tab_ready (by decide +kernel)

theorem r2215_vanishes : (tab.r2215.full K N tab).Vanishes bad value :=
  r2215_ok.vanishes tab_ready (by decide +kernel)

theorem r2216_vanishes : (tab.r2216.full K N tab).Vanishes bad value :=
  r2216_ok.vanishes tab_ready (by decide +kernel)

theorem r2217_vanishes : (tab.r2217.full K N tab).Vanishes bad value :=
  r2217_ok.vanishes tab_ready (by decide +kernel)

theorem r2218_vanishes : (tab.r2218.full K N tab).Vanishes bad value :=
  r2218_ok.vanishes tab_ready (by decide +kernel)

theorem r2219_vanishes : (tab.r2219.full K N tab).Vanishes bad value :=
  r2219_ok.vanishes tab_ready (by decide +kernel)

theorem r2220_vanishes : (tab.r2220.full K N tab).Vanishes bad value :=
  r2220_ok.vanishes tab_ready (by decide +kernel)

theorem r2221_vanishes : (tab.r2221.full K N tab).Vanishes bad value :=
  r2221_ok.vanishes tab_ready (by decide +kernel)

theorem r2222_vanishes : (tab.r2222.full K N tab).Vanishes bad value :=
  r2222_ok.vanishes tab_ready (by decide +kernel)

theorem r2223_vanishes : (tab.r2223.full K N tab).Vanishes bad value :=
  r2223_ok.vanishes tab_ready (by decide +kernel)

theorem r2224_vanishes : (tab.r2224.full K N tab).Vanishes bad value :=
  r2224_ok.vanishes tab_ready (by decide +kernel)

theorem r2225_vanishes : (tab.r2225.full K N tab).Vanishes bad value :=
  r2225_ok.vanishes tab_ready (by decide +kernel)

theorem r2226_vanishes : (tab.r2226.full K N tab).Vanishes bad value :=
  r2226_ok.vanishes tab_ready (by decide +kernel)

theorem r2227_vanishes : (tab.r2227.full K N tab).Vanishes bad value :=
  r2227_ok.vanishes tab_ready (by decide +kernel)

theorem r2228_vanishes : (tab.r2228.full K N tab).Vanishes bad value :=
  r2228_ok.vanishes tab_ready (by decide +kernel)

theorem r2229_vanishes : (tab.r2229.full K N tab).Vanishes bad value :=
  r2229_ok.vanishes tab_ready (by decide +kernel)

theorem r2230_vanishes : (tab.r2230.full K N tab).Vanishes bad value :=
  r2230_ok.vanishes tab_ready (by decide +kernel)

theorem r2231_vanishes : (tab.r2231.full K N tab).Vanishes bad value :=
  r2231_ok.vanishes tab_ready (by decide +kernel)

theorem r2232_vanishes : (tab.r2232.full K N tab).Vanishes bad value :=
  r2232_ok.vanishes tab_ready (by decide +kernel)

theorem r2233_vanishes : (tab.r2233.full K N tab).Vanishes bad value :=
  r2233_ok.vanishes tab_ready (by decide +kernel)

theorem r2235_vanishes : (tab.r2235.full K N tab).Vanishes bad value :=
  r2235_ok.vanishes tab_ready (by decide +kernel)

theorem r2236_vanishes : (tab.r2236.full K N tab).Vanishes bad value :=
  r2236_ok.vanishes tab_ready (by decide +kernel)

theorem r2237_vanishes : (tab.r2237.full K N tab).Vanishes bad value :=
  r2237_ok.vanishes tab_ready (by decide +kernel)

theorem r2238_vanishes : (tab.r2238.full K N tab).Vanishes bad value :=
  r2238_ok.vanishes tab_ready (by decide +kernel)

theorem r2240_vanishes : (tab.r2240.full K N tab).Vanishes bad value :=
  r2240_ok.vanishes tab_ready (by decide +kernel)

theorem r2241_vanishes : (tab.r2241.full K N tab).Vanishes bad value :=
  r2241_ok.vanishes tab_ready (by decide +kernel)

theorem r2242_vanishes : (tab.r2242.full K N tab).Vanishes bad value :=
  r2242_ok.vanishes tab_ready (by decide +kernel)

theorem r2243_vanishes : (tab.r2243.full K N tab).Vanishes bad value :=
  r2243_ok.vanishes tab_ready (by decide +kernel)

theorem r2244_vanishes : (tab.r2244.full K N tab).Vanishes bad value :=
  r2244_ok.vanishes tab_ready (by decide +kernel)

theorem r2245_vanishes : (tab.r2245.full K N tab).Vanishes bad value :=
  r2245_ok.vanishes tab_ready (by decide +kernel)

theorem r2246_vanishes : (tab.r2246.full K N tab).Vanishes bad value :=
  r2246_ok.vanishes tab_ready (by decide +kernel)

theorem r2247_vanishes : (tab.r2247.full K N tab).Vanishes bad value :=
  r2247_ok.vanishes tab_ready (by decide +kernel)

theorem r2248_vanishes : (tab.r2248.full K N tab).Vanishes bad value :=
  r2248_ok.vanishes tab_ready (by decide +kernel)

theorem r2250_vanishes : (tab.r2250.full K N tab).Vanishes bad value :=
  r2250_ok.vanishes tab_ready (by decide +kernel)

theorem r2251_vanishes : (tab.r2251.full K N tab).Vanishes bad value :=
  r2251_ok.vanishes tab_ready (by decide +kernel)

theorem r2252_vanishes : (tab.r2252.full K N tab).Vanishes bad value :=
  r2252_ok.vanishes tab_ready (by decide +kernel)

theorem r2253_vanishes : (tab.r2253.full K N tab).Vanishes bad value :=
  r2253_ok.vanishes tab_ready (by decide +kernel)

theorem r2254_vanishes : (tab.r2254.full K N tab).Vanishes bad value :=
  r2254_ok.vanishes tab_ready (by decide +kernel)

theorem r2255_vanishes : (tab.r2255.full K N tab).Vanishes bad value :=
  r2255_ok.vanishes tab_ready (by decide +kernel)

theorem r2256_vanishes : (tab.r2256.full K N tab).Vanishes bad value :=
  r2256_ok.vanishes tab_ready (by decide +kernel)

theorem r2257_vanishes : (tab.r2257.full K N tab).Vanishes bad value :=
  r2257_ok.vanishes tab_ready (by decide +kernel)

theorem r2258_vanishes : (tab.r2258.full K N tab).Vanishes bad value :=
  r2258_ok.vanishes tab_ready (by decide +kernel)

theorem r2260_vanishes : (tab.r2260.full K N tab).Vanishes bad value :=
  r2260_ok.vanishes tab_ready (by decide +kernel)

theorem r2261_vanishes : (tab.r2261.full K N tab).Vanishes bad value :=
  r2261_ok.vanishes tab_ready (by decide +kernel)

theorem r2262_vanishes : (tab.r2262.full K N tab).Vanishes bad value :=
  r2262_ok.vanishes tab_ready (by decide +kernel)

theorem r2263_vanishes : (tab.r2263.full K N tab).Vanishes bad value :=
  r2263_ok.vanishes tab_ready (by decide +kernel)

theorem r2264_vanishes : (tab.r2264.full K N tab).Vanishes bad value :=
  r2264_ok.vanishes tab_ready (by decide +kernel)

theorem r2265_vanishes : (tab.r2265.full K N tab).Vanishes bad value :=
  r2265_ok.vanishes tab_ready (by decide +kernel)

theorem r2266_vanishes : (tab.r2266.full K N tab).Vanishes bad value :=
  r2266_ok.vanishes tab_ready (by decide +kernel)

theorem r2267_vanishes : (tab.r2267.full K N tab).Vanishes bad value :=
  r2267_ok.vanishes tab_ready (by decide +kernel)

theorem r2268_vanishes : (tab.r2268.full K N tab).Vanishes bad value :=
  r2268_ok.vanishes tab_ready (by decide +kernel)

theorem r2271_vanishes : (tab.r2271.full K N tab).Vanishes bad value :=
  r2271_ok.vanishes tab_ready (by decide +kernel)

theorem r2272_vanishes : (tab.r2272.full K N tab).Vanishes bad value :=
  r2272_ok.vanishes tab_ready (by decide +kernel)

theorem r2274_vanishes : (tab.r2274.full K N tab).Vanishes bad value :=
  r2274_ok.vanishes tab_ready (by decide +kernel)

theorem r2275_vanishes : (tab.r2275.full K N tab).Vanishes bad value :=
  r2275_ok.vanishes tab_ready (by decide +kernel)

theorem r2276_vanishes : (tab.r2276.full K N tab).Vanishes bad value :=
  r2276_ok.vanishes tab_ready (by decide +kernel)

theorem r2277_vanishes : (tab.r2277.full K N tab).Vanishes bad value :=
  r2277_ok.vanishes tab_ready (by decide +kernel)

theorem r2278_vanishes : (tab.r2278.full K N tab).Vanishes bad value :=
  r2278_ok.vanishes tab_ready (by decide +kernel)

end QED.FourLoop.LoopB.NumB.System
