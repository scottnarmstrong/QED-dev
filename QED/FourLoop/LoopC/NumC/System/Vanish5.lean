/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System.Ready
public import QED.FourLoop.LoopC.NumC.System.Rows10
public import QED.FourLoop.LoopC.NumC.System.Rows11
public import QED.FourLoop.LoopC.NumC.System.Rows12
public import QED.FourLoop.LoopC.NumC.System.Rows13

/-!
# The relations of the certificates at `d = 4`, part 5

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC.System

variable {bad : Finset ℝ}

theorem r2136_vanishes :
    (tab.r2136.full K N tab).Vanishes bad value :=
  r2136_ok.vanishes tab_ready (by decide +kernel)

theorem r2137_vanishes :
    (tab.r2137.full K N tab).Vanishes bad value :=
  r2137_ok.vanishes tab_ready (by decide +kernel)

theorem r2138_vanishes :
    (tab.r2138.full K N tab).Vanishes bad value :=
  r2138_ok.vanishes tab_ready (by decide +kernel)

theorem r2139_vanishes :
    (tab.r2139.full K N tab).Vanishes bad value :=
  r2139_ok.vanishes tab_ready (by decide +kernel)

theorem r2140_vanishes :
    (tab.r2140.full K N tab).Vanishes bad value :=
  r2140_ok.vanishes tab_ready (by decide +kernel)

theorem r2141_vanishes :
    (tab.r2141.full K N tab).Vanishes bad value :=
  r2141_ok.vanishes tab_ready (by decide +kernel)

theorem r2142_vanishes :
    (tab.r2142.full K N tab).Vanishes bad value :=
  r2142_ok.vanishes tab_ready (by decide +kernel)

theorem r2143_vanishes :
    (tab.r2143.full K N tab).Vanishes bad value :=
  r2143_ok.vanishes tab_ready (by decide +kernel)

theorem r2144_vanishes :
    (tab.r2144.full K N tab).Vanishes bad value :=
  r2144_ok.vanishes tab_ready (by decide +kernel)

theorem r2145_vanishes :
    (tab.r2145.full K N tab).Vanishes bad value :=
  r2145_ok.vanishes tab_ready (by decide +kernel)

theorem r2146_vanishes :
    (tab.r2146.full K N tab).Vanishes bad value :=
  r2146_ok.vanishes tab_ready (by decide +kernel)

theorem r2147_vanishes :
    (tab.r2147.full K N tab).Vanishes bad value :=
  r2147_ok.vanishes tab_ready (by decide +kernel)

theorem r2148_vanishes :
    (tab.r2148.full K N tab).Vanishes bad value :=
  r2148_ok.vanishes tab_ready (by decide +kernel)

theorem r2149_vanishes :
    (tab.r2149.full K N tab).Vanishes bad value :=
  r2149_ok.vanishes tab_ready (by decide +kernel)

theorem r2150_vanishes :
    (tab.r2150.full K N tab).Vanishes bad value :=
  r2150_ok.vanishes tab_ready (by decide +kernel)

theorem r2151_vanishes :
    (tab.r2151.full K N tab).Vanishes bad value :=
  r2151_ok.vanishes tab_ready (by decide +kernel)

theorem r2152_vanishes :
    (tab.r2152.full K N tab).Vanishes bad value :=
  r2152_ok.vanishes tab_ready (by decide +kernel)

theorem r2153_vanishes :
    (tab.r2153.full K N tab).Vanishes bad value :=
  r2153_ok.vanishes tab_ready (by decide +kernel)

theorem r2154_vanishes :
    (tab.r2154.full K N tab).Vanishes bad value :=
  r2154_ok.vanishes tab_ready (by decide +kernel)

theorem r2155_vanishes :
    (tab.r2155.full K N tab).Vanishes bad value :=
  r2155_ok.vanishes tab_ready (by decide +kernel)

theorem r2156_vanishes :
    (tab.r2156.full K N tab).Vanishes bad value :=
  r2156_ok.vanishes tab_ready (by decide +kernel)

theorem r2157_vanishes :
    (tab.r2157.full K N tab).Vanishes bad value :=
  r2157_ok.vanishes tab_ready (by decide +kernel)

theorem r2161_vanishes :
    (tab.r2161.full K N tab).Vanishes bad value :=
  r2161_ok.vanishes tab_ready (by decide +kernel)

theorem r2162_vanishes :
    (tab.r2162.full K N tab).Vanishes bad value :=
  r2162_ok.vanishes tab_ready (by decide +kernel)

theorem r2163_vanishes :
    (tab.r2163.full K N tab).Vanishes bad value :=
  r2163_ok.vanishes tab_ready (by decide +kernel)

theorem r2166_vanishes :
    (tab.r2166.full K N tab).Vanishes bad value :=
  r2166_ok.vanishes tab_ready (by decide +kernel)

theorem r2173_vanishes :
    (tab.r2173.full K N tab).Vanishes bad value :=
  r2173_ok.vanishes tab_ready (by decide +kernel)

theorem r2174_vanishes :
    (tab.r2174.full K N tab).Vanishes bad value :=
  r2174_ok.vanishes tab_ready (by decide +kernel)

theorem r2175_vanishes :
    (tab.r2175.full K N tab).Vanishes bad value :=
  r2175_ok.vanishes tab_ready (by decide +kernel)

theorem r2176_vanishes :
    (tab.r2176.full K N tab).Vanishes bad value :=
  r2176_ok.vanishes tab_ready (by decide +kernel)

theorem r2177_vanishes :
    (tab.r2177.full K N tab).Vanishes bad value :=
  r2177_ok.vanishes tab_ready (by decide +kernel)

theorem r2178_vanishes :
    (tab.r2178.full K N tab).Vanishes bad value :=
  r2178_ok.vanishes tab_ready (by decide +kernel)

theorem r2180_vanishes :
    (tab.r2180.full K N tab).Vanishes bad value :=
  r2180_ok.vanishes tab_ready (by decide +kernel)

theorem r2181_vanishes :
    (tab.r2181.full K N tab).Vanishes bad value :=
  r2181_ok.vanishes tab_ready (by decide +kernel)

theorem r2182_vanishes :
    (tab.r2182.full K N tab).Vanishes bad value :=
  r2182_ok.vanishes tab_ready (by decide +kernel)

theorem r2183_vanishes :
    (tab.r2183.full K N tab).Vanishes bad value :=
  r2183_ok.vanishes tab_ready (by decide +kernel)

theorem r2184_vanishes :
    (tab.r2184.full K N tab).Vanishes bad value :=
  r2184_ok.vanishes tab_ready (by decide +kernel)

theorem r2185_vanishes :
    (tab.r2185.full K N tab).Vanishes bad value :=
  r2185_ok.vanishes tab_ready (by decide +kernel)

theorem r2186_vanishes :
    (tab.r2186.full K N tab).Vanishes bad value :=
  r2186_ok.vanishes tab_ready (by decide +kernel)

theorem r2187_vanishes :
    (tab.r2187.full K N tab).Vanishes bad value :=
  r2187_ok.vanishes tab_ready (by decide +kernel)

theorem r2188_vanishes :
    (tab.r2188.full K N tab).Vanishes bad value :=
  r2188_ok.vanishes tab_ready (by decide +kernel)

theorem r2189_vanishes :
    (tab.r2189.full K N tab).Vanishes bad value :=
  r2189_ok.vanishes tab_ready (by decide +kernel)

theorem r2190_vanishes :
    (tab.r2190.full K N tab).Vanishes bad value :=
  r2190_ok.vanishes tab_ready (by decide +kernel)

theorem r2192_vanishes :
    (tab.r2192.full K N tab).Vanishes bad value :=
  r2192_ok.vanishes tab_ready (by decide +kernel)

theorem r2194_vanishes :
    (tab.r2194.full K N tab).Vanishes bad value :=
  r2194_ok.vanishes tab_ready (by decide +kernel)

theorem r2195_vanishes :
    (tab.r2195.full K N tab).Vanishes bad value :=
  r2195_ok.vanishes tab_ready (by decide +kernel)

theorem r2196_vanishes :
    (tab.r2196.full K N tab).Vanishes bad value :=
  r2196_ok.vanishes tab_ready (by decide +kernel)

theorem r2197_vanishes :
    (tab.r2197.full K N tab).Vanishes bad value :=
  r2197_ok.vanishes tab_ready (by decide +kernel)

theorem r2198_vanishes :
    (tab.r2198.full K N tab).Vanishes bad value :=
  r2198_ok.vanishes tab_ready (by decide +kernel)

theorem r2202_vanishes :
    (tab.r2202.full K N tab).Vanishes bad value :=
  r2202_ok.vanishes tab_ready (by decide +kernel)

theorem r2203_vanishes :
    (tab.r2203.full K N tab).Vanishes bad value :=
  r2203_ok.vanishes tab_ready (by decide +kernel)

theorem r2205_vanishes :
    (tab.r2205.full K N tab).Vanishes bad value :=
  r2205_ok.vanishes tab_ready (by decide +kernel)

theorem r2206_vanishes :
    (tab.r2206.full K N tab).Vanishes bad value :=
  r2206_ok.vanishes tab_ready (by decide +kernel)

theorem r2207_vanishes :
    (tab.r2207.full K N tab).Vanishes bad value :=
  r2207_ok.vanishes tab_ready (by decide +kernel)

theorem r2208_vanishes :
    (tab.r2208.full K N tab).Vanishes bad value :=
  r2208_ok.vanishes tab_ready (by decide +kernel)

theorem r2209_vanishes :
    (tab.r2209.full K N tab).Vanishes bad value :=
  r2209_ok.vanishes tab_ready (by decide +kernel)

theorem r2210_vanishes :
    (tab.r2210.full K N tab).Vanishes bad value :=
  r2210_ok.vanishes tab_ready (by decide +kernel)

theorem r2211_vanishes :
    (tab.r2211.full K N tab).Vanishes bad value :=
  r2211_ok.vanishes tab_ready (by decide +kernel)

theorem r2213_vanishes :
    (tab.r2213.full K N tab).Vanishes bad value :=
  r2213_ok.vanishes tab_ready (by decide +kernel)

theorem r2214_vanishes :
    (tab.r2214.full K N tab).Vanishes bad value :=
  r2214_ok.vanishes tab_ready (by decide +kernel)

theorem r2215_vanishes :
    (tab.r2215.full K N tab).Vanishes bad value :=
  r2215_ok.vanishes tab_ready (by decide +kernel)

theorem r2216_vanishes :
    (tab.r2216.full K N tab).Vanishes bad value :=
  r2216_ok.vanishes tab_ready (by decide +kernel)

theorem r2217_vanishes :
    (tab.r2217.full K N tab).Vanishes bad value :=
  r2217_ok.vanishes tab_ready (by decide +kernel)

theorem r2219_vanishes :
    (tab.r2219.full K N tab).Vanishes bad value :=
  r2219_ok.vanishes tab_ready (by decide +kernel)

theorem r2220_vanishes :
    (tab.r2220.full K N tab).Vanishes bad value :=
  r2220_ok.vanishes tab_ready (by decide +kernel)

theorem r2221_vanishes :
    (tab.r2221.full K N tab).Vanishes bad value :=
  r2221_ok.vanishes tab_ready (by decide +kernel)

theorem r2222_vanishes :
    (tab.r2222.full K N tab).Vanishes bad value :=
  r2222_ok.vanishes tab_ready (by decide +kernel)

theorem r2223_vanishes :
    (tab.r2223.full K N tab).Vanishes bad value :=
  r2223_ok.vanishes tab_ready (by decide +kernel)

theorem r2224_vanishes :
    (tab.r2224.full K N tab).Vanishes bad value :=
  r2224_ok.vanishes tab_ready (by decide +kernel)

theorem r2225_vanishes :
    (tab.r2225.full K N tab).Vanishes bad value :=
  r2225_ok.vanishes tab_ready (by decide +kernel)

theorem r2226_vanishes :
    (tab.r2226.full K N tab).Vanishes bad value :=
  r2226_ok.vanishes tab_ready (by decide +kernel)

theorem r2228_vanishes :
    (tab.r2228.full K N tab).Vanishes bad value :=
  r2228_ok.vanishes tab_ready (by decide +kernel)

theorem r2229_vanishes :
    (tab.r2229.full K N tab).Vanishes bad value :=
  r2229_ok.vanishes tab_ready (by decide +kernel)

theorem r2230_vanishes :
    (tab.r2230.full K N tab).Vanishes bad value :=
  r2230_ok.vanishes tab_ready (by decide +kernel)

theorem r2231_vanishes :
    (tab.r2231.full K N tab).Vanishes bad value :=
  r2231_ok.vanishes tab_ready (by decide +kernel)

theorem r2232_vanishes :
    (tab.r2232.full K N tab).Vanishes bad value :=
  r2232_ok.vanishes tab_ready (by decide +kernel)

theorem r2233_vanishes :
    (tab.r2233.full K N tab).Vanishes bad value :=
  r2233_ok.vanishes tab_ready (by decide +kernel)

theorem r2234_vanishes :
    (tab.r2234.full K N tab).Vanishes bad value :=
  r2234_ok.vanishes tab_ready (by decide +kernel)

theorem r2235_vanishes :
    (tab.r2235.full K N tab).Vanishes bad value :=
  r2235_ok.vanishes tab_ready (by decide +kernel)

theorem r2236_vanishes :
    (tab.r2236.full K N tab).Vanishes bad value :=
  r2236_ok.vanishes tab_ready (by decide +kernel)

theorem r2237_vanishes :
    (tab.r2237.full K N tab).Vanishes bad value :=
  r2237_ok.vanishes tab_ready (by decide +kernel)

theorem r2238_vanishes :
    (tab.r2238.full K N tab).Vanishes bad value :=
  r2238_ok.vanishes tab_ready (by decide +kernel)

theorem r2240_vanishes :
    (tab.r2240.full K N tab).Vanishes bad value :=
  r2240_ok.vanishes tab_ready (by decide +kernel)

theorem r2241_vanishes :
    (tab.r2241.full K N tab).Vanishes bad value :=
  r2241_ok.vanishes tab_ready (by decide +kernel)

theorem r2242_vanishes :
    (tab.r2242.full K N tab).Vanishes bad value :=
  r2242_ok.vanishes tab_ready (by decide +kernel)

theorem r2243_vanishes :
    (tab.r2243.full K N tab).Vanishes bad value :=
  r2243_ok.vanishes tab_ready (by decide +kernel)

theorem r2244_vanishes :
    (tab.r2244.full K N tab).Vanishes bad value :=
  r2244_ok.vanishes tab_ready (by decide +kernel)

theorem r2245_vanishes :
    (tab.r2245.full K N tab).Vanishes bad value :=
  r2245_ok.vanishes tab_ready (by decide +kernel)

theorem r2247_vanishes :
    (tab.r2247.full K N tab).Vanishes bad value :=
  r2247_ok.vanishes tab_ready (by decide +kernel)

theorem r2248_vanishes :
    (tab.r2248.full K N tab).Vanishes bad value :=
  r2248_ok.vanishes tab_ready (by decide +kernel)

theorem r2249_vanishes :
    (tab.r2249.full K N tab).Vanishes bad value :=
  r2249_ok.vanishes tab_ready (by decide +kernel)

theorem r2250_vanishes :
    (tab.r2250.full K N tab).Vanishes bad value :=
  r2250_ok.vanishes tab_ready (by decide +kernel)

theorem r2251_vanishes :
    (tab.r2251.full K N tab).Vanishes bad value :=
  r2251_ok.vanishes tab_ready (by decide +kernel)

theorem r2252_vanishes :
    (tab.r2252.full K N tab).Vanishes bad value :=
  r2252_ok.vanishes tab_ready (by decide +kernel)

theorem r2253_vanishes :
    (tab.r2253.full K N tab).Vanishes bad value :=
  r2253_ok.vanishes tab_ready (by decide +kernel)

theorem r2254_vanishes :
    (tab.r2254.full K N tab).Vanishes bad value :=
  r2254_ok.vanishes tab_ready (by decide +kernel)

theorem r2256_vanishes :
    (tab.r2256.full K N tab).Vanishes bad value :=
  r2256_ok.vanishes tab_ready (by decide +kernel)

theorem r2257_vanishes :
    (tab.r2257.full K N tab).Vanishes bad value :=
  r2257_ok.vanishes tab_ready (by decide +kernel)

theorem r2258_vanishes :
    (tab.r2258.full K N tab).Vanishes bad value :=
  r2258_ok.vanishes tab_ready (by decide +kernel)

theorem r2259_vanishes :
    (tab.r2259.full K N tab).Vanishes bad value :=
  r2259_ok.vanishes tab_ready (by decide +kernel)

theorem r2260_vanishes :
    (tab.r2260.full K N tab).Vanishes bad value :=
  r2260_ok.vanishes tab_ready (by decide +kernel)

theorem r2261_vanishes :
    (tab.r2261.full K N tab).Vanishes bad value :=
  r2261_ok.vanishes tab_ready (by decide +kernel)

theorem r2262_vanishes :
    (tab.r2262.full K N tab).Vanishes bad value :=
  r2262_ok.vanishes tab_ready (by decide +kernel)

theorem r2263_vanishes :
    (tab.r2263.full K N tab).Vanishes bad value :=
  r2263_ok.vanishes tab_ready (by decide +kernel)

theorem r2264_vanishes :
    (tab.r2264.full K N tab).Vanishes bad value :=
  r2264_ok.vanishes tab_ready (by decide +kernel)

theorem r2265_vanishes :
    (tab.r2265.full K N tab).Vanishes bad value :=
  r2265_ok.vanishes tab_ready (by decide +kernel)

theorem r2266_vanishes :
    (tab.r2266.full K N tab).Vanishes bad value :=
  r2266_ok.vanishes tab_ready (by decide +kernel)

theorem r2267_vanishes :
    (tab.r2267.full K N tab).Vanishes bad value :=
  r2267_ok.vanishes tab_ready (by decide +kernel)

theorem r2268_vanishes :
    (tab.r2268.full K N tab).Vanishes bad value :=
  r2268_ok.vanishes tab_ready (by decide +kernel)

theorem r2269_vanishes :
    (tab.r2269.full K N tab).Vanishes bad value :=
  r2269_ok.vanishes tab_ready (by decide +kernel)

theorem r2270_vanishes :
    (tab.r2270.full K N tab).Vanishes bad value :=
  r2270_ok.vanishes tab_ready (by decide +kernel)

theorem r2271_vanishes :
    (tab.r2271.full K N tab).Vanishes bad value :=
  r2271_ok.vanishes tab_ready (by decide +kernel)

theorem r2272_vanishes :
    (tab.r2272.full K N tab).Vanishes bad value :=
  r2272_ok.vanishes tab_ready (by decide +kernel)

theorem r2274_vanishes :
    (tab.r2274.full K N tab).Vanishes bad value :=
  r2274_ok.vanishes tab_ready (by decide +kernel)

theorem r2275_vanishes :
    (tab.r2275.full K N tab).Vanishes bad value :=
  r2275_ok.vanishes tab_ready (by decide +kernel)

theorem r2276_vanishes :
    (tab.r2276.full K N tab).Vanishes bad value :=
  r2276_ok.vanishes tab_ready (by decide +kernel)

theorem r2277_vanishes :
    (tab.r2277.full K N tab).Vanishes bad value :=
  r2277_ok.vanishes tab_ready (by decide +kernel)

theorem r2278_vanishes :
    (tab.r2278.full K N tab).Vanishes bad value :=
  r2278_ok.vanishes tab_ready (by decide +kernel)

theorem r2279_vanishes :
    (tab.r2279.full K N tab).Vanishes bad value :=
  r2279_ok.vanishes tab_ready (by decide +kernel)

theorem r2280_vanishes :
    (tab.r2280.full K N tab).Vanishes bad value :=
  r2280_ok.vanishes tab_ready (by decide +kernel)

theorem r2281_vanishes :
    (tab.r2281.full K N tab).Vanishes bad value :=
  r2281_ok.vanishes tab_ready (by decide +kernel)

theorem r2282_vanishes :
    (tab.r2282.full K N tab).Vanishes bad value :=
  r2282_ok.vanishes tab_ready (by decide +kernel)

theorem r2287_vanishes :
    (tab.r2287.full K N tab).Vanishes bad value :=
  r2287_ok.vanishes tab_ready (by decide +kernel)

theorem r2288_vanishes :
    (tab.r2288.full K N tab).Vanishes bad value :=
  r2288_ok.vanishes tab_ready (by decide +kernel)

theorem r2289_vanishes :
    (tab.r2289.full K N tab).Vanishes bad value :=
  r2289_ok.vanishes tab_ready (by decide +kernel)

theorem r2290_vanishes :
    (tab.r2290.full K N tab).Vanishes bad value :=
  r2290_ok.vanishes tab_ready (by decide +kernel)

theorem r2291_vanishes :
    (tab.r2291.full K N tab).Vanishes bad value :=
  r2291_ok.vanishes tab_ready (by decide +kernel)

theorem r2292_vanishes :
    (tab.r2292.full K N tab).Vanishes bad value :=
  r2292_ok.vanishes tab_ready (by decide +kernel)

theorem r2293_vanishes :
    (tab.r2293.full K N tab).Vanishes bad value :=
  r2293_ok.vanishes tab_ready (by decide +kernel)

theorem r2294_vanishes :
    (tab.r2294.full K N tab).Vanishes bad value :=
  r2294_ok.vanishes tab_ready (by decide +kernel)

theorem r2295_vanishes :
    (tab.r2295.full K N tab).Vanishes bad value :=
  r2295_ok.vanishes tab_ready (by decide +kernel)

theorem r2296_vanishes :
    (tab.r2296.full K N tab).Vanishes bad value :=
  r2296_ok.vanishes tab_ready (by decide +kernel)

theorem r2298_vanishes :
    (tab.r2298.full K N tab).Vanishes bad value :=
  r2298_ok.vanishes tab_ready (by decide +kernel)

theorem r2299_vanishes :
    (tab.r2299.full K N tab).Vanishes bad value :=
  r2299_ok.vanishes tab_ready (by decide +kernel)

theorem r2300_vanishes :
    (tab.r2300.full K N tab).Vanishes bad value :=
  r2300_ok.vanishes tab_ready (by decide +kernel)

theorem r2304_vanishes :
    (tab.r2304.full K N tab).Vanishes bad value :=
  r2304_ok.vanishes tab_ready (by decide +kernel)

theorem r2306_vanishes :
    (tab.r2306.full K N tab).Vanishes bad value :=
  r2306_ok.vanishes tab_ready (by decide +kernel)

theorem r2307_vanishes :
    (tab.r2307.full K N tab).Vanishes bad value :=
  r2307_ok.vanishes tab_ready (by decide +kernel)

theorem r2308_vanishes :
    (tab.r2308.full K N tab).Vanishes bad value :=
  r2308_ok.vanishes tab_ready (by decide +kernel)

theorem r2309_vanishes :
    (tab.r2309.full K N tab).Vanishes bad value :=
  r2309_ok.vanishes tab_ready (by decide +kernel)

theorem r2311_vanishes :
    (tab.r2311.full K N tab).Vanishes bad value :=
  r2311_ok.vanishes tab_ready (by decide +kernel)

theorem r2313_vanishes :
    (tab.r2313.full K N tab).Vanishes bad value :=
  r2313_ok.vanishes tab_ready (by decide +kernel)

theorem r2314_vanishes :
    (tab.r2314.full K N tab).Vanishes bad value :=
  r2314_ok.vanishes tab_ready (by decide +kernel)

theorem r2315_vanishes :
    (tab.r2315.full K N tab).Vanishes bad value :=
  r2315_ok.vanishes tab_ready (by decide +kernel)

theorem r2317_vanishes :
    (tab.r2317.full K N tab).Vanishes bad value :=
  r2317_ok.vanishes tab_ready (by decide +kernel)

theorem r2318_vanishes :
    (tab.r2318.full K N tab).Vanishes bad value :=
  r2318_ok.vanishes tab_ready (by decide +kernel)

theorem r2319_vanishes :
    (tab.r2319.full K N tab).Vanishes bad value :=
  r2319_ok.vanishes tab_ready (by decide +kernel)

theorem r2320_vanishes :
    (tab.r2320.full K N tab).Vanishes bad value :=
  r2320_ok.vanishes tab_ready (by decide +kernel)

theorem r2321_vanishes :
    (tab.r2321.full K N tab).Vanishes bad value :=
  r2321_ok.vanishes tab_ready (by decide +kernel)

theorem r2322_vanishes :
    (tab.r2322.full K N tab).Vanishes bad value :=
  r2322_ok.vanishes tab_ready (by decide +kernel)

theorem r2323_vanishes :
    (tab.r2323.full K N tab).Vanishes bad value :=
  r2323_ok.vanishes tab_ready (by decide +kernel)

theorem r2325_vanishes :
    (tab.r2325.full K N tab).Vanishes bad value :=
  r2325_ok.vanishes tab_ready (by decide +kernel)

theorem r2327_vanishes :
    (tab.r2327.full K N tab).Vanishes bad value :=
  r2327_ok.vanishes tab_ready (by decide +kernel)

theorem r2329_vanishes :
    (tab.r2329.full K N tab).Vanishes bad value :=
  r2329_ok.vanishes tab_ready (by decide +kernel)

theorem r2330_vanishes :
    (tab.r2330.full K N tab).Vanishes bad value :=
  r2330_ok.vanishes tab_ready (by decide +kernel)

theorem r2331_vanishes :
    (tab.r2331.full K N tab).Vanishes bad value :=
  r2331_ok.vanishes tab_ready (by decide +kernel)

theorem r2332_vanishes :
    (tab.r2332.full K N tab).Vanishes bad value :=
  r2332_ok.vanishes tab_ready (by decide +kernel)

theorem r2333_vanishes :
    (tab.r2333.full K N tab).Vanishes bad value :=
  r2333_ok.vanishes tab_ready (by decide +kernel)

theorem r2334_vanishes :
    (tab.r2334.full K N tab).Vanishes bad value :=
  r2334_ok.vanishes tab_ready (by decide +kernel)

theorem r2337_vanishes :
    (tab.r2337.full K N tab).Vanishes bad value :=
  r2337_ok.vanishes tab_ready (by decide +kernel)

theorem r2338_vanishes :
    (tab.r2338.full K N tab).Vanishes bad value :=
  r2338_ok.vanishes tab_ready (by decide +kernel)

theorem r2339_vanishes :
    (tab.r2339.full K N tab).Vanishes bad value :=
  r2339_ok.vanishes tab_ready (by decide +kernel)

theorem r2340_vanishes :
    (tab.r2340.full K N tab).Vanishes bad value :=
  r2340_ok.vanishes tab_ready (by decide +kernel)

theorem r2341_vanishes :
    (tab.r2341.full K N tab).Vanishes bad value :=
  r2341_ok.vanishes tab_ready (by decide +kernel)

theorem r2342_vanishes :
    (tab.r2342.full K N tab).Vanishes bad value :=
  r2342_ok.vanishes tab_ready (by decide +kernel)

theorem r2343_vanishes :
    (tab.r2343.full K N tab).Vanishes bad value :=
  r2343_ok.vanishes tab_ready (by decide +kernel)

theorem r2344_vanishes :
    (tab.r2344.full K N tab).Vanishes bad value :=
  r2344_ok.vanishes tab_ready (by decide +kernel)

theorem r2345_vanishes :
    (tab.r2345.full K N tab).Vanishes bad value :=
  r2345_ok.vanishes tab_ready (by decide +kernel)

theorem r2346_vanishes :
    (tab.r2346.full K N tab).Vanishes bad value :=
  r2346_ok.vanishes tab_ready (by decide +kernel)

theorem r2347_vanishes :
    (tab.r2347.full K N tab).Vanishes bad value :=
  r2347_ok.vanishes tab_ready (by decide +kernel)

theorem r2349_vanishes :
    (tab.r2349.full K N tab).Vanishes bad value :=
  r2349_ok.vanishes tab_ready (by decide +kernel)

theorem r2350_vanishes :
    (tab.r2350.full K N tab).Vanishes bad value :=
  r2350_ok.vanishes tab_ready (by decide +kernel)

theorem r2351_vanishes :
    (tab.r2351.full K N tab).Vanishes bad value :=
  r2351_ok.vanishes tab_ready (by decide +kernel)

theorem r2353_vanishes :
    (tab.r2353.full K N tab).Vanishes bad value :=
  r2353_ok.vanishes tab_ready (by decide +kernel)

theorem r2354_vanishes :
    (tab.r2354.full K N tab).Vanishes bad value :=
  r2354_ok.vanishes tab_ready (by decide +kernel)

theorem r2355_vanishes :
    (tab.r2355.full K N tab).Vanishes bad value :=
  r2355_ok.vanishes tab_ready (by decide +kernel)

theorem r2356_vanishes :
    (tab.r2356.full K N tab).Vanishes bad value :=
  r2356_ok.vanishes tab_ready (by decide +kernel)

theorem r2357_vanishes :
    (tab.r2357.full K N tab).Vanishes bad value :=
  r2357_ok.vanishes tab_ready (by decide +kernel)

theorem r2359_vanishes :
    (tab.r2359.full K N tab).Vanishes bad value :=
  r2359_ok.vanishes tab_ready (by decide +kernel)

theorem r2360_vanishes :
    (tab.r2360.full K N tab).Vanishes bad value :=
  r2360_ok.vanishes tab_ready (by decide +kernel)

theorem r2361_vanishes :
    (tab.r2361.full K N tab).Vanishes bad value :=
  r2361_ok.vanishes tab_ready (by decide +kernel)

theorem r2362_vanishes :
    (tab.r2362.full K N tab).Vanishes bad value :=
  r2362_ok.vanishes tab_ready (by decide +kernel)

theorem r2363_vanishes :
    (tab.r2363.full K N tab).Vanishes bad value :=
  r2363_ok.vanishes tab_ready (by decide +kernel)

theorem r2364_vanishes :
    (tab.r2364.full K N tab).Vanishes bad value :=
  r2364_ok.vanishes tab_ready (by decide +kernel)

theorem r2365_vanishes :
    (tab.r2365.full K N tab).Vanishes bad value :=
  r2365_ok.vanishes tab_ready (by decide +kernel)

theorem r2366_vanishes :
    (tab.r2366.full K N tab).Vanishes bad value :=
  r2366_ok.vanishes tab_ready (by decide +kernel)

theorem r2367_vanishes :
    (tab.r2367.full K N tab).Vanishes bad value :=
  r2367_ok.vanishes tab_ready (by decide +kernel)

theorem r2368_vanishes :
    (tab.r2368.full K N tab).Vanishes bad value :=
  r2368_ok.vanishes tab_ready (by decide +kernel)

theorem r2369_vanishes :
    (tab.r2369.full K N tab).Vanishes bad value :=
  r2369_ok.vanishes tab_ready (by decide +kernel)

theorem r2370_vanishes :
    (tab.r2370.full K N tab).Vanishes bad value :=
  r2370_ok.vanishes tab_ready (by decide +kernel)

theorem r2372_vanishes :
    (tab.r2372.full K N tab).Vanishes bad value :=
  r2372_ok.vanishes tab_ready (by decide +kernel)

theorem r2374_vanishes :
    (tab.r2374.full K N tab).Vanishes bad value :=
  r2374_ok.vanishes tab_ready (by decide +kernel)

theorem r2375_vanishes :
    (tab.r2375.full K N tab).Vanishes bad value :=
  r2375_ok.vanishes tab_ready (by decide +kernel)

theorem r2378_vanishes :
    (tab.r2378.full K N tab).Vanishes bad value :=
  r2378_ok.vanishes tab_ready (by decide +kernel)

theorem r2379_vanishes :
    (tab.r2379.full K N tab).Vanishes bad value :=
  r2379_ok.vanishes tab_ready (by decide +kernel)

theorem r2381_vanishes :
    (tab.r2381.full K N tab).Vanishes bad value :=
  r2381_ok.vanishes tab_ready (by decide +kernel)

theorem r2382_vanishes :
    (tab.r2382.full K N tab).Vanishes bad value :=
  r2382_ok.vanishes tab_ready (by decide +kernel)

theorem r2383_vanishes :
    (tab.r2383.full K N tab).Vanishes bad value :=
  r2383_ok.vanishes tab_ready (by decide +kernel)

theorem r2384_vanishes :
    (tab.r2384.full K N tab).Vanishes bad value :=
  r2384_ok.vanishes tab_ready (by decide +kernel)

theorem r2385_vanishes :
    (tab.r2385.full K N tab).Vanishes bad value :=
  r2385_ok.vanishes tab_ready (by decide +kernel)

theorem r2386_vanishes :
    (tab.r2386.full K N tab).Vanishes bad value :=
  r2386_ok.vanishes tab_ready (by decide +kernel)

theorem r2387_vanishes :
    (tab.r2387.full K N tab).Vanishes bad value :=
  r2387_ok.vanishes tab_ready (by decide +kernel)

theorem r2388_vanishes :
    (tab.r2388.full K N tab).Vanishes bad value :=
  r2388_ok.vanishes tab_ready (by decide +kernel)

theorem r2389_vanishes :
    (tab.r2389.full K N tab).Vanishes bad value :=
  r2389_ok.vanishes tab_ready (by decide +kernel)

theorem r2392_vanishes :
    (tab.r2392.full K N tab).Vanishes bad value :=
  r2392_ok.vanishes tab_ready (by decide +kernel)

theorem r2393_vanishes :
    (tab.r2393.full K N tab).Vanishes bad value :=
  r2393_ok.vanishes tab_ready (by decide +kernel)

theorem r2399_vanishes :
    (tab.r2399.full K N tab).Vanishes bad value :=
  r2399_ok.vanishes tab_ready (by decide +kernel)

theorem r2400_vanishes :
    (tab.r2400.full K N tab).Vanishes bad value :=
  r2400_ok.vanishes tab_ready (by decide +kernel)

theorem r2402_vanishes :
    (tab.r2402.full K N tab).Vanishes bad value :=
  r2402_ok.vanishes tab_ready (by decide +kernel)

theorem r2403_vanishes :
    (tab.r2403.full K N tab).Vanishes bad value :=
  r2403_ok.vanishes tab_ready (by decide +kernel)

theorem r2408_vanishes :
    (tab.r2408.full K N tab).Vanishes bad value :=
  r2408_ok.vanishes tab_ready (by decide +kernel)

theorem r2409_vanishes :
    (tab.r2409.full K N tab).Vanishes bad value :=
  r2409_ok.vanishes tab_ready (by decide +kernel)

theorem r2410_vanishes :
    (tab.r2410.full K N tab).Vanishes bad value :=
  r2410_ok.vanishes tab_ready (by decide +kernel)

theorem r2411_vanishes :
    (tab.r2411.full K N tab).Vanishes bad value :=
  r2411_ok.vanishes tab_ready (by decide +kernel)

theorem r2412_vanishes :
    (tab.r2412.full K N tab).Vanishes bad value :=
  r2412_ok.vanishes tab_ready (by decide +kernel)

theorem r2413_vanishes :
    (tab.r2413.full K N tab).Vanishes bad value :=
  r2413_ok.vanishes tab_ready (by decide +kernel)

theorem r2414_vanishes :
    (tab.r2414.full K N tab).Vanishes bad value :=
  r2414_ok.vanishes tab_ready (by decide +kernel)

theorem r2416_vanishes :
    (tab.r2416.full K N tab).Vanishes bad value :=
  r2416_ok.vanishes tab_ready (by decide +kernel)

theorem r2417_vanishes :
    (tab.r2417.full K N tab).Vanishes bad value :=
  r2417_ok.vanishes tab_ready (by decide +kernel)

theorem r2420_vanishes :
    (tab.r2420.full K N tab).Vanishes bad value :=
  r2420_ok.vanishes tab_ready (by decide +kernel)

theorem r2421_vanishes :
    (tab.r2421.full K N tab).Vanishes bad value :=
  r2421_ok.vanishes tab_ready (by decide +kernel)

theorem r2422_vanishes :
    (tab.r2422.full K N tab).Vanishes bad value :=
  r2422_ok.vanishes tab_ready (by decide +kernel)

theorem r2441_vanishes :
    (tab.r2441.full K N tab).Vanishes bad value :=
  r2441_ok.vanishes tab_ready (by decide +kernel)

theorem r2444_vanishes :
    (tab.r2444.full K N tab).Vanishes bad value :=
  r2444_ok.vanishes tab_ready (by decide +kernel)

theorem r2445_vanishes :
    (tab.r2445.full K N tab).Vanishes bad value :=
  r2445_ok.vanishes tab_ready (by decide +kernel)

theorem r2446_vanishes :
    (tab.r2446.full K N tab).Vanishes bad value :=
  r2446_ok.vanishes tab_ready (by decide +kernel)

theorem r2450_vanishes :
    (tab.r2450.full K N tab).Vanishes bad value :=
  r2450_ok.vanishes tab_ready (by decide +kernel)

theorem r2452_vanishes :
    (tab.r2452.full K N tab).Vanishes bad value :=
  r2452_ok.vanishes tab_ready (by decide +kernel)

theorem r2453_vanishes :
    (tab.r2453.full K N tab).Vanishes bad value :=
  r2453_ok.vanishes tab_ready (by decide +kernel)

theorem r2454_vanishes :
    (tab.r2454.full K N tab).Vanishes bad value :=
  r2454_ok.vanishes tab_ready (by decide +kernel)

theorem r2455_vanishes :
    (tab.r2455.full K N tab).Vanishes bad value :=
  r2455_ok.vanishes tab_ready (by decide +kernel)

theorem r2456_vanishes :
    (tab.r2456.full K N tab).Vanishes bad value :=
  r2456_ok.vanishes tab_ready (by decide +kernel)

theorem r2457_vanishes :
    (tab.r2457.full K N tab).Vanishes bad value :=
  r2457_ok.vanishes tab_ready (by decide +kernel)

theorem r2463_vanishes :
    (tab.r2463.full K N tab).Vanishes bad value :=
  r2463_ok.vanishes tab_ready (by decide +kernel)

theorem r2466_vanishes :
    (tab.r2466.full K N tab).Vanishes bad value :=
  r2466_ok.vanishes tab_ready (by decide +kernel)

theorem r2467_vanishes :
    (tab.r2467.full K N tab).Vanishes bad value :=
  r2467_ok.vanishes tab_ready (by decide +kernel)

theorem r2473_vanishes :
    (tab.r2473.full K N tab).Vanishes bad value :=
  r2473_ok.vanishes tab_ready (by decide +kernel)

theorem r2474_vanishes :
    (tab.r2474.full K N tab).Vanishes bad value :=
  r2474_ok.vanishes tab_ready (by decide +kernel)

theorem r2475_vanishes :
    (tab.r2475.full K N tab).Vanishes bad value :=
  r2475_ok.vanishes tab_ready (by decide +kernel)

theorem r2476_vanishes :
    (tab.r2476.full K N tab).Vanishes bad value :=
  r2476_ok.vanishes tab_ready (by decide +kernel)

theorem r2477_vanishes :
    (tab.r2477.full K N tab).Vanishes bad value :=
  r2477_ok.vanishes tab_ready (by decide +kernel)

theorem r2479_vanishes :
    (tab.r2479.full K N tab).Vanishes bad value :=
  r2479_ok.vanishes tab_ready (by decide +kernel)

theorem r2480_vanishes :
    (tab.r2480.full K N tab).Vanishes bad value :=
  r2480_ok.vanishes tab_ready (by decide +kernel)

theorem r2481_vanishes :
    (tab.r2481.full K N tab).Vanishes bad value :=
  r2481_ok.vanishes tab_ready (by decide +kernel)

theorem r2483_vanishes :
    (tab.r2483.full K N tab).Vanishes bad value :=
  r2483_ok.vanishes tab_ready (by decide +kernel)

theorem r2489_vanishes :
    (tab.r2489.full K N tab).Vanishes bad value :=
  r2489_ok.vanishes tab_ready (by decide +kernel)

theorem r2490_vanishes :
    (tab.r2490.full K N tab).Vanishes bad value :=
  r2490_ok.vanishes tab_ready (by decide +kernel)

theorem r2491_vanishes :
    (tab.r2491.full K N tab).Vanishes bad value :=
  r2491_ok.vanishes tab_ready (by decide +kernel)

theorem r2492_vanishes :
    (tab.r2492.full K N tab).Vanishes bad value :=
  r2492_ok.vanishes tab_ready (by decide +kernel)

theorem r2493_vanishes :
    (tab.r2493.full K N tab).Vanishes bad value :=
  r2493_ok.vanishes tab_ready (by decide +kernel)

end QED.FourLoop.LoopC.NumC.System
