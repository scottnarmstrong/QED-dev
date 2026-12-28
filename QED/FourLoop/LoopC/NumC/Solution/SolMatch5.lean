/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System.Vanish5
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion1
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 5

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System.Vanish5` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match5_0`
number_text match5_0_bits "
180004000080000008002024100000184000006000d00000000000000000000000070002008800000040400000004008
000000000000c00000003000000000000000000000000200000044000080042000008000000000000000002000000000
000000001000000008000100000000000143000000000100010000000000000000000200a00800000000080000000000
000000000020000000000000000000010000000000010002000000000000000000000000000061000400200000000000
0000400000000000004000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match5_0 : List (ℕ × Form) :=
  [(158, System.tab.r2421.full System.K N System.tab), (214, System.tab.r2166.full System.K N
  System.tab), (277, System.tab.r2143.full System.K N System.tab), (290, System.tab.r2493.full
  System.K N System.tab), (304, System.tab.r2178.full System.K N System.tab), (309,
  System.tab.r2202.full System.K N System.tab), (310, System.tab.r2197.full System.K N
  System.tab), (425, System.tab.r2375.full System.K N System.tab), (440, System.tab.r2203.full
  System.K N System.tab), (488, System.tab.r2277.full System.K N System.tab), (573,
  System.tab.r2153.full System.K N System.tab), (659, System.tab.r2473.full System.K N
  System.tab), (699, System.tab.r2317.full System.K N System.tab), (709, System.tab.r2333.full
  System.K N System.tab), (711, System.tab.r2192.full System.K N System.tab), (721,
  System.tab.r2183.full System.K N System.tab), (800, System.tab.r2152.full System.K N
  System.tab), (816, System.tab.r2490.full System.K N System.tab), (856, System.tab.r2452.full
  System.K N System.tab), (857, System.tab.r2441.full System.K N System.tab), (862,
  System.tab.r2293.full System.K N System.tab), (864, System.tab.r2491.full System.K N
  System.tab), (912, System.tab.r2476.full System.K N System.tab), (931, System.tab.r2340.full
  System.K N System.tab), (964, System.tab.r2184.full System.K N System.tab), (1037,
  System.tab.r2162.full System.K N System.tab), (1111, System.tab.r2450.full System.K N
  System.tab), (1133, System.tab.r2334.full System.K N System.tab), (1138, System.tab.r2455.full
  System.K N System.tab), (1151, System.tab.r2300.full System.K N System.tab), (1170,
  System.tab.r2480.full System.K N System.tab), (1174, System.tab.r2150.full System.K N
  System.tab), (1201, System.tab.r2266.full System.K N System.tab), (1300, System.tab.r2154.full
  System.K N System.tab), (1301, System.tab.r2147.full System.K N System.tab), (1334,
  System.tab.r2318.full System.K N System.tab), (1335, System.tab.r2322.full System.K N
  System.tab), (1387, System.tab.r2444.full System.K N System.tab), (1398, System.tab.r2306.full
  System.K N System.tab), (1430, System.tab.r2290.full System.K N System.tab), (1438,
  System.tab.r2489.full System.K N System.tab), (1467, System.tab.r2453.full System.K N
  System.tab), (1471, System.tab.r2304.full System.K N System.tab), (1481, System.tab.r2275.full
  System.K N System.tab), (1496, System.tab.r2477.full System.K N System.tab), (1497,
  System.tab.r2163.full System.K N System.tab), (1498, System.tab.r2161.full System.K N
  System.tab), (1596, System.tab.r2146.full System.K N System.tab), (1598, System.tab.r2149.full
  System.K N System.tab), (1599, System.tab.r2156.full System.K N System.tab), (1613,
  System.tab.r2446.full System.K N System.tab), (1614, System.tab.r2445.full System.K N
  System.tab), (1638, System.tab.r2481.full System.K N System.tab), (1643, System.tab.r2151.full
  System.K N System.tab), (1644, System.tab.r2144.full System.K N System.tab), (1668,
  System.tab.r2173.full System.K N System.tab), (1674, System.tab.r2417.full System.K N
  System.tab), (1677, System.tab.r2420.full System.K N System.tab), (1685, System.tab.r2294.full
  System.K N System.tab), (1699, System.tab.r2195.full System.K N System.tab), (1727,
  System.tab.r2148.full System.K N System.tab), (1746, System.tab.r2370.full System.K N
  System.tab), (1763, System.tab.r2176.full System.K N System.tab), (1764, System.tab.r2189.full
  System.K N System.tab)]

theorem match5_0_ok : (Nat.beq (bitsOf match5_0) match5_0_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match5_0) = true := by
  decide +kernel

theorem match5_0_vanish : RowsVanish bad System.value match5_0 :=
  ⟨System.r2421_vanishes, System.r2166_vanishes, System.r2143_vanishes, System.r2493_vanishes,
  System.r2178_vanishes, System.r2202_vanishes, System.r2197_vanishes, System.r2375_vanishes,
  System.r2203_vanishes, System.r2277_vanishes, System.r2153_vanishes, System.r2473_vanishes,
  System.r2317_vanishes, System.r2333_vanishes, System.r2192_vanishes, System.r2183_vanishes,
  System.r2152_vanishes, System.r2490_vanishes, System.r2452_vanishes, System.r2441_vanishes,
  System.r2293_vanishes, System.r2491_vanishes, System.r2476_vanishes, System.r2340_vanishes,
  System.r2184_vanishes, System.r2162_vanishes, System.r2450_vanishes, System.r2334_vanishes,
  System.r2455_vanishes, System.r2300_vanishes, System.r2480_vanishes, System.r2150_vanishes,
  System.r2266_vanishes, System.r2154_vanishes, System.r2147_vanishes, System.r2318_vanishes,
  System.r2322_vanishes, System.r2444_vanishes, System.r2306_vanishes, System.r2290_vanishes,
  System.r2489_vanishes, System.r2453_vanishes, System.r2304_vanishes, System.r2275_vanishes,
  System.r2477_vanishes, System.r2163_vanishes, System.r2161_vanishes, System.r2146_vanishes,
  System.r2149_vanishes, System.r2156_vanishes, System.r2446_vanishes, System.r2445_vanishes,
  System.r2481_vanishes, System.r2151_vanishes, System.r2144_vanishes, System.r2173_vanishes,
  System.r2417_vanishes, System.r2420_vanishes, System.r2294_vanishes, System.r2195_vanishes,
  System.r2148_vanishes, System.r2370_vanishes, System.r2176_vanishes, System.r2189_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match5_1`
number_text match5_1_bits "
b4000000200000030108010000000080c400000000000030000000283090000e0001a300006000000000081ce0000800
0780c0000000004000031c0100002000000100000000000060008010000000000006e000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match5_1 : List (ℕ × Form) :=
  [(1765, System.tab.r2180.full System.K N System.tab), (1766, System.tab.r2187.full System.K N
  System.tab), (1767, System.tab.r2175.full System.K N System.tab), (1769, System.tab.r2392.full
  System.K N System.tab), (1770, System.tab.r2378.full System.K N System.tab), (1820,
  System.tab.r2331.full System.K N System.tab), (1831, System.tab.r2479.full System.K N
  System.tab), (1845, System.tab.r2402.full System.K N System.tab), (1846, System.tab.r2350.full
  System.K N System.tab), (1896, System.tab.r2454.full System.K N System.tab), (1925,
  System.tab.r2321.full System.K N System.tab), (1944, System.tab.r2345.full System.K N
  System.tab), (1954, System.tab.r2295.full System.K N System.tab), (1955, System.tab.r2281.full
  System.K N System.tab), (1956, System.tab.r2368.full System.K N System.tab), (1960,
  System.tab.r2323.full System.K N System.tab), (1961, System.tab.r2248.full System.K N
  System.tab), (1982, System.tab.r2194.full System.K N System.tab), (2022, System.tab.r2155.full
  System.K N System.tab), (2023, System.tab.r2145.full System.K N System.tab), (2031,
  System.tab.r2289.full System.K N System.tab), (2032, System.tab.r2241.full System.K N
  System.tab), (2033, System.tab.r2387.full System.K N System.tab), (2034, System.tab.r2282.full
  System.K N System.tab), (2051, System.tab.r2347.full System.K N System.tab), (2069,
  System.tab.r2466.full System.K N System.tab), (2070, System.tab.r2467.full System.K N
  System.tab), (2071, System.tab.r2463.full System.K N System.tab), (2074, System.tab.r2215.full
  System.K N System.tab), (2075, System.tab.r2214.full System.K N System.tab), (2076,
  System.tab.r2213.full System.K N System.tab), (2083, System.tab.r2196.full System.K N
  System.tab), (2125, System.tab.r2265.full System.K N System.tab), (2126, System.tab.r2211.full
  System.K N System.tab), (2144, System.tab.r2311.full System.K N System.tab), (2145,
  System.tab.r2309.full System.K N System.tab), (2149, System.tab.r2400.full System.K N
  System.tab), (2151, System.tab.r2393.full System.K N System.tab), (2152, System.tab.r2343.full
  System.K N System.tab), (2169, System.tab.r2185.full System.K N System.tab), (2170,
  System.tab.r2182.full System.K N System.tab), (2171, System.tab.r2186.full System.K N
  System.tab), (2188, System.tab.r2483.full System.K N System.tab), (2191, System.tab.r2299.full
  System.K N System.tab), (2196, System.tab.r2369.full System.K N System.tab), (2197,
  System.tab.r2388.full System.K N System.tab), (2203, System.tab.r2210.full System.K N
  System.tab), (2205, System.tab.r2278.full System.K N System.tab), (2236, System.tab.r2475.full
  System.K N System.tab), (2237, System.tab.r2474.full System.K N System.tab), (2290,
  System.tab.r2349.full System.K N System.tab), (2294, System.tab.r2422.full System.K N
  System.tab), (2295, System.tab.r2416.full System.K N System.tab), (2303, System.tab.r2292.full
  System.K N System.tab), (2336, System.tab.r2142.full System.K N System.tab), (2347,
  System.tab.r2492.full System.K N System.tab), (2352, System.tab.r2208.full System.K N
  System.tab), (2360, System.tab.r2174.full System.K N System.tab), (2361, System.tab.r2177.full
  System.K N System.tab), (2389, System.tab.r2364.full System.K N System.tab), (2418,
  System.tab.r2157.full System.K N System.tab), (2420, System.tab.r2308.full System.K N
  System.tab), (2421, System.tab.r2298.full System.K N System.tab), (2423, System.tab.r2389.full
  System.K N System.tab)]

theorem match5_1_ok : (Nat.beq (bitsOf match5_1) match5_1_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match5_1) = true := by
  decide +kernel

theorem match5_1_vanish : RowsVanish bad System.value match5_1 :=
  ⟨System.r2180_vanishes, System.r2187_vanishes, System.r2175_vanishes, System.r2392_vanishes,
  System.r2378_vanishes, System.r2331_vanishes, System.r2479_vanishes, System.r2402_vanishes,
  System.r2350_vanishes, System.r2454_vanishes, System.r2321_vanishes, System.r2345_vanishes,
  System.r2295_vanishes, System.r2281_vanishes, System.r2368_vanishes, System.r2323_vanishes,
  System.r2248_vanishes, System.r2194_vanishes, System.r2155_vanishes, System.r2145_vanishes,
  System.r2289_vanishes, System.r2241_vanishes, System.r2387_vanishes, System.r2282_vanishes,
  System.r2347_vanishes, System.r2466_vanishes, System.r2467_vanishes, System.r2463_vanishes,
  System.r2215_vanishes, System.r2214_vanishes, System.r2213_vanishes, System.r2196_vanishes,
  System.r2265_vanishes, System.r2211_vanishes, System.r2311_vanishes, System.r2309_vanishes,
  System.r2400_vanishes, System.r2393_vanishes, System.r2343_vanishes, System.r2185_vanishes,
  System.r2182_vanishes, System.r2186_vanishes, System.r2483_vanishes, System.r2299_vanishes,
  System.r2369_vanishes, System.r2388_vanishes, System.r2210_vanishes, System.r2278_vanishes,
  System.r2475_vanishes, System.r2474_vanishes, System.r2349_vanishes, System.r2422_vanishes,
  System.r2416_vanishes, System.r2292_vanishes, System.r2142_vanishes, System.r2492_vanishes,
  System.r2208_vanishes, System.r2174_vanishes, System.r2177_vanishes, System.r2364_vanishes,
  System.r2157_vanishes, System.r2308_vanishes, System.r2298_vanishes, System.r2389_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match5_2`
number_text match5_2_bits "
20001e036400000000000020000040000000001000104000000000000020040000001500200080008000000003c00000
080043f000007a22000080000c0410007f17000000000060800000070000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match5_2 : List (ℕ × Form) :=
  [(2424, System.tab.r2399.full System.K N System.tab), (2425, System.tab.r2337.full System.K N
  System.tab), (2426, System.tab.r2223.full System.K N System.tab), (2455, System.tab.r2325.full
  System.K N System.tab), (2461, System.tab.r2414.full System.K N System.tab), (2462,
  System.tab.r2412.full System.K N System.tab), (2504, System.tab.r2280.full System.K N
  System.tab), (2505, System.tab.r2374.full System.K N System.tab), (2506, System.tab.r2372.full
  System.K N System.tab), (2508, System.tab.r2365.full System.K N System.tab), (2512,
  System.tab.r2268.full System.K N System.tab), (2513, System.tab.r2267.full System.K N
  System.tab), (2514, System.tab.r2411.full System.K N System.tab), (2515, System.tab.r2327.full
  System.K N System.tab), (2516, System.tab.r2315.full System.K N System.tab), (2517,
  System.tab.r2207.full System.K N System.tab), (2518, System.tab.r2206.full System.K N
  System.tab), (2532, System.tab.r2140.full System.K N System.tab), (2538, System.tab.r2276.full
  System.K N System.tab), (2546, System.tab.r2209.full System.K N System.tab), (2547,
  System.tab.r2205.full System.K N System.tab), (2567, System.tab.r2259.full System.K N
  System.tab), (2585, System.tab.r2410.full System.K N System.tab), (2589, System.tab.r2353.full
  System.K N System.tab), (2593, System.tab.r2296.full System.K N System.tab), (2595,
  System.tab.r2413.full System.K N System.tab), (2596, System.tab.r2379.full System.K N
  System.tab), (2597, System.tab.r2409.full System.K N System.tab), (2598, System.tab.r2307.full
  System.K N System.tab), (2620, System.tab.r2363.full System.K N System.tab), (2621,
  System.tab.r2362.full System.K N System.tab), (2622, System.tab.r2354.full System.K N
  System.tab), (2623, System.tab.r2361.full System.K N System.tab), (2624, System.tab.r2366.full
  System.K N System.tab), (2625, System.tab.r2355.full System.K N System.tab), (2630,
  System.tab.r2314.full System.K N System.tab), (2643, System.tab.r2257.full System.K N
  System.tab), (2670, System.tab.r2235.full System.K N System.tab), (2671, System.tab.r2330.full
  System.K N System.tab), (2672, System.tab.r2329.full System.K N System.tab), (2673,
  System.tab.r2313.full System.K N System.tab), (2711, System.tab.r2383.full System.K N
  System.tab), (2727, System.tab.r2138.full System.K N System.tab), (2741, System.tab.r2279.full
  System.K N System.tab), (2752, System.tab.r2291.full System.K N System.tab), (2754,
  System.tab.r2356.full System.K N System.tab), (2756, System.tab.r2263.full System.K N
  System.tab), (2786, System.tab.r2272.full System.K N System.tab), (2797, System.tab.r2288.full
  System.K N System.tab), (2854, System.tab.r2137.full System.K N System.tab), (2860,
  System.tab.r2320.full System.K N System.tab), (2876, System.tab.r2225.full System.K N
  System.tab), (2918, System.tab.r2341.full System.K N System.tab), (2941, System.tab.r2139.full
  System.K N System.tab), (2994, System.tab.r2367.full System.K N System.tab), (2997,
  System.tab.r2408.full System.K N System.tab), (2998, System.tab.r2385.full System.K N
  System.tab), (3000, System.tab.r2287.full System.K N System.tab), (3001, System.tab.r2245.full
  System.K N System.tab), (3009, System.tab.r2386.full System.K N System.tab), (3010,
  System.tab.r2226.full System.K N System.tab), (3011, System.tab.r2346.full System.K N
  System.tab), (3012, System.tab.r2359.full System.K N System.tab), (3029, System.tab.r2136.full
  System.K N System.tab)]

theorem match5_2_ok : (Nat.beq (bitsOf match5_2) match5_2_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match5_2) = true := by
  decide +kernel

theorem match5_2_vanish : RowsVanish bad System.value match5_2 :=
  ⟨System.r2399_vanishes, System.r2337_vanishes, System.r2223_vanishes, System.r2325_vanishes,
  System.r2414_vanishes, System.r2412_vanishes, System.r2280_vanishes, System.r2374_vanishes,
  System.r2372_vanishes, System.r2365_vanishes, System.r2268_vanishes, System.r2267_vanishes,
  System.r2411_vanishes, System.r2327_vanishes, System.r2315_vanishes, System.r2207_vanishes,
  System.r2206_vanishes, System.r2140_vanishes, System.r2276_vanishes, System.r2209_vanishes,
  System.r2205_vanishes, System.r2259_vanishes, System.r2410_vanishes, System.r2353_vanishes,
  System.r2296_vanishes, System.r2413_vanishes, System.r2379_vanishes, System.r2409_vanishes,
  System.r2307_vanishes, System.r2363_vanishes, System.r2362_vanishes, System.r2354_vanishes,
  System.r2361_vanishes, System.r2366_vanishes, System.r2355_vanishes, System.r2314_vanishes,
  System.r2257_vanishes, System.r2235_vanishes, System.r2330_vanishes, System.r2329_vanishes,
  System.r2313_vanishes, System.r2383_vanishes, System.r2138_vanishes, System.r2279_vanishes,
  System.r2291_vanishes, System.r2356_vanishes, System.r2263_vanishes, System.r2272_vanishes,
  System.r2288_vanishes, System.r2137_vanishes, System.r2320_vanishes, System.r2225_vanishes,
  System.r2341_vanishes, System.r2139_vanishes, System.r2367_vanishes, System.r2408_vanishes,
  System.r2385_vanishes, System.r2287_vanishes, System.r2245_vanishes, System.r2386_vanishes,
  System.r2226_vanishes, System.r2346_vanishes, System.r2359_vanishes, System.r2136_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match5_3`
number_text match5_3_bits "
18220002000100400040000002000100000002c000220000000080200020443c03fe0003e4cb850108e00400000a0400
040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match5_3 : List (ℕ × Form) :=
  [(3030, System.tab.r2381.full System.K N System.tab), (3046, System.tab.r2256.full System.K N
  System.tab), (3053, System.tab.r2236.full System.K N System.tab), (3055, System.tab.r2141.full
  System.K N System.tab), (3078, System.tab.r2250.full System.K N System.tab), (3089,
  System.tab.r2264.full System.K N System.tab), (3090, System.tab.r2262.full System.K N
  System.tab), (3091, System.tab.r2351.full System.K N System.tab), (3095, System.tab.r2274.full
  System.K N System.tab), (3100, System.tab.r2384.full System.K N System.tab), (3108,
  System.tab.r2382.full System.K N System.tab), (3110, System.tab.r2360.full System.K N
  System.tab), (3115, System.tab.r2261.full System.K N System.tab), (3116, System.tab.r2339.full
  System.K N System.tab), (3117, System.tab.r2243.full System.K N System.tab), (3119,
  System.tab.r2338.full System.K N System.tab), (3122, System.tab.r2357.full System.K N
  System.tab), (3123, System.tab.r2271.full System.K N System.tab), (3126, System.tab.r2230.full
  System.K N System.tab), (3129, System.tab.r2260.full System.K N System.tab), (3130,
  System.tab.r2258.full System.K N System.tab), (3131, System.tab.r2234.full System.K N
  System.tab), (3132, System.tab.r2251.full System.K N System.tab), (3133, System.tab.r2240.full
  System.K N System.tab), (3149, System.tab.r2238.full System.K N System.tab), (3150,
  System.tab.r2233.full System.K N System.tab), (3151, System.tab.r2232.full System.K N
  System.tab), (3152, System.tab.r2229.full System.K N System.tab), (3153, System.tab.r2228.full
  System.K N System.tab), (3154, System.tab.r2224.full System.K N System.tab), (3155,
  System.tab.r2221.full System.K N System.tab), (3156, System.tab.r2222.full System.K N
  System.tab), (3157, System.tab.r2252.full System.K N System.tab), (3166, System.tab.r2247.full
  System.K N System.tab), (3167, System.tab.r2231.full System.K N System.tab), (3168,
  System.tab.r2244.full System.K N System.tab), (3169, System.tab.r2220.full System.K N
  System.tab), (3174, System.tab.r2219.full System.K N System.tab), (3178, System.tab.r2216.full
  System.K N System.tab), (3185, System.tab.r2190.full System.K N System.tab), (3201,
  System.tab.r2457.full System.K N System.tab), (3211, System.tab.r2217.full System.K N
  System.tab), (3245, System.tab.r2242.full System.K N System.tab), (3249, System.tab.r2319.full
  System.K N System.tab), (3266, System.tab.r2332.full System.K N System.tab), (3267,
  System.tab.r2198.full System.K N System.tab), (3269, System.tab.r2403.full System.K N
  System.tab), (3300, System.tab.r2249.full System.K N System.tab), (3317, System.tab.r2270.full
  System.K N System.tab), (3346, System.tab.r2181.full System.K N System.tab), (3362,
  System.tab.r2254.full System.K N System.tab), (3372, System.tab.r2342.full System.K N
  System.tab), (3389, System.tab.r2269.full System.K N System.tab), (3405, System.tab.r2344.full
  System.K N System.tab), (3409, System.tab.r2253.full System.K N System.tab), (3415,
  System.tab.r2188.full System.K N System.tab), (3416, System.tab.r2456.full System.K N
  System.tab)]

theorem match5_3_ok : (Nat.beq (bitsOf match5_3) match5_3_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match5_3) = true := by
  decide +kernel

theorem match5_3_vanish : RowsVanish bad System.value match5_3 :=
  ⟨System.r2381_vanishes, System.r2256_vanishes, System.r2236_vanishes, System.r2141_vanishes,
  System.r2250_vanishes, System.r2264_vanishes, System.r2262_vanishes, System.r2351_vanishes,
  System.r2274_vanishes, System.r2384_vanishes, System.r2382_vanishes, System.r2360_vanishes,
  System.r2261_vanishes, System.r2339_vanishes, System.r2243_vanishes, System.r2338_vanishes,
  System.r2357_vanishes, System.r2271_vanishes, System.r2230_vanishes, System.r2260_vanishes,
  System.r2258_vanishes, System.r2234_vanishes, System.r2251_vanishes, System.r2240_vanishes,
  System.r2238_vanishes, System.r2233_vanishes, System.r2232_vanishes, System.r2229_vanishes,
  System.r2228_vanishes, System.r2224_vanishes, System.r2221_vanishes, System.r2222_vanishes,
  System.r2252_vanishes, System.r2247_vanishes, System.r2231_vanishes, System.r2244_vanishes,
  System.r2220_vanishes, System.r2219_vanishes, System.r2216_vanishes, System.r2190_vanishes,
  System.r2457_vanishes, System.r2217_vanishes, System.r2242_vanishes, System.r2319_vanishes,
  System.r2332_vanishes, System.r2198_vanishes, System.r2403_vanishes, System.r2249_vanishes,
  System.r2270_vanishes, System.r2181_vanishes, System.r2254_vanishes, System.r2342_vanishes,
  System.r2269_vanishes, System.r2344_vanishes, System.r2253_vanishes, System.r2188_vanishes,
  System.r2456_vanishes, trivial⟩

theorem match5 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match5_0_bits match5_1_bits) (Nat.lor match5_2_bits match5_3_bits)) :=
  (((Bits.of_portion portion1 _ match5_0_ok (match5_0_vanish))).or
    ((Bits.of_portion portion1 _ match5_1_ok (match5_1_vanish)))).or
    (((Bits.of_portion portion1 _ match5_2_ok (match5_2_vanish))).or
    ((Bits.of_portion portion1 _ match5_3_ok (match5_3_vanish))))

end QED.FourLoop.LoopC.NumC.Solution
