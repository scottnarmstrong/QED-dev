/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Vanish6
public import QED.FourLoop.LoopB.NumB.System.SolData
public import QED.FourLoop.LoopB.RenumberText
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 6

The stored forms are those of the certificates of the file `Vanish6` in the new order of the
columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match6_0`
number_text match6_0_bits "
100000000000400000000320018000000000000011000000000100000180001000000002000000040000000000008000
800000000090040000000000080100000010000000000000000000040000000080000008000001000000000000001800
000000000000000800000008880000400004000000000800002000300000008000004000000000000100000008000000
000000001041000000080010000612803803004800000000222400"

/-- Certificates with the numbers of their relations. -/
noncomputable def match6_0 : List (ℕ × Form) :=
  [(10, tab.r2406.full K N tab), (13, tab.r2283.full K N tab), (17, tab.r2563.full K N tab), (21,
  tab.r2306.full K N tab), (59, tab.r2305.full K N tab), (62, tab.r2307.full K N tab), (72,
  tab.r2333.full K N tab), (73, tab.r2338.full K N tab), (83, tab.r2557.full K N tab), (84,
  tab.r2561.full K N tab), (85, tab.r2465.full K N tab), (95, tab.r2519.full K N tab), (97,
  tab.r2285.full K N tab), (100, tab.r2286.full K N tab), (105, tab.r2311.full K N tab), (106,
  tab.r2405.full K N tab), (124, tab.r2292.full K N tab), (139, tab.r2322.full K N tab), (168,
  tab.r2455.full K N tab), (174, tab.r2449.full K N tab), (180, tab.r2458.full K N tab), (243,
  tab.r2402.full K N tab), (272, tab.r2517.full K N tab), (326, tab.r2325.full K N tab), (351,
  tab.r2374.full K N tab), (380, tab.r2461.full K N tab), (381, tab.r2460.full K N tab), (397,
  tab.r2518.full K N tab), (419, tab.r2553.full K N tab), (458, tab.r2516.full K N tab), (478,
  tab.r2462.full K N tab), (499, tab.r2399.full K N tab), (503, tab.r2397.full K N tab), (507,
  tab.r2328.full K N tab), (539, tab.r2330.full K N tab), (611, tab.r2459.full K N tab), (612,
  tab.r2456.full K N tab), (672, tab.r2536.full K N tab), (699, tab.r2404.full K N tab), (727,
  tab.r2453.full K N tab), (762, tab.r2450.full K N tab), (844, tab.r2537.full K N tab), (872,
  tab.r2398.full K N tab), (883, tab.r2400.full K N tab), (930, tab.r2454.full K N tab), (940,
  tab.r2329.full K N tab), (943, tab.r2319.full K N tab), (983, tab.r2438.full K N tab), (999,
  tab.r2376.full K N tab), (1050, tab.r2401.full K N tab), (1081, tab.r2288.full K N tab), (1116,
  tab.r2375.full K N tab), (1135, tab.r2539.full K N tab), (1136, tab.r2538.full K N tab), (1160,
  tab.r2304.full K N tab), (1200, tab.r2377.full K N tab), (1204, tab.r2290.full K N tab), (1263,
  tab.r2550.full K N tab), (1264, tab.r2549.full K N tab), (1277, tab.r2467.full K N tab), (1280,
  tab.r2511.full K N tab), (1281, tab.r2515.full K N tab), (1318, tab.r2378.full K N tab), (1364,
  tab.r2552.full K N tab)]

theorem match6_0_ok : (Nat.beq (bitsOf match6_0) match6_0_bits &&
    matchAll (renum K solPerm) (sol.f) match6_0) = true := by
  decide +kernel

theorem match6_0_vanish : RowsVanish bad value match6_0 :=
  ⟨r2406_vanishes, r2283_vanishes, r2563_vanishes, r2306_vanishes, r2305_vanishes, r2307_vanishes,
  r2333_vanishes, r2338_vanishes, r2557_vanishes, r2561_vanishes, r2465_vanishes, r2519_vanishes,
  r2285_vanishes, r2286_vanishes, r2311_vanishes, r2405_vanishes, r2292_vanishes, r2322_vanishes,
  r2455_vanishes, r2449_vanishes, r2458_vanishes, r2402_vanishes, r2517_vanishes, r2325_vanishes,
  r2374_vanishes, r2461_vanishes, r2460_vanishes, r2518_vanishes, r2553_vanishes, r2516_vanishes,
  r2462_vanishes, r2399_vanishes, r2397_vanishes, r2328_vanishes, r2330_vanishes, r2459_vanishes,
  r2456_vanishes, r2536_vanishes, r2404_vanishes, r2453_vanishes, r2450_vanishes, r2537_vanishes,
  r2398_vanishes, r2400_vanishes, r2454_vanishes, r2329_vanishes, r2319_vanishes, r2438_vanishes,
  r2376_vanishes, r2401_vanishes, r2288_vanishes, r2375_vanishes, r2539_vanishes, r2538_vanishes,
  r2304_vanishes, r2377_vanishes, r2290_vanishes, r2550_vanishes, r2549_vanishes, r2467_vanishes,
  r2511_vanishes, r2515_vanishes, r2378_vanishes, r2552_vanishes, trivial⟩

-- the numbers of the certificates in the list `match6_1`
number_text match6_1_bits "
248021400088118012004002cc5c0000000000000000002000000c180000040000000000000000000000000000080000
08c300002000208000000001000001000000401800008c0004840001000000404001000600000000000f00600e000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match6_1 : List (ℕ × Form) :=
  [(1365, tab.r2551.full K N tab), (1366, tab.r2545.full K N tab), (1367, tab.r2544.full K N tab),
  (1377, tab.r2547.full K N tab), (1378, tab.r2546.full K N tab), (1388, tab.r2505.full K N tab),
  (1389, tab.r2479.full K N tab), (1390, tab.r2492.full K N tab), (1391, tab.r2528.full K N tab),
  (1437, tab.r2324.full K N tab), (1438, tab.r2321.full K N tab), (1452, tab.r2535.full K N tab),
  (1466, tab.r2524.full K N tab), (1474, tab.r2448.full K N tab), (1500, tab.r2359.full K N tab),
  (1518, tab.r2543.full K N tab), (1523, tab.r2564.full K N tab), (1526, tab.r2532.full K N tab),
  (1542, tab.r2523.full K N tab), (1543, tab.r2526.full K N tab), (1547, tab.r2446.full K N tab),
  (1567, tab.r2542.full K N tab), (1568, tab.r2541.full K N tab), (1578, tab.r2508.full K N tab),
  (1604, tab.r2318.full K N tab), (1628, tab.r2420.full K N tab), (1667, tab.r2534.full K N tab),
  (1673, tab.r2527.full K N tab), (1689, tab.r2315.full K N tab), (1708, tab.r2373.full K N tab),
  (1709, tab.r2295.full K N tab), (1714, tab.r2499.full K N tab), (1715, tab.r2452.full K N tab),
  (1719, tab.r2418.full K N tab), (1743, tab.r2327.full K N tab), (1862, tab.r2281.full K N tab),
  (1887, tab.r2368.full K N tab), (1888, tab.r2443.full K N tab), (1894, tab.r2345.full K N tab),
  (1895, tab.r2344.full K N tab), (1921, tab.r2301.full K N tab), (1998, tab.r2525.full K N tab),
  (1999, tab.r2513.full K N tab), (2000, tab.r2514.full K N tab), (2002, tab.r2509.full K N tab),
  (2006, tab.r2396.full K N tab), (2007, tab.r2395.full K N tab), (2010, tab.r2531.full K N tab),
  (2011, tab.r2530.full K N tab), (2013, tab.r2471.full K N tab), (2026, tab.r2409.full K N tab),
  (2037, tab.r2417.full K N tab), (2040, tab.r2533.full K N tab), (2051, tab.r2504.full K N tab),
  (2052, tab.r2313.full K N tab), (2056, tab.r2414.full K N tab), (2063, tab.r2291.full K N tab),
  (2067, tab.r2298.full K N tab), (2082, tab.r2488.full K N tab), (2084, tab.r2469.full K N tab),
  (2089, tab.r2294.full K N tab), (2099, tab.r2521.full K N tab), (2102, tab.r2437.full K N tab),
  (2105, tab.r2481.full K N tab)]

theorem match6_1_ok : (Nat.beq (bitsOf match6_1) match6_1_bits &&
    matchAll (renum K solPerm) (sol.f) match6_1) = true := by
  decide +kernel

theorem match6_1_vanish : RowsVanish bad value match6_1 :=
  ⟨r2551_vanishes, r2545_vanishes, r2544_vanishes, r2547_vanishes, r2546_vanishes, r2505_vanishes,
  r2479_vanishes, r2492_vanishes, r2528_vanishes, r2324_vanishes, r2321_vanishes, r2535_vanishes,
  r2524_vanishes, r2448_vanishes, r2359_vanishes, r2543_vanishes, r2564_vanishes, r2532_vanishes,
  r2523_vanishes, r2526_vanishes, r2446_vanishes, r2542_vanishes, r2541_vanishes, r2508_vanishes,
  r2318_vanishes, r2420_vanishes, r2534_vanishes, r2527_vanishes, r2315_vanishes, r2373_vanishes,
  r2295_vanishes, r2499_vanishes, r2452_vanishes, r2418_vanishes, r2327_vanishes, r2281_vanishes,
  r2368_vanishes, r2443_vanishes, r2345_vanishes, r2344_vanishes, r2301_vanishes, r2525_vanishes,
  r2513_vanishes, r2514_vanishes, r2509_vanishes, r2396_vanishes, r2395_vanishes, r2531_vanishes,
  r2530_vanishes, r2471_vanishes, r2409_vanishes, r2417_vanishes, r2533_vanishes, r2504_vanishes,
  r2313_vanishes, r2414_vanishes, r2291_vanishes, r2298_vanishes, r2488_vanishes, r2469_vanishes,
  r2294_vanishes, r2521_vanishes, r2437_vanishes, r2481_vanishes, trivial⟩

-- the numbers of the certificates in the list `match6_2`
number_text match6_2_bits "
414c0100002b80080080e200000c21804880400145c04001b020e21020000000050800c0020611061000011c000400c0
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match6_2 : List (ℕ × Form) :=
  [(2106, tab.r2367.full K N tab), (2107, tab.r2363.full K N tab), (2118, tab.r2360.full K N tab),
  (2134, tab.r2346.full K N tab), (2135, tab.r2303.full K N tab), (2136, tab.r2297.full K N tab),
  (2140, tab.r2489.full K N tab), (2160, tab.r2472.full K N tab), (2165, tab.r2425.full K N tab),
  (2166, tab.r2356.full K N tab), (2172, tab.r2287.full K N tab), (2176, tab.r2282.full K N tab),
  (2181, tab.r2323.full K N tab), (2182, tab.r2310.full K N tab), (2189, tab.r2501.full K N tab),
  (2202, tab.r2314.full K N tab), (2203, tab.r2293.full K N tab), (2215, tab.r2444.full K N tab),
  (2220, tab.r2289.full K N tab), (2222, tab.r2483.full K N tab), (2257, tab.r2316.full K N tab),
  (2264, tab.r2447.full K N tab), (2269, tab.r2424.full K N tab), (2273, tab.r2495.full K N tab),
  (2274, tab.r2491.full K N tab), (2275, tab.r2482.full K N tab), (2281, tab.r2445.full K N tab),
  (2288, tab.r2369.full K N tab), (2289, tab.r2413.full K N tab), (2291, tab.r2394.full K N tab),
  (2292, tab.r2390.full K N tab), (2306, tab.r2560.full K N tab), (2314, tab.r2355.full K N tab),
  (2315, tab.r2512.full K N tab), (2316, tab.r2357.full K N tab), (2318, tab.r2391.full K N tab),
  (2322, tab.r2280.full K N tab), (2324, tab.r2382.full K N tab), (2338, tab.r2494.full K N tab),
  (2347, tab.r2529.full K N tab), (2351, tab.r2486.full K N tab), (2354, tab.r2510.full K N tab),
  (2363, tab.r2419.full K N tab), (2364, tab.r2358.full K N tab), (2369, tab.r2570.full K N tab),
  (2374, tab.r2480.full K N tab), (2375, tab.r2478.full K N tab), (2397, tab.r2416.full K N tab),
  (2401, tab.r2393.full K N tab), (2402, tab.r2389.full K N tab), (2403, tab.r2387.full K N tab),
  (2411, tab.r2362.full K N tab), (2423, tab.r2500.full K N tab), (2435, tab.r2386.full K N tab),
  (2436, tab.r2383.full K N tab), (2437, tab.r2493.full K N tab), (2439, tab.r2366.full K N tab),
  (2441, tab.r2354.full K N tab), (2460, tab.r2435.full K N tab), (2470, tab.r2339.full K N tab),
  (2471, tab.r2411.full K N tab), (2474, tab.r2434.full K N tab), (2476, tab.r2422.full K N tab),
  (2482, tab.r2466.full K N tab)]

theorem match6_2_ok : (Nat.beq (bitsOf match6_2) match6_2_bits &&
    matchAll (renum K solPerm) (sol.f) match6_2) = true := by
  decide +kernel

theorem match6_2_vanish : RowsVanish bad value match6_2 :=
  ⟨r2367_vanishes, r2363_vanishes, r2360_vanishes, r2346_vanishes, r2303_vanishes, r2297_vanishes,
  r2489_vanishes, r2472_vanishes, r2425_vanishes, r2356_vanishes, r2287_vanishes, r2282_vanishes,
  r2323_vanishes, r2310_vanishes, r2501_vanishes, r2314_vanishes, r2293_vanishes, r2444_vanishes,
  r2289_vanishes, r2483_vanishes, r2316_vanishes, r2447_vanishes, r2424_vanishes, r2495_vanishes,
  r2491_vanishes, r2482_vanishes, r2445_vanishes, r2369_vanishes, r2413_vanishes, r2394_vanishes,
  r2390_vanishes, r2560_vanishes, r2355_vanishes, r2512_vanishes, r2357_vanishes, r2391_vanishes,
  r2280_vanishes, r2382_vanishes, r2494_vanishes, r2529_vanishes, r2486_vanishes, r2510_vanishes,
  r2419_vanishes, r2358_vanishes, r2570_vanishes, r2480_vanishes, r2478_vanishes, r2416_vanishes,
  r2393_vanishes, r2389_vanishes, r2387_vanishes, r2362_vanishes, r2500_vanishes, r2386_vanishes,
  r2383_vanishes, r2493_vanishes, r2366_vanishes, r2354_vanishes, r2435_vanishes, r2339_vanishes,
  r2411_vanishes, r2434_vanishes, r2422_vanishes, r2466_vanishes, trivial⟩

-- the numbers of the certificates in the list `match6_3`
number_text match6_3_bits "
10002400004a000000000000840000080000000000024027000000080202200000000090008204000004000000402c00
00000010250481c340001808410000400002708004318004000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match6_3 : List (ℕ × Form) :=
  [(2486, tab.r2347.full K N tab), (2499, tab.r2497.full K N tab), (2500, tab.r2484.full K N tab),
  (2504, tab.r2320.full K N tab), (2505, tab.r2309.full K N tab), (2510, tab.r2343.full K N tab),
  (2523, tab.r2436.full K N tab), (2528, tab.r2371.full K N tab), (2529, tab.r2370.full K N tab),
  (2530, tab.r2342.full K N tab), (2533, tab.r2361.full K N tab), (2554, tab.r2381.full K N tab),
  (2572, tab.r2506.full K N tab), (2578, tab.r2474.full K N tab), (2583, tab.r2312.full K N tab),
  (2591, tab.r2476.full K N tab), (2592, tab.r2463.full K N tab), (2610, tab.r2426.full K N tab),
  (2612, tab.r2572.full K N tab), (2613, tab.r2503.full K N tab), (2618, tab.r2392.full K N tab),
  (2619, tab.r2433.full K N tab), (2620, tab.r2385.full K N tab), (2627, tab.r2352.full K N tab),
  (2630, tab.r2388.full K N tab), (2636, tab.r2468.full K N tab), (2638, tab.r2473.full K N tab),
  (2641, tab.r2337.full K N tab), (2648, tab.r2477.full K N tab), (2686, tab.r2365.full K N tab),
  (2687, tab.r2350.full K N tab), (2689, tab.r2341.full K N tab), (2698, tab.r2490.full K N tab),
  (2726, tab.r2498.full K N tab), (2750, tab.r2326.full K N tab), (2757, tab.r2380.full K N tab),
  (2763, tab.r2470.full K N tab), (2776, tab.r2566.full K N tab), (2779, tab.r2571.full K N tab),
  (2817, tab.r2415.full K N tab), (2821, tab.r2364.full K N tab), (2829, tab.r2442.full K N tab),
  (2839, tab.r2308.full K N tab), (2868, tab.r2432.full K N tab), (2869, tab.r2429.full K N tab),
  (2870, tab.r2430.full K N tab), (2873, tab.r2431.full K N tab), (2882, tab.r2520.full K N tab),
  (2885, tab.r2502.full K N tab), (2935, tab.r2427.full K N tab), (2958, tab.r2421.full K N tab),
  (2963, tab.r2372.full K N tab), (3013, tab.r2441.full K N tab), (3015, tab.r2485.full K N tab),
  (3018, tab.r2440.full K N tab), (3038, tab.r2507.full K N tab), (3041, tab.r2423.full K N tab),
  (3056, tab.r2439.full K N tab)]

theorem match6_3_ok : (Nat.beq (bitsOf match6_3) match6_3_bits &&
    matchAll (renum K solPerm) (sol.f) match6_3) = true := by
  decide +kernel

theorem match6_3_vanish : RowsVanish bad value match6_3 :=
  ⟨r2347_vanishes, r2497_vanishes, r2484_vanishes, r2320_vanishes, r2309_vanishes, r2343_vanishes,
  r2436_vanishes, r2371_vanishes, r2370_vanishes, r2342_vanishes, r2361_vanishes, r2381_vanishes,
  r2506_vanishes, r2474_vanishes, r2312_vanishes, r2476_vanishes, r2463_vanishes, r2426_vanishes,
  r2572_vanishes, r2503_vanishes, r2392_vanishes, r2433_vanishes, r2385_vanishes, r2352_vanishes,
  r2388_vanishes, r2468_vanishes, r2473_vanishes, r2337_vanishes, r2477_vanishes, r2365_vanishes,
  r2350_vanishes, r2341_vanishes, r2490_vanishes, r2498_vanishes, r2326_vanishes, r2380_vanishes,
  r2470_vanishes, r2566_vanishes, r2571_vanishes, r2415_vanishes, r2364_vanishes, r2442_vanishes,
  r2308_vanishes, r2432_vanishes, r2429_vanishes, r2430_vanishes, r2431_vanishes, r2520_vanishes,
  r2502_vanishes, r2427_vanishes, r2421_vanishes, r2372_vanishes, r2441_vanishes, r2485_vanishes,
  r2440_vanishes, r2507_vanishes, r2423_vanishes, r2439_vanishes, trivial⟩

theorem match6 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match6_0_bits match6_1_bits) (Nat.lor match6_2_bits match6_3_bits)) :=
  (((Bits.of_list _ match6_0_ok (match6_0_vanish))).or
    ((Bits.of_list _ match6_1_ok (match6_1_vanish)))).or
    (((Bits.of_list _ match6_2_ok (match6_2_vanish))).or
    ((Bits.of_list _ match6_3_ok (match6_3_vanish))))

end QED.FourLoop.LoopB.NumB.System
