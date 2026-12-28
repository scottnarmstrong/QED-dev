/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System3.Ready
public import QED.FourLoop.LoopC.NumC.System3.Rows3
public import QED.FourLoop.LoopC.NumC.System3.Rows4
public import QED.FourLoop.LoopC.NumC.System3.Rows5
public import QED.FourLoop.LoopC.NumC.System3.Rows6
public import QED.FourLoop.LoopC.NumC.System3.Rows7

/-!
# The relations of the certificates at `d = 4`, part 1

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC.System3

variable {bad : Finset ℝ}

theorem r2084_vanishes :
    (tab.r2084.full K N tab).Vanishes bad value :=
  r2084_ok.vanishes tab_ready (by decide +kernel)

theorem r2105_vanishes :
    (tab.r2105.full K N tab).Vanishes bad value :=
  r2105_ok.vanishes tab_ready (by decide +kernel)

theorem r2112_vanishes :
    (tab.r2112.full K N tab).Vanishes bad value :=
  r2112_ok.vanishes tab_ready (by decide +kernel)

theorem r2114_vanishes :
    (tab.r2114.full K N tab).Vanishes bad value :=
  r2114_ok.vanishes tab_ready (by decide +kernel)

theorem r2158_vanishes :
    (tab.r2158.full K N tab).Vanishes bad value :=
  r2158_ok.vanishes tab_ready (by decide +kernel)

theorem r2159_vanishes :
    (tab.r2159.full K N tab).Vanishes bad value :=
  r2159_ok.vanishes tab_ready (by decide +kernel)

theorem r2160_vanishes :
    (tab.r2160.full K N tab).Vanishes bad value :=
  r2160_ok.vanishes tab_ready (by decide +kernel)

theorem r2193_vanishes :
    (tab.r2193.full K N tab).Vanishes bad value :=
  r2193_ok.vanishes tab_ready (by decide +kernel)

theorem r2199_vanishes :
    (tab.r2199.full K N tab).Vanishes bad value :=
  r2199_ok.vanishes tab_ready (by decide +kernel)

theorem r2212_vanishes :
    (tab.r2212.full K N tab).Vanishes bad value :=
  r2212_ok.vanishes tab_ready (by decide +kernel)

theorem r2285_vanishes :
    (tab.r2285.full K N tab).Vanishes bad value :=
  r2285_ok.vanishes tab_ready (by decide +kernel)

theorem r2302_vanishes :
    (tab.r2302.full K N tab).Vanishes bad value :=
  r2302_ok.vanishes tab_ready (by decide +kernel)

theorem r2303_vanishes :
    (tab.r2303.full K N tab).Vanishes bad value :=
  r2303_ok.vanishes tab_ready (by decide +kernel)

theorem r2310_vanishes :
    (tab.r2310.full K N tab).Vanishes bad value :=
  r2310_ok.vanishes tab_ready (by decide +kernel)

theorem r2316_vanishes :
    (tab.r2316.full K N tab).Vanishes bad value :=
  r2316_ok.vanishes tab_ready (by decide +kernel)

theorem r2328_vanishes :
    (tab.r2328.full K N tab).Vanishes bad value :=
  r2328_ok.vanishes tab_ready (by decide +kernel)

theorem r2336_vanishes :
    (tab.r2336.full K N tab).Vanishes bad value :=
  r2336_ok.vanishes tab_ready (by decide +kernel)

theorem r2348_vanishes :
    (tab.r2348.full K N tab).Vanishes bad value :=
  r2348_ok.vanishes tab_ready (by decide +kernel)

theorem r2395_vanishes :
    (tab.r2395.full K N tab).Vanishes bad value :=
  r2395_ok.vanishes tab_ready (by decide +kernel)

theorem r2397_vanishes :
    (tab.r2397.full K N tab).Vanishes bad value :=
  r2397_ok.vanishes tab_ready (by decide +kernel)

theorem r2398_vanishes :
    (tab.r2398.full K N tab).Vanishes bad value :=
  r2398_ok.vanishes tab_ready (by decide +kernel)

theorem r2401_vanishes :
    (tab.r2401.full K N tab).Vanishes bad value :=
  r2401_ok.vanishes tab_ready (by decide +kernel)

theorem r2407_vanishes :
    (tab.r2407.full K N tab).Vanishes bad value :=
  r2407_ok.vanishes tab_ready (by decide +kernel)

theorem r2415_vanishes :
    (tab.r2415.full K N tab).Vanishes bad value :=
  r2415_ok.vanishes tab_ready (by decide +kernel)

theorem r2423_vanishes :
    (tab.r2423.full K N tab).Vanishes bad value :=
  r2423_ok.vanishes tab_ready (by decide +kernel)

theorem r2431_vanishes :
    (tab.r2431.full K N tab).Vanishes bad value :=
  r2431_ok.vanishes tab_ready (by decide +kernel)

theorem r2438_vanishes :
    (tab.r2438.full K N tab).Vanishes bad value :=
  r2438_ok.vanishes tab_ready (by decide +kernel)

theorem r2440_vanishes :
    (tab.r2440.full K N tab).Vanishes bad value :=
  r2440_ok.vanishes tab_ready (by decide +kernel)

theorem r2443_vanishes :
    (tab.r2443.full K N tab).Vanishes bad value :=
  r2443_ok.vanishes tab_ready (by decide +kernel)

theorem r2448_vanishes :
    (tab.r2448.full K N tab).Vanishes bad value :=
  r2448_ok.vanishes tab_ready (by decide +kernel)

theorem r2460_vanishes :
    (tab.r2460.full K N tab).Vanishes bad value :=
  r2460_ok.vanishes tab_ready (by decide +kernel)

theorem r2461_vanishes :
    (tab.r2461.full K N tab).Vanishes bad value :=
  r2461_ok.vanishes tab_ready (by decide +kernel)

theorem r2472_vanishes :
    (tab.r2472.full K N tab).Vanishes bad value :=
  r2472_ok.vanishes tab_ready (by decide +kernel)

theorem r2482_vanishes :
    (tab.r2482.full K N tab).Vanishes bad value :=
  r2482_ok.vanishes tab_ready (by decide +kernel)

theorem r2485_vanishes :
    (tab.r2485.full K N tab).Vanishes bad value :=
  r2485_ok.vanishes tab_ready (by decide +kernel)

theorem r2497_vanishes :
    (tab.r2497.full K N tab).Vanishes bad value :=
  r2497_ok.vanishes tab_ready (by decide +kernel)

theorem r2517_vanishes :
    (tab.r2517.full K N tab).Vanishes bad value :=
  r2517_ok.vanishes tab_ready (by decide +kernel)

theorem r2522_vanishes :
    (tab.r2522.full K N tab).Vanishes bad value :=
  r2522_ok.vanishes tab_ready (by decide +kernel)

theorem r2531_vanishes :
    (tab.r2531.full K N tab).Vanishes bad value :=
  r2531_ok.vanishes tab_ready (by decide +kernel)

theorem r2535_vanishes :
    (tab.r2535.full K N tab).Vanishes bad value :=
  r2535_ok.vanishes tab_ready (by decide +kernel)

theorem r2542_vanishes :
    (tab.r2542.full K N tab).Vanishes bad value :=
  r2542_ok.vanishes tab_ready (by decide +kernel)

theorem r2545_vanishes :
    (tab.r2545.full K N tab).Vanishes bad value :=
  r2545_ok.vanishes tab_ready (by decide +kernel)

theorem r2551_vanishes :
    (tab.r2551.full K N tab).Vanishes bad value :=
  r2551_ok.vanishes tab_ready (by decide +kernel)

theorem r2558_vanishes :
    (tab.r2558.full K N tab).Vanishes bad value :=
  r2558_ok.vanishes tab_ready (by decide +kernel)

theorem r2560_vanishes :
    (tab.r2560.full K N tab).Vanishes bad value :=
  r2560_ok.vanishes tab_ready (by decide +kernel)

theorem r2563_vanishes :
    (tab.r2563.full K N tab).Vanishes bad value :=
  r2563_ok.vanishes tab_ready (by decide +kernel)

theorem r2564_vanishes :
    (tab.r2564.full K N tab).Vanishes bad value :=
  r2564_ok.vanishes tab_ready (by decide +kernel)

theorem r2574_vanishes :
    (tab.r2574.full K N tab).Vanishes bad value :=
  r2574_ok.vanishes tab_ready (by decide +kernel)

theorem r2578_vanishes :
    (tab.r2578.full K N tab).Vanishes bad value :=
  r2578_ok.vanishes tab_ready (by decide +kernel)

theorem r2579_vanishes :
    (tab.r2579.full K N tab).Vanishes bad value :=
  r2579_ok.vanishes tab_ready (by decide +kernel)

theorem r2585_vanishes :
    (tab.r2585.full K N tab).Vanishes bad value :=
  r2585_ok.vanishes tab_ready (by decide +kernel)

theorem r2589_vanishes :
    (tab.r2589.full K N tab).Vanishes bad value :=
  r2589_ok.vanishes tab_ready (by decide +kernel)

theorem r2591_vanishes :
    (tab.r2591.full K N tab).Vanishes bad value :=
  r2591_ok.vanishes tab_ready (by decide +kernel)

theorem r2596_vanishes :
    (tab.r2596.full K N tab).Vanishes bad value :=
  r2596_ok.vanishes tab_ready (by decide +kernel)

theorem r2622_vanishes :
    (tab.r2622.full K N tab).Vanishes bad value :=
  r2622_ok.vanishes tab_ready (by decide +kernel)

theorem r2629_vanishes :
    (tab.r2629.full K N tab).Vanishes bad value :=
  r2629_ok.vanishes tab_ready (by decide +kernel)

theorem r2655_vanishes :
    (tab.r2655.full K N tab).Vanishes bad value :=
  r2655_ok.vanishes tab_ready (by decide +kernel)

theorem r2760_vanishes :
    (tab.r2760.full K N tab).Vanishes bad value :=
  r2760_ok.vanishes tab_ready (by decide +kernel)

theorem r2776_vanishes :
    (tab.r2776.full K N tab).Vanishes bad value :=
  r2776_ok.vanishes tab_ready (by decide +kernel)

theorem r2786_vanishes :
    (tab.r2786.full K N tab).Vanishes bad value :=
  r2786_ok.vanishes tab_ready (by decide +kernel)

theorem r2877_vanishes :
    (tab.r2877.full K N tab).Vanishes bad value :=
  r2877_ok.vanishes tab_ready (by decide +kernel)

theorem r2892_vanishes :
    (tab.r2892.full K N tab).Vanishes bad value :=
  r2892_ok.vanishes tab_ready (by decide +kernel)

theorem r2908_vanishes :
    (tab.r2908.full K N tab).Vanishes bad value :=
  r2908_ok.vanishes tab_ready (by decide +kernel)

theorem r2930_vanishes :
    (tab.r2930.full K N tab).Vanishes bad value :=
  r2930_ok.vanishes tab_ready (by decide +kernel)

theorem r2931_vanishes :
    (tab.r2931.full K N tab).Vanishes bad value :=
  r2931_ok.vanishes tab_ready (by decide +kernel)

theorem r2938_vanishes :
    (tab.r2938.full K N tab).Vanishes bad value :=
  r2938_ok.vanishes tab_ready (by decide +kernel)

theorem r2946_vanishes :
    (tab.r2946.full K N tab).Vanishes bad value :=
  r2946_ok.vanishes tab_ready (by decide +kernel)

theorem r2961_vanishes :
    (tab.r2961.full K N tab).Vanishes bad value :=
  r2961_ok.vanishes tab_ready (by decide +kernel)

theorem r2964_vanishes :
    (tab.r2964.full K N tab).Vanishes bad value :=
  r2964_ok.vanishes tab_ready (by decide +kernel)

theorem r2966_vanishes :
    (tab.r2966.full K N tab).Vanishes bad value :=
  r2966_ok.vanishes tab_ready (by decide +kernel)

theorem r2976_vanishes :
    (tab.r2976.full K N tab).Vanishes bad value :=
  r2976_ok.vanishes tab_ready (by decide +kernel)

theorem r2989_vanishes :
    (tab.r2989.full K N tab).Vanishes bad value :=
  r2989_ok.vanishes tab_ready (by decide +kernel)

theorem r3008_vanishes :
    (tab.r3008.full K N tab).Vanishes bad value :=
  r3008_ok.vanishes tab_ready (by decide +kernel)

theorem r3052_vanishes :
    (tab.r3052.full K N tab).Vanishes bad value :=
  r3052_ok.vanishes tab_ready (by decide +kernel)

theorem r3056_vanishes :
    (tab.r3056.full K N tab).Vanishes bad value :=
  r3056_ok.vanishes tab_ready (by decide +kernel)

theorem r3068_vanishes :
    (tab.r3068.full K N tab).Vanishes bad value :=
  r3068_ok.vanishes tab_ready (by decide +kernel)

theorem r3078_vanishes :
    (tab.r3078.full K N tab).Vanishes bad value :=
  r3078_ok.vanishes tab_ready (by decide +kernel)

theorem r3083_vanishes :
    (tab.r3083.full K N tab).Vanishes bad value :=
  r3083_ok.vanishes tab_ready (by decide +kernel)

theorem r3084_vanishes :
    (tab.r3084.full K N tab).Vanishes bad value :=
  r3084_ok.vanishes tab_ready (by decide +kernel)

theorem r3086_vanishes :
    (tab.r3086.full K N tab).Vanishes bad value :=
  r3086_ok.vanishes tab_ready (by decide +kernel)

theorem r3088_vanishes :
    (tab.r3088.full K N tab).Vanishes bad value :=
  r3088_ok.vanishes tab_ready (by decide +kernel)

theorem r3090_vanishes :
    (tab.r3090.full K N tab).Vanishes bad value :=
  r3090_ok.vanishes tab_ready (by decide +kernel)

theorem r3093_vanishes :
    (tab.r3093.full K N tab).Vanishes bad value :=
  r3093_ok.vanishes tab_ready (by decide +kernel)

theorem r3103_vanishes :
    (tab.r3103.full K N tab).Vanishes bad value :=
  r3103_ok.vanishes tab_ready (by decide +kernel)

theorem r3109_vanishes :
    (tab.r3109.full K N tab).Vanishes bad value :=
  r3109_ok.vanishes tab_ready (by decide +kernel)

theorem r3115_vanishes :
    (tab.r3115.full K N tab).Vanishes bad value :=
  r3115_ok.vanishes tab_ready (by decide +kernel)

theorem r3124_vanishes :
    (tab.r3124.full K N tab).Vanishes bad value :=
  r3124_ok.vanishes tab_ready (by decide +kernel)

theorem r3138_vanishes :
    (tab.r3138.full K N tab).Vanishes bad value :=
  r3138_ok.vanishes tab_ready (by decide +kernel)

theorem r3139_vanishes :
    (tab.r3139.full K N tab).Vanishes bad value :=
  r3139_ok.vanishes tab_ready (by decide +kernel)

theorem r3143_vanishes :
    (tab.r3143.full K N tab).Vanishes bad value :=
  r3143_ok.vanishes tab_ready (by decide +kernel)

theorem r3144_vanishes :
    (tab.r3144.full K N tab).Vanishes bad value :=
  r3144_ok.vanishes tab_ready (by decide +kernel)

theorem r3147_vanishes :
    (tab.r3147.full K N tab).Vanishes bad value :=
  r3147_ok.vanishes tab_ready (by decide +kernel)

theorem r3148_vanishes :
    (tab.r3148.full K N tab).Vanishes bad value :=
  r3148_ok.vanishes tab_ready (by decide +kernel)

theorem r3149_vanishes :
    (tab.r3149.full K N tab).Vanishes bad value :=
  r3149_ok.vanishes tab_ready (by decide +kernel)

theorem r3163_vanishes :
    (tab.r3163.full K N tab).Vanishes bad value :=
  r3163_ok.vanishes tab_ready (by decide +kernel)

theorem r3171_vanishes :
    (tab.r3171.full K N tab).Vanishes bad value :=
  r3171_ok.vanishes tab_ready (by decide +kernel)

theorem r3176_vanishes :
    (tab.r3176.full K N tab).Vanishes bad value :=
  r3176_ok.vanishes tab_ready (by decide +kernel)

theorem r3183_vanishes :
    (tab.r3183.full K N tab).Vanishes bad value :=
  r3183_ok.vanishes tab_ready (by decide +kernel)

theorem r3218_vanishes :
    (tab.r3218.full K N tab).Vanishes bad value :=
  r3218_ok.vanishes tab_ready (by decide +kernel)

theorem r3235_vanishes :
    (tab.r3235.full K N tab).Vanishes bad value :=
  r3235_ok.vanishes tab_ready (by decide +kernel)

theorem r3236_vanishes :
    (tab.r3236.full K N tab).Vanishes bad value :=
  r3236_ok.vanishes tab_ready (by decide +kernel)

theorem r3237_vanishes :
    (tab.r3237.full K N tab).Vanishes bad value :=
  r3237_ok.vanishes tab_ready (by decide +kernel)

theorem r3240_vanishes :
    (tab.r3240.full K N tab).Vanishes bad value :=
  r3240_ok.vanishes tab_ready (by decide +kernel)

theorem r3244_vanishes :
    (tab.r3244.full K N tab).Vanishes bad value :=
  r3244_ok.vanishes tab_ready (by decide +kernel)

theorem r3245_vanishes :
    (tab.r3245.full K N tab).Vanishes bad value :=
  r3245_ok.vanishes tab_ready (by decide +kernel)

theorem r3249_vanishes :
    (tab.r3249.full K N tab).Vanishes bad value :=
  r3249_ok.vanishes tab_ready (by decide +kernel)

theorem r3261_vanishes :
    (tab.r3261.full K N tab).Vanishes bad value :=
  r3261_ok.vanishes tab_ready (by decide +kernel)

theorem r3262_vanishes :
    (tab.r3262.full K N tab).Vanishes bad value :=
  r3262_ok.vanishes tab_ready (by decide +kernel)

theorem r3264_vanishes :
    (tab.r3264.full K N tab).Vanishes bad value :=
  r3264_ok.vanishes tab_ready (by decide +kernel)

theorem r3275_vanishes :
    (tab.r3275.full K N tab).Vanishes bad value :=
  r3275_ok.vanishes tab_ready (by decide +kernel)

theorem r3276_vanishes :
    (tab.r3276.full K N tab).Vanishes bad value :=
  r3276_ok.vanishes tab_ready (by decide +kernel)

theorem r3319_vanishes :
    (tab.r3319.full K N tab).Vanishes bad value :=
  r3319_ok.vanishes tab_ready (by decide +kernel)

theorem r3325_vanishes :
    (tab.r3325.full K N tab).Vanishes bad value :=
  r3325_ok.vanishes tab_ready (by decide +kernel)

theorem r3382_vanishes :
    (tab.r3382.full K N tab).Vanishes bad value :=
  r3382_ok.vanishes tab_ready (by decide +kernel)

theorem r3408_vanishes :
    (tab.r3408.full K N tab).Vanishes bad value :=
  r3408_ok.vanishes tab_ready (by decide +kernel)

theorem r3409_vanishes :
    (tab.r3409.full K N tab).Vanishes bad value :=
  r3409_ok.vanishes tab_ready (by decide +kernel)

theorem r3456_vanishes :
    (tab.r3456.full K N tab).Vanishes bad value :=
  r3456_ok.vanishes tab_ready (by decide +kernel)

theorem r3458_vanishes :
    (tab.r3458.full K N tab).Vanishes bad value :=
  r3458_ok.vanishes tab_ready (by decide +kernel)

theorem r3542_vanishes :
    (tab.r3542.full K N tab).Vanishes bad value :=
  r3542_ok.vanishes tab_ready (by decide +kernel)

theorem r3546_vanishes :
    (tab.r3546.full K N tab).Vanishes bad value :=
  r3546_ok.vanishes tab_ready (by decide +kernel)

theorem r3591_vanishes :
    (tab.r3591.full K N tab).Vanishes bad value :=
  r3591_ok.vanishes tab_ready (by decide +kernel)

theorem r3604_vanishes :
    (tab.r3604.full K N tab).Vanishes bad value :=
  r3604_ok.vanishes tab_ready (by decide +kernel)

theorem r3606_vanishes :
    (tab.r3606.full K N tab).Vanishes bad value :=
  r3606_ok.vanishes tab_ready (by decide +kernel)

theorem r3625_vanishes :
    (tab.r3625.full K N tab).Vanishes bad value :=
  r3625_ok.vanishes tab_ready (by decide +kernel)

theorem r3631_vanishes :
    (tab.r3631.full K N tab).Vanishes bad value :=
  r3631_ok.vanishes tab_ready (by decide +kernel)

theorem r3646_vanishes :
    (tab.r3646.full K N tab).Vanishes bad value :=
  r3646_ok.vanishes tab_ready (by decide +kernel)

theorem r3650_vanishes :
    (tab.r3650.full K N tab).Vanishes bad value :=
  r3650_ok.vanishes tab_ready (by decide +kernel)

theorem r3670_vanishes :
    (tab.r3670.full K N tab).Vanishes bad value :=
  r3670_ok.vanishes tab_ready (by decide +kernel)

theorem r3675_vanishes :
    (tab.r3675.full K N tab).Vanishes bad value :=
  r3675_ok.vanishes tab_ready (by decide +kernel)

theorem r3683_vanishes :
    (tab.r3683.full K N tab).Vanishes bad value :=
  r3683_ok.vanishes tab_ready (by decide +kernel)

theorem r3692_vanishes :
    (tab.r3692.full K N tab).Vanishes bad value :=
  r3692_ok.vanishes tab_ready (by decide +kernel)

theorem r3701_vanishes :
    (tab.r3701.full K N tab).Vanishes bad value :=
  r3701_ok.vanishes tab_ready (by decide +kernel)

theorem r3711_vanishes :
    (tab.r3711.full K N tab).Vanishes bad value :=
  r3711_ok.vanishes tab_ready (by decide +kernel)

theorem r3713_vanishes :
    (tab.r3713.full K N tab).Vanishes bad value :=
  r3713_ok.vanishes tab_ready (by decide +kernel)

theorem r3738_vanishes :
    (tab.r3738.full K N tab).Vanishes bad value :=
  r3738_ok.vanishes tab_ready (by decide +kernel)

theorem r3739_vanishes :
    (tab.r3739.full K N tab).Vanishes bad value :=
  r3739_ok.vanishes tab_ready (by decide +kernel)

theorem r3759_vanishes :
    (tab.r3759.full K N tab).Vanishes bad value :=
  r3759_ok.vanishes tab_ready (by decide +kernel)

theorem r3771_vanishes :
    (tab.r3771.full K N tab).Vanishes bad value :=
  r3771_ok.vanishes tab_ready (by decide +kernel)

theorem r3773_vanishes :
    (tab.r3773.full K N tab).Vanishes bad value :=
  r3773_ok.vanishes tab_ready (by decide +kernel)

theorem r3782_vanishes :
    (tab.r3782.full K N tab).Vanishes bad value :=
  r3782_ok.vanishes tab_ready (by decide +kernel)

theorem r3794_vanishes :
    (tab.r3794.full K N tab).Vanishes bad value :=
  r3794_ok.vanishes tab_ready (by decide +kernel)

theorem r3813_vanishes :
    (tab.r3813.full K N tab).Vanishes bad value :=
  r3813_ok.vanishes tab_ready (by decide +kernel)

theorem r3814_vanishes :
    (tab.r3814.full K N tab).Vanishes bad value :=
  r3814_ok.vanishes tab_ready (by decide +kernel)

theorem r3816_vanishes :
    (tab.r3816.full K N tab).Vanishes bad value :=
  r3816_ok.vanishes tab_ready (by decide +kernel)

theorem r3819_vanishes :
    (tab.r3819.full K N tab).Vanishes bad value :=
  r3819_ok.vanishes tab_ready (by decide +kernel)

theorem r3834_vanishes :
    (tab.r3834.full K N tab).Vanishes bad value :=
  r3834_ok.vanishes tab_ready (by decide +kernel)

theorem r3835_vanishes :
    (tab.r3835.full K N tab).Vanishes bad value :=
  r3835_ok.vanishes tab_ready (by decide +kernel)

theorem r3913_vanishes :
    (tab.r3913.full K N tab).Vanishes bad value :=
  r3913_ok.vanishes tab_ready (by decide +kernel)

theorem r3916_vanishes :
    (tab.r3916.full K N tab).Vanishes bad value :=
  r3916_ok.vanishes tab_ready (by decide +kernel)

theorem r3918_vanishes :
    (tab.r3918.full K N tab).Vanishes bad value :=
  r3918_ok.vanishes tab_ready (by decide +kernel)

theorem r3924_vanishes :
    (tab.r3924.full K N tab).Vanishes bad value :=
  r3924_ok.vanishes tab_ready (by decide +kernel)

theorem r3928_vanishes :
    (tab.r3928.full K N tab).Vanishes bad value :=
  r3928_ok.vanishes tab_ready (by decide +kernel)

theorem r3935_vanishes :
    (tab.r3935.full K N tab).Vanishes bad value :=
  r3935_ok.vanishes tab_ready (by decide +kernel)

theorem r3937_vanishes :
    (tab.r3937.full K N tab).Vanishes bad value :=
  r3937_ok.vanishes tab_ready (by decide +kernel)

theorem r3940_vanishes :
    (tab.r3940.full K N tab).Vanishes bad value :=
  r3940_ok.vanishes tab_ready (by decide +kernel)

theorem r3941_vanishes :
    (tab.r3941.full K N tab).Vanishes bad value :=
  r3941_ok.vanishes tab_ready (by decide +kernel)

theorem r3977_vanishes :
    (tab.r3977.full K N tab).Vanishes bad value :=
  r3977_ok.vanishes tab_ready (by decide +kernel)

theorem r3991_vanishes :
    (tab.r3991.full K N tab).Vanishes bad value :=
  r3991_ok.vanishes tab_ready (by decide +kernel)

theorem r4031_vanishes :
    (tab.r4031.full K N tab).Vanishes bad value :=
  r4031_ok.vanishes tab_ready (by decide +kernel)

theorem r4034_vanishes :
    (tab.r4034.full K N tab).Vanishes bad value :=
  r4034_ok.vanishes tab_ready (by decide +kernel)

theorem r4037_vanishes :
    (tab.r4037.full K N tab).Vanishes bad value :=
  r4037_ok.vanishes tab_ready (by decide +kernel)

theorem r4039_vanishes :
    (tab.r4039.full K N tab).Vanishes bad value :=
  r4039_ok.vanishes tab_ready (by decide +kernel)

theorem r4040_vanishes :
    (tab.r4040.full K N tab).Vanishes bad value :=
  r4040_ok.vanishes tab_ready (by decide +kernel)

theorem r4044_vanishes :
    (tab.r4044.full K N tab).Vanishes bad value :=
  r4044_ok.vanishes tab_ready (by decide +kernel)

theorem r4045_vanishes :
    (tab.r4045.full K N tab).Vanishes bad value :=
  r4045_ok.vanishes tab_ready (by decide +kernel)

theorem r4066_vanishes :
    (tab.r4066.full K N tab).Vanishes bad value :=
  r4066_ok.vanishes tab_ready (by decide +kernel)

theorem r4067_vanishes :
    (tab.r4067.full K N tab).Vanishes bad value :=
  r4067_ok.vanishes tab_ready (by decide +kernel)

theorem r4068_vanishes :
    (tab.r4068.full K N tab).Vanishes bad value :=
  r4068_ok.vanishes tab_ready (by decide +kernel)

theorem r4070_vanishes :
    (tab.r4070.full K N tab).Vanishes bad value :=
  r4070_ok.vanishes tab_ready (by decide +kernel)

theorem r4093_vanishes :
    (tab.r4093.full K N tab).Vanishes bad value :=
  r4093_ok.vanishes tab_ready (by decide +kernel)

theorem r4101_vanishes :
    (tab.r4101.full K N tab).Vanishes bad value :=
  r4101_ok.vanishes tab_ready (by decide +kernel)

theorem r4127_vanishes :
    (tab.r4127.full K N tab).Vanishes bad value :=
  r4127_ok.vanishes tab_ready (by decide +kernel)

theorem r4233_vanishes :
    (tab.r4233.full K N tab).Vanishes bad value :=
  r4233_ok.vanishes tab_ready (by decide +kernel)

theorem r4274_vanishes :
    (tab.r4274.full K N tab).Vanishes bad value :=
  r4274_ok.vanishes tab_ready (by decide +kernel)

theorem r4275_vanishes :
    (tab.r4275.full K N tab).Vanishes bad value :=
  r4275_ok.vanishes tab_ready (by decide +kernel)

theorem r4281_vanishes :
    (tab.r4281.full K N tab).Vanishes bad value :=
  r4281_ok.vanishes tab_ready (by decide +kernel)

theorem r4282_vanishes :
    (tab.r4282.full K N tab).Vanishes bad value :=
  r4282_ok.vanishes tab_ready (by decide +kernel)

theorem r4283_vanishes :
    (tab.r4283.full K N tab).Vanishes bad value :=
  r4283_ok.vanishes tab_ready (by decide +kernel)

theorem r4292_vanishes :
    (tab.r4292.full K N tab).Vanishes bad value :=
  r4292_ok.vanishes tab_ready (by decide +kernel)

theorem r4293_vanishes :
    (tab.r4293.full K N tab).Vanishes bad value :=
  r4293_ok.vanishes tab_ready (by decide +kernel)

theorem r4297_vanishes :
    (tab.r4297.full K N tab).Vanishes bad value :=
  r4297_ok.vanishes tab_ready (by decide +kernel)

theorem r4299_vanishes :
    (tab.r4299.full K N tab).Vanishes bad value :=
  r4299_ok.vanishes tab_ready (by decide +kernel)

theorem r4305_vanishes :
    (tab.r4305.full K N tab).Vanishes bad value :=
  r4305_ok.vanishes tab_ready (by decide +kernel)

theorem r4306_vanishes :
    (tab.r4306.full K N tab).Vanishes bad value :=
  r4306_ok.vanishes tab_ready (by decide +kernel)

theorem r4313_vanishes :
    (tab.r4313.full K N tab).Vanishes bad value :=
  r4313_ok.vanishes tab_ready (by decide +kernel)

theorem r4314_vanishes :
    (tab.r4314.full K N tab).Vanishes bad value :=
  r4314_ok.vanishes tab_ready (by decide +kernel)

theorem r4321_vanishes :
    (tab.r4321.full K N tab).Vanishes bad value :=
  r4321_ok.vanishes tab_ready (by decide +kernel)

theorem r4322_vanishes :
    (tab.r4322.full K N tab).Vanishes bad value :=
  r4322_ok.vanishes tab_ready (by decide +kernel)

theorem r4324_vanishes :
    (tab.r4324.full K N tab).Vanishes bad value :=
  r4324_ok.vanishes tab_ready (by decide +kernel)

theorem r4325_vanishes :
    (tab.r4325.full K N tab).Vanishes bad value :=
  r4325_ok.vanishes tab_ready (by decide +kernel)

theorem r4328_vanishes :
    (tab.r4328.full K N tab).Vanishes bad value :=
  r4328_ok.vanishes tab_ready (by decide +kernel)

theorem r4329_vanishes :
    (tab.r4329.full K N tab).Vanishes bad value :=
  r4329_ok.vanishes tab_ready (by decide +kernel)

theorem r4335_vanishes :
    (tab.r4335.full K N tab).Vanishes bad value :=
  r4335_ok.vanishes tab_ready (by decide +kernel)

theorem r4338_vanishes :
    (tab.r4338.full K N tab).Vanishes bad value :=
  r4338_ok.vanishes tab_ready (by decide +kernel)

theorem r4340_vanishes :
    (tab.r4340.full K N tab).Vanishes bad value :=
  r4340_ok.vanishes tab_ready (by decide +kernel)

theorem r4343_vanishes :
    (tab.r4343.full K N tab).Vanishes bad value :=
  r4343_ok.vanishes tab_ready (by decide +kernel)

theorem r4344_vanishes :
    (tab.r4344.full K N tab).Vanishes bad value :=
  r4344_ok.vanishes tab_ready (by decide +kernel)

theorem r4351_vanishes :
    (tab.r4351.full K N tab).Vanishes bad value :=
  r4351_ok.vanishes tab_ready (by decide +kernel)

theorem r4354_vanishes :
    (tab.r4354.full K N tab).Vanishes bad value :=
  r4354_ok.vanishes tab_ready (by decide +kernel)

theorem r4355_vanishes :
    (tab.r4355.full K N tab).Vanishes bad value :=
  r4355_ok.vanishes tab_ready (by decide +kernel)

theorem r4365_vanishes :
    (tab.r4365.full K N tab).Vanishes bad value :=
  r4365_ok.vanishes tab_ready (by decide +kernel)

theorem r4366_vanishes :
    (tab.r4366.full K N tab).Vanishes bad value :=
  r4366_ok.vanishes tab_ready (by decide +kernel)

theorem r4371_vanishes :
    (tab.r4371.full K N tab).Vanishes bad value :=
  r4371_ok.vanishes tab_ready (by decide +kernel)

theorem r4372_vanishes :
    (tab.r4372.full K N tab).Vanishes bad value :=
  r4372_ok.vanishes tab_ready (by decide +kernel)

theorem r4380_vanishes :
    (tab.r4380.full K N tab).Vanishes bad value :=
  r4380_ok.vanishes tab_ready (by decide +kernel)

theorem r4382_vanishes :
    (tab.r4382.full K N tab).Vanishes bad value :=
  r4382_ok.vanishes tab_ready (by decide +kernel)

theorem r4383_vanishes :
    (tab.r4383.full K N tab).Vanishes bad value :=
  r4383_ok.vanishes tab_ready (by decide +kernel)

theorem r4384_vanishes :
    (tab.r4384.full K N tab).Vanishes bad value :=
  r4384_ok.vanishes tab_ready (by decide +kernel)

theorem r4386_vanishes :
    (tab.r4386.full K N tab).Vanishes bad value :=
  r4386_ok.vanishes tab_ready (by decide +kernel)

theorem r4392_vanishes :
    (tab.r4392.full K N tab).Vanishes bad value :=
  r4392_ok.vanishes tab_ready (by decide +kernel)

theorem r4397_vanishes :
    (tab.r4397.full K N tab).Vanishes bad value :=
  r4397_ok.vanishes tab_ready (by decide +kernel)

theorem r4400_vanishes :
    (tab.r4400.full K N tab).Vanishes bad value :=
  r4400_ok.vanishes tab_ready (by decide +kernel)

theorem r4401_vanishes :
    (tab.r4401.full K N tab).Vanishes bad value :=
  r4401_ok.vanishes tab_ready (by decide +kernel)

theorem r4402_vanishes :
    (tab.r4402.full K N tab).Vanishes bad value :=
  r4402_ok.vanishes tab_ready (by decide +kernel)

theorem r4403_vanishes :
    (tab.r4403.full K N tab).Vanishes bad value :=
  r4403_ok.vanishes tab_ready (by decide +kernel)

theorem r4406_vanishes :
    (tab.r4406.full K N tab).Vanishes bad value :=
  r4406_ok.vanishes tab_ready (by decide +kernel)

theorem r4408_vanishes :
    (tab.r4408.full K N tab).Vanishes bad value :=
  r4408_ok.vanishes tab_ready (by decide +kernel)

theorem r4410_vanishes :
    (tab.r4410.full K N tab).Vanishes bad value :=
  r4410_ok.vanishes tab_ready (by decide +kernel)

theorem r4411_vanishes :
    (tab.r4411.full K N tab).Vanishes bad value :=
  r4411_ok.vanishes tab_ready (by decide +kernel)

theorem r4413_vanishes :
    (tab.r4413.full K N tab).Vanishes bad value :=
  r4413_ok.vanishes tab_ready (by decide +kernel)

theorem r4416_vanishes :
    (tab.r4416.full K N tab).Vanishes bad value :=
  r4416_ok.vanishes tab_ready (by decide +kernel)

theorem r4417_vanishes :
    (tab.r4417.full K N tab).Vanishes bad value :=
  r4417_ok.vanishes tab_ready (by decide +kernel)

theorem r4418_vanishes :
    (tab.r4418.full K N tab).Vanishes bad value :=
  r4418_ok.vanishes tab_ready (by decide +kernel)

theorem r4419_vanishes :
    (tab.r4419.full K N tab).Vanishes bad value :=
  r4419_ok.vanishes tab_ready (by decide +kernel)

theorem r4420_vanishes :
    (tab.r4420.full K N tab).Vanishes bad value :=
  r4420_ok.vanishes tab_ready (by decide +kernel)

theorem r4421_vanishes :
    (tab.r4421.full K N tab).Vanishes bad value :=
  r4421_ok.vanishes tab_ready (by decide +kernel)

theorem r4422_vanishes :
    (tab.r4422.full K N tab).Vanishes bad value :=
  r4422_ok.vanishes tab_ready (by decide +kernel)

theorem r4424_vanishes :
    (tab.r4424.full K N tab).Vanishes bad value :=
  r4424_ok.vanishes tab_ready (by decide +kernel)

theorem r4426_vanishes :
    (tab.r4426.full K N tab).Vanishes bad value :=
  r4426_ok.vanishes tab_ready (by decide +kernel)

theorem r4429_vanishes :
    (tab.r4429.full K N tab).Vanishes bad value :=
  r4429_ok.vanishes tab_ready (by decide +kernel)

theorem r4433_vanishes :
    (tab.r4433.full K N tab).Vanishes bad value :=
  r4433_ok.vanishes tab_ready (by decide +kernel)

theorem r4434_vanishes :
    (tab.r4434.full K N tab).Vanishes bad value :=
  r4434_ok.vanishes tab_ready (by decide +kernel)

theorem r4437_vanishes :
    (tab.r4437.full K N tab).Vanishes bad value :=
  r4437_ok.vanishes tab_ready (by decide +kernel)

theorem r4441_vanishes :
    (tab.r4441.full K N tab).Vanishes bad value :=
  r4441_ok.vanishes tab_ready (by decide +kernel)

theorem r4442_vanishes :
    (tab.r4442.full K N tab).Vanishes bad value :=
  r4442_ok.vanishes tab_ready (by decide +kernel)

theorem x12_vanishes :
    (tab.x12.full K N tab).Vanishes bad value :=
  x12_ok.vanishes tab_ready (by decide +kernel)

theorem x13_vanishes :
    (tab.x13.full K N tab).Vanishes bad value :=
  x13_ok.vanishes tab_ready (by decide +kernel)

theorem x15_vanishes :
    (tab.x15.full K N tab).Vanishes bad value :=
  x15_ok.vanishes tab_ready (by decide +kernel)

theorem x17_vanishes :
    (tab.x17.full K N tab).Vanishes bad value :=
  x17_ok.vanishes tab_ready (by decide +kernel)

theorem x23_vanishes :
    (tab.x23.full K N tab).Vanishes bad value :=
  x23_ok.vanishes tab_ready (by decide +kernel)

theorem x24_vanishes :
    (tab.x24.full K N tab).Vanishes bad value :=
  x24_ok.vanishes tab_ready (by decide +kernel)

theorem x25_vanishes :
    (tab.x25.full K N tab).Vanishes bad value :=
  x25_ok.vanishes tab_ready (by decide +kernel)

theorem x30_vanishes :
    (tab.x30.full K N tab).Vanishes bad value :=
  x30_ok.vanishes tab_ready (by decide +kernel)

theorem x31_vanishes :
    (tab.x31.full K N tab).Vanishes bad value :=
  x31_ok.vanishes tab_ready (by decide +kernel)

theorem x39_vanishes :
    (tab.x39.full K N tab).Vanishes bad value :=
  x39_ok.vanishes tab_ready (by decide +kernel)

theorem x40_vanishes :
    (tab.x40.full K N tab).Vanishes bad value :=
  x40_ok.vanishes tab_ready (by decide +kernel)

theorem x42_vanishes :
    (tab.x42.full K N tab).Vanishes bad value :=
  x42_ok.vanishes tab_ready (by decide +kernel)

theorem x46_vanishes :
    (tab.x46.full K N tab).Vanishes bad value :=
  x46_ok.vanishes tab_ready (by decide +kernel)

theorem x47_vanishes :
    (tab.x47.full K N tab).Vanishes bad value :=
  x47_ok.vanishes tab_ready (by decide +kernel)

theorem x50_vanishes :
    (tab.x50.full K N tab).Vanishes bad value :=
  x50_ok.vanishes tab_ready (by decide +kernel)

end QED.FourLoop.LoopC.NumC.System3
