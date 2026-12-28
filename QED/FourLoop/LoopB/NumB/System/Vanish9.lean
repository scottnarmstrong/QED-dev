/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Ready
public import QED.FourLoop.LoopB.NumB.System.Rows21
public import QED.FourLoop.LoopB.NumB.System.Rows22
public import QED.FourLoop.LoopB.NumB.System.Rows23
public import QED.FourLoop.LoopB.NumB.System.Rows24

/-!
# The relations of the certificates at `d = 4`, part 9

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

theorem r3220_vanishes : (tab.r3220.full K N tab).Vanishes bad value :=
  r3220_ok.vanishes tab_ready (by decide +kernel)

theorem r3221_vanishes : (tab.r3221.full K N tab).Vanishes bad value :=
  r3221_ok.vanishes tab_ready (by decide +kernel)

theorem r3222_vanishes : (tab.r3222.full K N tab).Vanishes bad value :=
  r3222_ok.vanishes tab_ready (by decide +kernel)

theorem r3223_vanishes : (tab.r3223.full K N tab).Vanishes bad value :=
  r3223_ok.vanishes tab_ready (by decide +kernel)

theorem r3224_vanishes : (tab.r3224.full K N tab).Vanishes bad value :=
  r3224_ok.vanishes tab_ready (by decide +kernel)

theorem r3225_vanishes : (tab.r3225.full K N tab).Vanishes bad value :=
  r3225_ok.vanishes tab_ready (by decide +kernel)

theorem r3226_vanishes : (tab.r3226.full K N tab).Vanishes bad value :=
  r3226_ok.vanishes tab_ready (by decide +kernel)

theorem r3227_vanishes : (tab.r3227.full K N tab).Vanishes bad value :=
  r3227_ok.vanishes tab_ready (by decide +kernel)

theorem r3228_vanishes : (tab.r3228.full K N tab).Vanishes bad value :=
  r3228_ok.vanishes tab_ready (by decide +kernel)

theorem r3230_vanishes : (tab.r3230.full K N tab).Vanishes bad value :=
  r3230_ok.vanishes tab_ready (by decide +kernel)

theorem r3231_vanishes : (tab.r3231.full K N tab).Vanishes bad value :=
  r3231_ok.vanishes tab_ready (by decide +kernel)

theorem r3232_vanishes : (tab.r3232.full K N tab).Vanishes bad value :=
  r3232_ok.vanishes tab_ready (by decide +kernel)

theorem r3233_vanishes : (tab.r3233.full K N tab).Vanishes bad value :=
  r3233_ok.vanishes tab_ready (by decide +kernel)

theorem r3234_vanishes : (tab.r3234.full K N tab).Vanishes bad value :=
  r3234_ok.vanishes tab_ready (by decide +kernel)

theorem r3235_vanishes : (tab.r3235.full K N tab).Vanishes bad value :=
  r3235_ok.vanishes tab_ready (by decide +kernel)

theorem r3236_vanishes : (tab.r3236.full K N tab).Vanishes bad value :=
  r3236_ok.vanishes tab_ready (by decide +kernel)

theorem r3237_vanishes : (tab.r3237.full K N tab).Vanishes bad value :=
  r3237_ok.vanishes tab_ready (by decide +kernel)

theorem r3238_vanishes : (tab.r3238.full K N tab).Vanishes bad value :=
  r3238_ok.vanishes tab_ready (by decide +kernel)

theorem r3239_vanishes : (tab.r3239.full K N tab).Vanishes bad value :=
  r3239_ok.vanishes tab_ready (by decide +kernel)

theorem r3240_vanishes : (tab.r3240.full K N tab).Vanishes bad value :=
  r3240_ok.vanishes tab_ready (by decide +kernel)

theorem r3241_vanishes : (tab.r3241.full K N tab).Vanishes bad value :=
  r3241_ok.vanishes tab_ready (by decide +kernel)

theorem r3242_vanishes : (tab.r3242.full K N tab).Vanishes bad value :=
  r3242_ok.vanishes tab_ready (by decide +kernel)

theorem r3243_vanishes : (tab.r3243.full K N tab).Vanishes bad value :=
  r3243_ok.vanishes tab_ready (by decide +kernel)

theorem r3244_vanishes : (tab.r3244.full K N tab).Vanishes bad value :=
  r3244_ok.vanishes tab_ready (by decide +kernel)

theorem r3245_vanishes : (tab.r3245.full K N tab).Vanishes bad value :=
  r3245_ok.vanishes tab_ready (by decide +kernel)

theorem r3246_vanishes : (tab.r3246.full K N tab).Vanishes bad value :=
  r3246_ok.vanishes tab_ready (by decide +kernel)

theorem r3247_vanishes : (tab.r3247.full K N tab).Vanishes bad value :=
  r3247_ok.vanishes tab_ready (by decide +kernel)

theorem r3248_vanishes : (tab.r3248.full K N tab).Vanishes bad value :=
  r3248_ok.vanishes tab_ready (by decide +kernel)

theorem r3249_vanishes : (tab.r3249.full K N tab).Vanishes bad value :=
  r3249_ok.vanishes tab_ready (by decide +kernel)

theorem r3250_vanishes : (tab.r3250.full K N tab).Vanishes bad value :=
  r3250_ok.vanishes tab_ready (by decide +kernel)

theorem r3251_vanishes : (tab.r3251.full K N tab).Vanishes bad value :=
  r3251_ok.vanishes tab_ready (by decide +kernel)

theorem r3252_vanishes : (tab.r3252.full K N tab).Vanishes bad value :=
  r3252_ok.vanishes tab_ready (by decide +kernel)

theorem r3254_vanishes : (tab.r3254.full K N tab).Vanishes bad value :=
  r3254_ok.vanishes tab_ready (by decide +kernel)

theorem r3255_vanishes : (tab.r3255.full K N tab).Vanishes bad value :=
  r3255_ok.vanishes tab_ready (by decide +kernel)

theorem r3256_vanishes : (tab.r3256.full K N tab).Vanishes bad value :=
  r3256_ok.vanishes tab_ready (by decide +kernel)

theorem r3257_vanishes : (tab.r3257.full K N tab).Vanishes bad value :=
  r3257_ok.vanishes tab_ready (by decide +kernel)

theorem r3258_vanishes : (tab.r3258.full K N tab).Vanishes bad value :=
  r3258_ok.vanishes tab_ready (by decide +kernel)

theorem r3259_vanishes : (tab.r3259.full K N tab).Vanishes bad value :=
  r3259_ok.vanishes tab_ready (by decide +kernel)

theorem r3260_vanishes : (tab.r3260.full K N tab).Vanishes bad value :=
  r3260_ok.vanishes tab_ready (by decide +kernel)

theorem r3261_vanishes : (tab.r3261.full K N tab).Vanishes bad value :=
  r3261_ok.vanishes tab_ready (by decide +kernel)

theorem r3262_vanishes : (tab.r3262.full K N tab).Vanishes bad value :=
  r3262_ok.vanishes tab_ready (by decide +kernel)

theorem r3263_vanishes : (tab.r3263.full K N tab).Vanishes bad value :=
  r3263_ok.vanishes tab_ready (by decide +kernel)

theorem r3264_vanishes : (tab.r3264.full K N tab).Vanishes bad value :=
  r3264_ok.vanishes tab_ready (by decide +kernel)

theorem r3265_vanishes : (tab.r3265.full K N tab).Vanishes bad value :=
  r3265_ok.vanishes tab_ready (by decide +kernel)

theorem r3266_vanishes : (tab.r3266.full K N tab).Vanishes bad value :=
  r3266_ok.vanishes tab_ready (by decide +kernel)

theorem r3267_vanishes : (tab.r3267.full K N tab).Vanishes bad value :=
  r3267_ok.vanishes tab_ready (by decide +kernel)

theorem r3268_vanishes : (tab.r3268.full K N tab).Vanishes bad value :=
  r3268_ok.vanishes tab_ready (by decide +kernel)

theorem r3270_vanishes : (tab.r3270.full K N tab).Vanishes bad value :=
  r3270_ok.vanishes tab_ready (by decide +kernel)

theorem r3271_vanishes : (tab.r3271.full K N tab).Vanishes bad value :=
  r3271_ok.vanishes tab_ready (by decide +kernel)

theorem r3272_vanishes : (tab.r3272.full K N tab).Vanishes bad value :=
  r3272_ok.vanishes tab_ready (by decide +kernel)

theorem r3273_vanishes : (tab.r3273.full K N tab).Vanishes bad value :=
  r3273_ok.vanishes tab_ready (by decide +kernel)

theorem r3274_vanishes : (tab.r3274.full K N tab).Vanishes bad value :=
  r3274_ok.vanishes tab_ready (by decide +kernel)

theorem r3275_vanishes : (tab.r3275.full K N tab).Vanishes bad value :=
  r3275_ok.vanishes tab_ready (by decide +kernel)

theorem r3276_vanishes : (tab.r3276.full K N tab).Vanishes bad value :=
  r3276_ok.vanishes tab_ready (by decide +kernel)

theorem r3277_vanishes : (tab.r3277.full K N tab).Vanishes bad value :=
  r3277_ok.vanishes tab_ready (by decide +kernel)

theorem r3278_vanishes : (tab.r3278.full K N tab).Vanishes bad value :=
  r3278_ok.vanishes tab_ready (by decide +kernel)

theorem r3279_vanishes : (tab.r3279.full K N tab).Vanishes bad value :=
  r3279_ok.vanishes tab_ready (by decide +kernel)

theorem r3280_vanishes : (tab.r3280.full K N tab).Vanishes bad value :=
  r3280_ok.vanishes tab_ready (by decide +kernel)

theorem r3281_vanishes : (tab.r3281.full K N tab).Vanishes bad value :=
  r3281_ok.vanishes tab_ready (by decide +kernel)

theorem r3282_vanishes : (tab.r3282.full K N tab).Vanishes bad value :=
  r3282_ok.vanishes tab_ready (by decide +kernel)

theorem r3283_vanishes : (tab.r3283.full K N tab).Vanishes bad value :=
  r3283_ok.vanishes tab_ready (by decide +kernel)

theorem r3284_vanishes : (tab.r3284.full K N tab).Vanishes bad value :=
  r3284_ok.vanishes tab_ready (by decide +kernel)

theorem r3285_vanishes : (tab.r3285.full K N tab).Vanishes bad value :=
  r3285_ok.vanishes tab_ready (by decide +kernel)

theorem r3286_vanishes : (tab.r3286.full K N tab).Vanishes bad value :=
  r3286_ok.vanishes tab_ready (by decide +kernel)

theorem r3287_vanishes : (tab.r3287.full K N tab).Vanishes bad value :=
  r3287_ok.vanishes tab_ready (by decide +kernel)

theorem r3288_vanishes : (tab.r3288.full K N tab).Vanishes bad value :=
  r3288_ok.vanishes tab_ready (by decide +kernel)

theorem r3289_vanishes : (tab.r3289.full K N tab).Vanishes bad value :=
  r3289_ok.vanishes tab_ready (by decide +kernel)

theorem r3290_vanishes : (tab.r3290.full K N tab).Vanishes bad value :=
  r3290_ok.vanishes tab_ready (by decide +kernel)

theorem r3291_vanishes : (tab.r3291.full K N tab).Vanishes bad value :=
  r3291_ok.vanishes tab_ready (by decide +kernel)

theorem r3292_vanishes : (tab.r3292.full K N tab).Vanishes bad value :=
  r3292_ok.vanishes tab_ready (by decide +kernel)

theorem r3293_vanishes : (tab.r3293.full K N tab).Vanishes bad value :=
  r3293_ok.vanishes tab_ready (by decide +kernel)

theorem r3294_vanishes : (tab.r3294.full K N tab).Vanishes bad value :=
  r3294_ok.vanishes tab_ready (by decide +kernel)

theorem r3295_vanishes : (tab.r3295.full K N tab).Vanishes bad value :=
  r3295_ok.vanishes tab_ready (by decide +kernel)

theorem r3296_vanishes : (tab.r3296.full K N tab).Vanishes bad value :=
  r3296_ok.vanishes tab_ready (by decide +kernel)

theorem r3297_vanishes : (tab.r3297.full K N tab).Vanishes bad value :=
  r3297_ok.vanishes tab_ready (by decide +kernel)

theorem r3298_vanishes : (tab.r3298.full K N tab).Vanishes bad value :=
  r3298_ok.vanishes tab_ready (by decide +kernel)

theorem r3299_vanishes : (tab.r3299.full K N tab).Vanishes bad value :=
  r3299_ok.vanishes tab_ready (by decide +kernel)

theorem r3301_vanishes : (tab.r3301.full K N tab).Vanishes bad value :=
  r3301_ok.vanishes tab_ready (by decide +kernel)

theorem r3302_vanishes : (tab.r3302.full K N tab).Vanishes bad value :=
  r3302_ok.vanishes tab_ready (by decide +kernel)

theorem r3303_vanishes : (tab.r3303.full K N tab).Vanishes bad value :=
  r3303_ok.vanishes tab_ready (by decide +kernel)

theorem r3304_vanishes : (tab.r3304.full K N tab).Vanishes bad value :=
  r3304_ok.vanishes tab_ready (by decide +kernel)

theorem r3305_vanishes : (tab.r3305.full K N tab).Vanishes bad value :=
  r3305_ok.vanishes tab_ready (by decide +kernel)

theorem r3306_vanishes : (tab.r3306.full K N tab).Vanishes bad value :=
  r3306_ok.vanishes tab_ready (by decide +kernel)

theorem r3307_vanishes : (tab.r3307.full K N tab).Vanishes bad value :=
  r3307_ok.vanishes tab_ready (by decide +kernel)

theorem r3308_vanishes : (tab.r3308.full K N tab).Vanishes bad value :=
  r3308_ok.vanishes tab_ready (by decide +kernel)

theorem r3309_vanishes : (tab.r3309.full K N tab).Vanishes bad value :=
  r3309_ok.vanishes tab_ready (by decide +kernel)

theorem r3310_vanishes : (tab.r3310.full K N tab).Vanishes bad value :=
  r3310_ok.vanishes tab_ready (by decide +kernel)

theorem r3311_vanishes : (tab.r3311.full K N tab).Vanishes bad value :=
  r3311_ok.vanishes tab_ready (by decide +kernel)

theorem r3312_vanishes : (tab.r3312.full K N tab).Vanishes bad value :=
  r3312_ok.vanishes tab_ready (by decide +kernel)

theorem r3313_vanishes : (tab.r3313.full K N tab).Vanishes bad value :=
  r3313_ok.vanishes tab_ready (by decide +kernel)

theorem r3314_vanishes : (tab.r3314.full K N tab).Vanishes bad value :=
  r3314_ok.vanishes tab_ready (by decide +kernel)

theorem r3315_vanishes : (tab.r3315.full K N tab).Vanishes bad value :=
  r3315_ok.vanishes tab_ready (by decide +kernel)

theorem r3316_vanishes : (tab.r3316.full K N tab).Vanishes bad value :=
  r3316_ok.vanishes tab_ready (by decide +kernel)

theorem r3317_vanishes : (tab.r3317.full K N tab).Vanishes bad value :=
  r3317_ok.vanishes tab_ready (by decide +kernel)

theorem r3318_vanishes : (tab.r3318.full K N tab).Vanishes bad value :=
  r3318_ok.vanishes tab_ready (by decide +kernel)

theorem r3319_vanishes : (tab.r3319.full K N tab).Vanishes bad value :=
  r3319_ok.vanishes tab_ready (by decide +kernel)

theorem r3320_vanishes : (tab.r3320.full K N tab).Vanishes bad value :=
  r3320_ok.vanishes tab_ready (by decide +kernel)

theorem r3321_vanishes : (tab.r3321.full K N tab).Vanishes bad value :=
  r3321_ok.vanishes tab_ready (by decide +kernel)

theorem r3322_vanishes : (tab.r3322.full K N tab).Vanishes bad value :=
  r3322_ok.vanishes tab_ready (by decide +kernel)

theorem r3323_vanishes : (tab.r3323.full K N tab).Vanishes bad value :=
  r3323_ok.vanishes tab_ready (by decide +kernel)

theorem r3324_vanishes : (tab.r3324.full K N tab).Vanishes bad value :=
  r3324_ok.vanishes tab_ready (by decide +kernel)

theorem r3325_vanishes : (tab.r3325.full K N tab).Vanishes bad value :=
  r3325_ok.vanishes tab_ready (by decide +kernel)

theorem r3326_vanishes : (tab.r3326.full K N tab).Vanishes bad value :=
  r3326_ok.vanishes tab_ready (by decide +kernel)

theorem r3332_vanishes : (tab.r3332.full K N tab).Vanishes bad value :=
  r3332_ok.vanishes tab_ready (by decide +kernel)

theorem r3333_vanishes : (tab.r3333.full K N tab).Vanishes bad value :=
  r3333_ok.vanishes tab_ready (by decide +kernel)

theorem r3335_vanishes : (tab.r3335.full K N tab).Vanishes bad value :=
  r3335_ok.vanishes tab_ready (by decide +kernel)

theorem r3336_vanishes : (tab.r3336.full K N tab).Vanishes bad value :=
  r3336_ok.vanishes tab_ready (by decide +kernel)

theorem r3337_vanishes : (tab.r3337.full K N tab).Vanishes bad value :=
  r3337_ok.vanishes tab_ready (by decide +kernel)

theorem r3338_vanishes : (tab.r3338.full K N tab).Vanishes bad value :=
  r3338_ok.vanishes tab_ready (by decide +kernel)

theorem r3340_vanishes : (tab.r3340.full K N tab).Vanishes bad value :=
  r3340_ok.vanishes tab_ready (by decide +kernel)

theorem r3341_vanishes : (tab.r3341.full K N tab).Vanishes bad value :=
  r3341_ok.vanishes tab_ready (by decide +kernel)

theorem r3342_vanishes : (tab.r3342.full K N tab).Vanishes bad value :=
  r3342_ok.vanishes tab_ready (by decide +kernel)

theorem r3343_vanishes : (tab.r3343.full K N tab).Vanishes bad value :=
  r3343_ok.vanishes tab_ready (by decide +kernel)

theorem r3344_vanishes : (tab.r3344.full K N tab).Vanishes bad value :=
  r3344_ok.vanishes tab_ready (by decide +kernel)

theorem r3345_vanishes : (tab.r3345.full K N tab).Vanishes bad value :=
  r3345_ok.vanishes tab_ready (by decide +kernel)

theorem r3346_vanishes : (tab.r3346.full K N tab).Vanishes bad value :=
  r3346_ok.vanishes tab_ready (by decide +kernel)

theorem r3347_vanishes : (tab.r3347.full K N tab).Vanishes bad value :=
  r3347_ok.vanishes tab_ready (by decide +kernel)

theorem r3348_vanishes : (tab.r3348.full K N tab).Vanishes bad value :=
  r3348_ok.vanishes tab_ready (by decide +kernel)

theorem r3349_vanishes : (tab.r3349.full K N tab).Vanishes bad value :=
  r3349_ok.vanishes tab_ready (by decide +kernel)

theorem r3350_vanishes : (tab.r3350.full K N tab).Vanishes bad value :=
  r3350_ok.vanishes tab_ready (by decide +kernel)

theorem r3351_vanishes : (tab.r3351.full K N tab).Vanishes bad value :=
  r3351_ok.vanishes tab_ready (by decide +kernel)

theorem r3352_vanishes : (tab.r3352.full K N tab).Vanishes bad value :=
  r3352_ok.vanishes tab_ready (by decide +kernel)

theorem r3354_vanishes : (tab.r3354.full K N tab).Vanishes bad value :=
  r3354_ok.vanishes tab_ready (by decide +kernel)

theorem r3355_vanishes : (tab.r3355.full K N tab).Vanishes bad value :=
  r3355_ok.vanishes tab_ready (by decide +kernel)

theorem r3358_vanishes : (tab.r3358.full K N tab).Vanishes bad value :=
  r3358_ok.vanishes tab_ready (by decide +kernel)

theorem r3359_vanishes : (tab.r3359.full K N tab).Vanishes bad value :=
  r3359_ok.vanishes tab_ready (by decide +kernel)

theorem r3360_vanishes : (tab.r3360.full K N tab).Vanishes bad value :=
  r3360_ok.vanishes tab_ready (by decide +kernel)

theorem r3361_vanishes : (tab.r3361.full K N tab).Vanishes bad value :=
  r3361_ok.vanishes tab_ready (by decide +kernel)

theorem r3362_vanishes : (tab.r3362.full K N tab).Vanishes bad value :=
  r3362_ok.vanishes tab_ready (by decide +kernel)

theorem r3363_vanishes : (tab.r3363.full K N tab).Vanishes bad value :=
  r3363_ok.vanishes tab_ready (by decide +kernel)

theorem r3364_vanishes : (tab.r3364.full K N tab).Vanishes bad value :=
  r3364_ok.vanishes tab_ready (by decide +kernel)

theorem r3365_vanishes : (tab.r3365.full K N tab).Vanishes bad value :=
  r3365_ok.vanishes tab_ready (by decide +kernel)

theorem r3366_vanishes : (tab.r3366.full K N tab).Vanishes bad value :=
  r3366_ok.vanishes tab_ready (by decide +kernel)

theorem r3367_vanishes : (tab.r3367.full K N tab).Vanishes bad value :=
  r3367_ok.vanishes tab_ready (by decide +kernel)

theorem r3368_vanishes : (tab.r3368.full K N tab).Vanishes bad value :=
  r3368_ok.vanishes tab_ready (by decide +kernel)

theorem r3369_vanishes : (tab.r3369.full K N tab).Vanishes bad value :=
  r3369_ok.vanishes tab_ready (by decide +kernel)

theorem r3370_vanishes : (tab.r3370.full K N tab).Vanishes bad value :=
  r3370_ok.vanishes tab_ready (by decide +kernel)

theorem r3371_vanishes : (tab.r3371.full K N tab).Vanishes bad value :=
  r3371_ok.vanishes tab_ready (by decide +kernel)

theorem r3373_vanishes : (tab.r3373.full K N tab).Vanishes bad value :=
  r3373_ok.vanishes tab_ready (by decide +kernel)

theorem r3374_vanishes : (tab.r3374.full K N tab).Vanishes bad value :=
  r3374_ok.vanishes tab_ready (by decide +kernel)

theorem r3375_vanishes : (tab.r3375.full K N tab).Vanishes bad value :=
  r3375_ok.vanishes tab_ready (by decide +kernel)

theorem r3376_vanishes : (tab.r3376.full K N tab).Vanishes bad value :=
  r3376_ok.vanishes tab_ready (by decide +kernel)

theorem r3377_vanishes : (tab.r3377.full K N tab).Vanishes bad value :=
  r3377_ok.vanishes tab_ready (by decide +kernel)

theorem r3378_vanishes : (tab.r3378.full K N tab).Vanishes bad value :=
  r3378_ok.vanishes tab_ready (by decide +kernel)

theorem r3380_vanishes : (tab.r3380.full K N tab).Vanishes bad value :=
  r3380_ok.vanishes tab_ready (by decide +kernel)

theorem r3381_vanishes : (tab.r3381.full K N tab).Vanishes bad value :=
  r3381_ok.vanishes tab_ready (by decide +kernel)

theorem r3382_vanishes : (tab.r3382.full K N tab).Vanishes bad value :=
  r3382_ok.vanishes tab_ready (by decide +kernel)

theorem r3383_vanishes : (tab.r3383.full K N tab).Vanishes bad value :=
  r3383_ok.vanishes tab_ready (by decide +kernel)

theorem r3384_vanishes : (tab.r3384.full K N tab).Vanishes bad value :=
  r3384_ok.vanishes tab_ready (by decide +kernel)

theorem r3385_vanishes : (tab.r3385.full K N tab).Vanishes bad value :=
  r3385_ok.vanishes tab_ready (by decide +kernel)

theorem r3386_vanishes : (tab.r3386.full K N tab).Vanishes bad value :=
  r3386_ok.vanishes tab_ready (by decide +kernel)

theorem r3387_vanishes : (tab.r3387.full K N tab).Vanishes bad value :=
  r3387_ok.vanishes tab_ready (by decide +kernel)

theorem r3388_vanishes : (tab.r3388.full K N tab).Vanishes bad value :=
  r3388_ok.vanishes tab_ready (by decide +kernel)

theorem r3389_vanishes : (tab.r3389.full K N tab).Vanishes bad value :=
  r3389_ok.vanishes tab_ready (by decide +kernel)

theorem r3392_vanishes : (tab.r3392.full K N tab).Vanishes bad value :=
  r3392_ok.vanishes tab_ready (by decide +kernel)

theorem r3393_vanishes : (tab.r3393.full K N tab).Vanishes bad value :=
  r3393_ok.vanishes tab_ready (by decide +kernel)

theorem r3395_vanishes : (tab.r3395.full K N tab).Vanishes bad value :=
  r3395_ok.vanishes tab_ready (by decide +kernel)

theorem r3396_vanishes : (tab.r3396.full K N tab).Vanishes bad value :=
  r3396_ok.vanishes tab_ready (by decide +kernel)

theorem r3397_vanishes : (tab.r3397.full K N tab).Vanishes bad value :=
  r3397_ok.vanishes tab_ready (by decide +kernel)

theorem r3405_vanishes : (tab.r3405.full K N tab).Vanishes bad value :=
  r3405_ok.vanishes tab_ready (by decide +kernel)

theorem r3407_vanishes : (tab.r3407.full K N tab).Vanishes bad value :=
  r3407_ok.vanishes tab_ready (by decide +kernel)

theorem r3408_vanishes : (tab.r3408.full K N tab).Vanishes bad value :=
  r3408_ok.vanishes tab_ready (by decide +kernel)

theorem r3409_vanishes : (tab.r3409.full K N tab).Vanishes bad value :=
  r3409_ok.vanishes tab_ready (by decide +kernel)

theorem r3410_vanishes : (tab.r3410.full K N tab).Vanishes bad value :=
  r3410_ok.vanishes tab_ready (by decide +kernel)

theorem r3411_vanishes : (tab.r3411.full K N tab).Vanishes bad value :=
  r3411_ok.vanishes tab_ready (by decide +kernel)

theorem r3412_vanishes : (tab.r3412.full K N tab).Vanishes bad value :=
  r3412_ok.vanishes tab_ready (by decide +kernel)

theorem r3413_vanishes : (tab.r3413.full K N tab).Vanishes bad value :=
  r3413_ok.vanishes tab_ready (by decide +kernel)

theorem r3414_vanishes : (tab.r3414.full K N tab).Vanishes bad value :=
  r3414_ok.vanishes tab_ready (by decide +kernel)

theorem r3415_vanishes : (tab.r3415.full K N tab).Vanishes bad value :=
  r3415_ok.vanishes tab_ready (by decide +kernel)

theorem r3416_vanishes : (tab.r3416.full K N tab).Vanishes bad value :=
  r3416_ok.vanishes tab_ready (by decide +kernel)

theorem r3417_vanishes : (tab.r3417.full K N tab).Vanishes bad value :=
  r3417_ok.vanishes tab_ready (by decide +kernel)

theorem r3418_vanishes : (tab.r3418.full K N tab).Vanishes bad value :=
  r3418_ok.vanishes tab_ready (by decide +kernel)

theorem r3419_vanishes : (tab.r3419.full K N tab).Vanishes bad value :=
  r3419_ok.vanishes tab_ready (by decide +kernel)

theorem r3420_vanishes : (tab.r3420.full K N tab).Vanishes bad value :=
  r3420_ok.vanishes tab_ready (by decide +kernel)

theorem r3421_vanishes : (tab.r3421.full K N tab).Vanishes bad value :=
  r3421_ok.vanishes tab_ready (by decide +kernel)

theorem r3422_vanishes : (tab.r3422.full K N tab).Vanishes bad value :=
  r3422_ok.vanishes tab_ready (by decide +kernel)

theorem r3425_vanishes : (tab.r3425.full K N tab).Vanishes bad value :=
  r3425_ok.vanishes tab_ready (by decide +kernel)

theorem r3427_vanishes : (tab.r3427.full K N tab).Vanishes bad value :=
  r3427_ok.vanishes tab_ready (by decide +kernel)

theorem r3428_vanishes : (tab.r3428.full K N tab).Vanishes bad value :=
  r3428_ok.vanishes tab_ready (by decide +kernel)

theorem r3430_vanishes : (tab.r3430.full K N tab).Vanishes bad value :=
  r3430_ok.vanishes tab_ready (by decide +kernel)

theorem r3431_vanishes : (tab.r3431.full K N tab).Vanishes bad value :=
  r3431_ok.vanishes tab_ready (by decide +kernel)

theorem r3432_vanishes : (tab.r3432.full K N tab).Vanishes bad value :=
  r3432_ok.vanishes tab_ready (by decide +kernel)

theorem r3433_vanishes : (tab.r3433.full K N tab).Vanishes bad value :=
  r3433_ok.vanishes tab_ready (by decide +kernel)

theorem r3434_vanishes : (tab.r3434.full K N tab).Vanishes bad value :=
  r3434_ok.vanishes tab_ready (by decide +kernel)

theorem r3435_vanishes : (tab.r3435.full K N tab).Vanishes bad value :=
  r3435_ok.vanishes tab_ready (by decide +kernel)

theorem r3436_vanishes : (tab.r3436.full K N tab).Vanishes bad value :=
  r3436_ok.vanishes tab_ready (by decide +kernel)

theorem r3437_vanishes : (tab.r3437.full K N tab).Vanishes bad value :=
  r3437_ok.vanishes tab_ready (by decide +kernel)

theorem r3438_vanishes : (tab.r3438.full K N tab).Vanishes bad value :=
  r3438_ok.vanishes tab_ready (by decide +kernel)

theorem r3440_vanishes : (tab.r3440.full K N tab).Vanishes bad value :=
  r3440_ok.vanishes tab_ready (by decide +kernel)

theorem r3446_vanishes : (tab.r3446.full K N tab).Vanishes bad value :=
  r3446_ok.vanishes tab_ready (by decide +kernel)

theorem r3448_vanishes : (tab.r3448.full K N tab).Vanishes bad value :=
  r3448_ok.vanishes tab_ready (by decide +kernel)

theorem r3449_vanishes : (tab.r3449.full K N tab).Vanishes bad value :=
  r3449_ok.vanishes tab_ready (by decide +kernel)

theorem r3452_vanishes : (tab.r3452.full K N tab).Vanishes bad value :=
  r3452_ok.vanishes tab_ready (by decide +kernel)

theorem r3456_vanishes : (tab.r3456.full K N tab).Vanishes bad value :=
  r3456_ok.vanishes tab_ready (by decide +kernel)

theorem r3457_vanishes : (tab.r3457.full K N tab).Vanishes bad value :=
  r3457_ok.vanishes tab_ready (by decide +kernel)

theorem r3458_vanishes : (tab.r3458.full K N tab).Vanishes bad value :=
  r3458_ok.vanishes tab_ready (by decide +kernel)

theorem r3462_vanishes : (tab.r3462.full K N tab).Vanishes bad value :=
  r3462_ok.vanishes tab_ready (by decide +kernel)

theorem r3463_vanishes : (tab.r3463.full K N tab).Vanishes bad value :=
  r3463_ok.vanishes tab_ready (by decide +kernel)

theorem r3464_vanishes : (tab.r3464.full K N tab).Vanishes bad value :=
  r3464_ok.vanishes tab_ready (by decide +kernel)

theorem r3465_vanishes : (tab.r3465.full K N tab).Vanishes bad value :=
  r3465_ok.vanishes tab_ready (by decide +kernel)

theorem r3466_vanishes : (tab.r3466.full K N tab).Vanishes bad value :=
  r3466_ok.vanishes tab_ready (by decide +kernel)

theorem r3467_vanishes : (tab.r3467.full K N tab).Vanishes bad value :=
  r3467_ok.vanishes tab_ready (by decide +kernel)

theorem r3468_vanishes : (tab.r3468.full K N tab).Vanishes bad value :=
  r3468_ok.vanishes tab_ready (by decide +kernel)

theorem r3469_vanishes : (tab.r3469.full K N tab).Vanishes bad value :=
  r3469_ok.vanishes tab_ready (by decide +kernel)

theorem r3470_vanishes : (tab.r3470.full K N tab).Vanishes bad value :=
  r3470_ok.vanishes tab_ready (by decide +kernel)

theorem r3471_vanishes : (tab.r3471.full K N tab).Vanishes bad value :=
  r3471_ok.vanishes tab_ready (by decide +kernel)

theorem r3472_vanishes : (tab.r3472.full K N tab).Vanishes bad value :=
  r3472_ok.vanishes tab_ready (by decide +kernel)

theorem r3473_vanishes : (tab.r3473.full K N tab).Vanishes bad value :=
  r3473_ok.vanishes tab_ready (by decide +kernel)

theorem r3474_vanishes : (tab.r3474.full K N tab).Vanishes bad value :=
  r3474_ok.vanishes tab_ready (by decide +kernel)

theorem r3475_vanishes : (tab.r3475.full K N tab).Vanishes bad value :=
  r3475_ok.vanishes tab_ready (by decide +kernel)

theorem r3476_vanishes : (tab.r3476.full K N tab).Vanishes bad value :=
  r3476_ok.vanishes tab_ready (by decide +kernel)

theorem r3479_vanishes : (tab.r3479.full K N tab).Vanishes bad value :=
  r3479_ok.vanishes tab_ready (by decide +kernel)

theorem r3482_vanishes : (tab.r3482.full K N tab).Vanishes bad value :=
  r3482_ok.vanishes tab_ready (by decide +kernel)

theorem r3484_vanishes : (tab.r3484.full K N tab).Vanishes bad value :=
  r3484_ok.vanishes tab_ready (by decide +kernel)

theorem r3486_vanishes : (tab.r3486.full K N tab).Vanishes bad value :=
  r3486_ok.vanishes tab_ready (by decide +kernel)

theorem r3487_vanishes : (tab.r3487.full K N tab).Vanishes bad value :=
  r3487_ok.vanishes tab_ready (by decide +kernel)

theorem r3488_vanishes : (tab.r3488.full K N tab).Vanishes bad value :=
  r3488_ok.vanishes tab_ready (by decide +kernel)

theorem r3489_vanishes : (tab.r3489.full K N tab).Vanishes bad value :=
  r3489_ok.vanishes tab_ready (by decide +kernel)

theorem r3490_vanishes : (tab.r3490.full K N tab).Vanishes bad value :=
  r3490_ok.vanishes tab_ready (by decide +kernel)

theorem r3491_vanishes : (tab.r3491.full K N tab).Vanishes bad value :=
  r3491_ok.vanishes tab_ready (by decide +kernel)

theorem r3492_vanishes : (tab.r3492.full K N tab).Vanishes bad value :=
  r3492_ok.vanishes tab_ready (by decide +kernel)

theorem r3493_vanishes : (tab.r3493.full K N tab).Vanishes bad value :=
  r3493_ok.vanishes tab_ready (by decide +kernel)

theorem r3494_vanishes : (tab.r3494.full K N tab).Vanishes bad value :=
  r3494_ok.vanishes tab_ready (by decide +kernel)

theorem r3495_vanishes : (tab.r3495.full K N tab).Vanishes bad value :=
  r3495_ok.vanishes tab_ready (by decide +kernel)

theorem r3496_vanishes : (tab.r3496.full K N tab).Vanishes bad value :=
  r3496_ok.vanishes tab_ready (by decide +kernel)

theorem r3497_vanishes : (tab.r3497.full K N tab).Vanishes bad value :=
  r3497_ok.vanishes tab_ready (by decide +kernel)

theorem r3498_vanishes : (tab.r3498.full K N tab).Vanishes bad value :=
  r3498_ok.vanishes tab_ready (by decide +kernel)

theorem r3499_vanishes : (tab.r3499.full K N tab).Vanishes bad value :=
  r3499_ok.vanishes tab_ready (by decide +kernel)

theorem r3500_vanishes : (tab.r3500.full K N tab).Vanishes bad value :=
  r3500_ok.vanishes tab_ready (by decide +kernel)

theorem r3503_vanishes : (tab.r3503.full K N tab).Vanishes bad value :=
  r3503_ok.vanishes tab_ready (by decide +kernel)

theorem r3504_vanishes : (tab.r3504.full K N tab).Vanishes bad value :=
  r3504_ok.vanishes tab_ready (by decide +kernel)

theorem r3505_vanishes : (tab.r3505.full K N tab).Vanishes bad value :=
  r3505_ok.vanishes tab_ready (by decide +kernel)

theorem r3506_vanishes : (tab.r3506.full K N tab).Vanishes bad value :=
  r3506_ok.vanishes tab_ready (by decide +kernel)

theorem r3507_vanishes : (tab.r3507.full K N tab).Vanishes bad value :=
  r3507_ok.vanishes tab_ready (by decide +kernel)

theorem r3508_vanishes : (tab.r3508.full K N tab).Vanishes bad value :=
  r3508_ok.vanishes tab_ready (by decide +kernel)

theorem r3510_vanishes : (tab.r3510.full K N tab).Vanishes bad value :=
  r3510_ok.vanishes tab_ready (by decide +kernel)

theorem r3513_vanishes : (tab.r3513.full K N tab).Vanishes bad value :=
  r3513_ok.vanishes tab_ready (by decide +kernel)

theorem r3516_vanishes : (tab.r3516.full K N tab).Vanishes bad value :=
  r3516_ok.vanishes tab_ready (by decide +kernel)

theorem r3518_vanishes : (tab.r3518.full K N tab).Vanishes bad value :=
  r3518_ok.vanishes tab_ready (by decide +kernel)

theorem r3521_vanishes : (tab.r3521.full K N tab).Vanishes bad value :=
  r3521_ok.vanishes tab_ready (by decide +kernel)

theorem r3522_vanishes : (tab.r3522.full K N tab).Vanishes bad value :=
  r3522_ok.vanishes tab_ready (by decide +kernel)

theorem r3524_vanishes : (tab.r3524.full K N tab).Vanishes bad value :=
  r3524_ok.vanishes tab_ready (by decide +kernel)

theorem r3525_vanishes : (tab.r3525.full K N tab).Vanishes bad value :=
  r3525_ok.vanishes tab_ready (by decide +kernel)

theorem r3526_vanishes : (tab.r3526.full K N tab).Vanishes bad value :=
  r3526_ok.vanishes tab_ready (by decide +kernel)

theorem r3529_vanishes : (tab.r3529.full K N tab).Vanishes bad value :=
  r3529_ok.vanishes tab_ready (by decide +kernel)

theorem r3530_vanishes : (tab.r3530.full K N tab).Vanishes bad value :=
  r3530_ok.vanishes tab_ready (by decide +kernel)

theorem r3532_vanishes : (tab.r3532.full K N tab).Vanishes bad value :=
  r3532_ok.vanishes tab_ready (by decide +kernel)

theorem r3533_vanishes : (tab.r3533.full K N tab).Vanishes bad value :=
  r3533_ok.vanishes tab_ready (by decide +kernel)

theorem r3534_vanishes : (tab.r3534.full K N tab).Vanishes bad value :=
  r3534_ok.vanishes tab_ready (by decide +kernel)

theorem r3535_vanishes : (tab.r3535.full K N tab).Vanishes bad value :=
  r3535_ok.vanishes tab_ready (by decide +kernel)

end QED.FourLoop.LoopB.NumB.System
