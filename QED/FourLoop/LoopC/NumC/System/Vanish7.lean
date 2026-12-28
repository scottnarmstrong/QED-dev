/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System.Ready
public import QED.FourLoop.LoopC.NumC.System.Rows16
public import QED.FourLoop.LoopC.NumC.System.Rows17
public import QED.FourLoop.LoopC.NumC.System.Rows18

/-!
# The relations of the certificates at `d = 4`, part 7

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC.System

variable {bad : Finset ℝ}

theorem r3226_vanishes :
    (tab.r3226.full K N tab).Vanishes bad value :=
  r3226_ok.vanishes tab_ready (by decide +kernel)

theorem r3227_vanishes :
    (tab.r3227.full K N tab).Vanishes bad value :=
  r3227_ok.vanishes tab_ready (by decide +kernel)

theorem r3229_vanishes :
    (tab.r3229.full K N tab).Vanishes bad value :=
  r3229_ok.vanishes tab_ready (by decide +kernel)

theorem r3230_vanishes :
    (tab.r3230.full K N tab).Vanishes bad value :=
  r3230_ok.vanishes tab_ready (by decide +kernel)

theorem r3241_vanishes :
    (tab.r3241.full K N tab).Vanishes bad value :=
  r3241_ok.vanishes tab_ready (by decide +kernel)

theorem r3242_vanishes :
    (tab.r3242.full K N tab).Vanishes bad value :=
  r3242_ok.vanishes tab_ready (by decide +kernel)

theorem r3243_vanishes :
    (tab.r3243.full K N tab).Vanishes bad value :=
  r3243_ok.vanishes tab_ready (by decide +kernel)

theorem r3250_vanishes :
    (tab.r3250.full K N tab).Vanishes bad value :=
  r3250_ok.vanishes tab_ready (by decide +kernel)

theorem r3253_vanishes :
    (tab.r3253.full K N tab).Vanishes bad value :=
  r3253_ok.vanishes tab_ready (by decide +kernel)

theorem r3257_vanishes :
    (tab.r3257.full K N tab).Vanishes bad value :=
  r3257_ok.vanishes tab_ready (by decide +kernel)

theorem r3263_vanishes :
    (tab.r3263.full K N tab).Vanishes bad value :=
  r3263_ok.vanishes tab_ready (by decide +kernel)

theorem r3266_vanishes :
    (tab.r3266.full K N tab).Vanishes bad value :=
  r3266_ok.vanishes tab_ready (by decide +kernel)

theorem r3267_vanishes :
    (tab.r3267.full K N tab).Vanishes bad value :=
  r3267_ok.vanishes tab_ready (by decide +kernel)

theorem r3269_vanishes :
    (tab.r3269.full K N tab).Vanishes bad value :=
  r3269_ok.vanishes tab_ready (by decide +kernel)

theorem r3272_vanishes :
    (tab.r3272.full K N tab).Vanishes bad value :=
  r3272_ok.vanishes tab_ready (by decide +kernel)

theorem r3273_vanishes :
    (tab.r3273.full K N tab).Vanishes bad value :=
  r3273_ok.vanishes tab_ready (by decide +kernel)

theorem r3274_vanishes :
    (tab.r3274.full K N tab).Vanishes bad value :=
  r3274_ok.vanishes tab_ready (by decide +kernel)

theorem r3281_vanishes :
    (tab.r3281.full K N tab).Vanishes bad value :=
  r3281_ok.vanishes tab_ready (by decide +kernel)

theorem r3282_vanishes :
    (tab.r3282.full K N tab).Vanishes bad value :=
  r3282_ok.vanishes tab_ready (by decide +kernel)

theorem r3283_vanishes :
    (tab.r3283.full K N tab).Vanishes bad value :=
  r3283_ok.vanishes tab_ready (by decide +kernel)

theorem r3284_vanishes :
    (tab.r3284.full K N tab).Vanishes bad value :=
  r3284_ok.vanishes tab_ready (by decide +kernel)

theorem r3285_vanishes :
    (tab.r3285.full K N tab).Vanishes bad value :=
  r3285_ok.vanishes tab_ready (by decide +kernel)

theorem r3286_vanishes :
    (tab.r3286.full K N tab).Vanishes bad value :=
  r3286_ok.vanishes tab_ready (by decide +kernel)

theorem r3288_vanishes :
    (tab.r3288.full K N tab).Vanishes bad value :=
  r3288_ok.vanishes tab_ready (by decide +kernel)

theorem r3291_vanishes :
    (tab.r3291.full K N tab).Vanishes bad value :=
  r3291_ok.vanishes tab_ready (by decide +kernel)

theorem r3292_vanishes :
    (tab.r3292.full K N tab).Vanishes bad value :=
  r3292_ok.vanishes tab_ready (by decide +kernel)

theorem r3293_vanishes :
    (tab.r3293.full K N tab).Vanishes bad value :=
  r3293_ok.vanishes tab_ready (by decide +kernel)

theorem r3294_vanishes :
    (tab.r3294.full K N tab).Vanishes bad value :=
  r3294_ok.vanishes tab_ready (by decide +kernel)

theorem r3295_vanishes :
    (tab.r3295.full K N tab).Vanishes bad value :=
  r3295_ok.vanishes tab_ready (by decide +kernel)

theorem r3296_vanishes :
    (tab.r3296.full K N tab).Vanishes bad value :=
  r3296_ok.vanishes tab_ready (by decide +kernel)

theorem r3316_vanishes :
    (tab.r3316.full K N tab).Vanishes bad value :=
  r3316_ok.vanishes tab_ready (by decide +kernel)

theorem r3333_vanishes :
    (tab.r3333.full K N tab).Vanishes bad value :=
  r3333_ok.vanishes tab_ready (by decide +kernel)

theorem r3338_vanishes :
    (tab.r3338.full K N tab).Vanishes bad value :=
  r3338_ok.vanishes tab_ready (by decide +kernel)

theorem r3339_vanishes :
    (tab.r3339.full K N tab).Vanishes bad value :=
  r3339_ok.vanishes tab_ready (by decide +kernel)

theorem r3347_vanishes :
    (tab.r3347.full K N tab).Vanishes bad value :=
  r3347_ok.vanishes tab_ready (by decide +kernel)

theorem r3348_vanishes :
    (tab.r3348.full K N tab).Vanishes bad value :=
  r3348_ok.vanishes tab_ready (by decide +kernel)

theorem r3349_vanishes :
    (tab.r3349.full K N tab).Vanishes bad value :=
  r3349_ok.vanishes tab_ready (by decide +kernel)

theorem r3364_vanishes :
    (tab.r3364.full K N tab).Vanishes bad value :=
  r3364_ok.vanishes tab_ready (by decide +kernel)

theorem r3365_vanishes :
    (tab.r3365.full K N tab).Vanishes bad value :=
  r3365_ok.vanishes tab_ready (by decide +kernel)

theorem r3366_vanishes :
    (tab.r3366.full K N tab).Vanishes bad value :=
  r3366_ok.vanishes tab_ready (by decide +kernel)

theorem r3368_vanishes :
    (tab.r3368.full K N tab).Vanishes bad value :=
  r3368_ok.vanishes tab_ready (by decide +kernel)

theorem r3370_vanishes :
    (tab.r3370.full K N tab).Vanishes bad value :=
  r3370_ok.vanishes tab_ready (by decide +kernel)

theorem r3371_vanishes :
    (tab.r3371.full K N tab).Vanishes bad value :=
  r3371_ok.vanishes tab_ready (by decide +kernel)

theorem r3372_vanishes :
    (tab.r3372.full K N tab).Vanishes bad value :=
  r3372_ok.vanishes tab_ready (by decide +kernel)

theorem r3373_vanishes :
    (tab.r3373.full K N tab).Vanishes bad value :=
  r3373_ok.vanishes tab_ready (by decide +kernel)

theorem r3374_vanishes :
    (tab.r3374.full K N tab).Vanishes bad value :=
  r3374_ok.vanishes tab_ready (by decide +kernel)

theorem r3377_vanishes :
    (tab.r3377.full K N tab).Vanishes bad value :=
  r3377_ok.vanishes tab_ready (by decide +kernel)

theorem r3378_vanishes :
    (tab.r3378.full K N tab).Vanishes bad value :=
  r3378_ok.vanishes tab_ready (by decide +kernel)

theorem r3379_vanishes :
    (tab.r3379.full K N tab).Vanishes bad value :=
  r3379_ok.vanishes tab_ready (by decide +kernel)

theorem r3380_vanishes :
    (tab.r3380.full K N tab).Vanishes bad value :=
  r3380_ok.vanishes tab_ready (by decide +kernel)

theorem r3381_vanishes :
    (tab.r3381.full K N tab).Vanishes bad value :=
  r3381_ok.vanishes tab_ready (by decide +kernel)

theorem r3383_vanishes :
    (tab.r3383.full K N tab).Vanishes bad value :=
  r3383_ok.vanishes tab_ready (by decide +kernel)

theorem r3390_vanishes :
    (tab.r3390.full K N tab).Vanishes bad value :=
  r3390_ok.vanishes tab_ready (by decide +kernel)

theorem r3391_vanishes :
    (tab.r3391.full K N tab).Vanishes bad value :=
  r3391_ok.vanishes tab_ready (by decide +kernel)

theorem r3392_vanishes :
    (tab.r3392.full K N tab).Vanishes bad value :=
  r3392_ok.vanishes tab_ready (by decide +kernel)

theorem r3393_vanishes :
    (tab.r3393.full K N tab).Vanishes bad value :=
  r3393_ok.vanishes tab_ready (by decide +kernel)

theorem r3394_vanishes :
    (tab.r3394.full K N tab).Vanishes bad value :=
  r3394_ok.vanishes tab_ready (by decide +kernel)

theorem r3395_vanishes :
    (tab.r3395.full K N tab).Vanishes bad value :=
  r3395_ok.vanishes tab_ready (by decide +kernel)

theorem r3396_vanishes :
    (tab.r3396.full K N tab).Vanishes bad value :=
  r3396_ok.vanishes tab_ready (by decide +kernel)

theorem r3397_vanishes :
    (tab.r3397.full K N tab).Vanishes bad value :=
  r3397_ok.vanishes tab_ready (by decide +kernel)

theorem r3398_vanishes :
    (tab.r3398.full K N tab).Vanishes bad value :=
  r3398_ok.vanishes tab_ready (by decide +kernel)

theorem r3399_vanishes :
    (tab.r3399.full K N tab).Vanishes bad value :=
  r3399_ok.vanishes tab_ready (by decide +kernel)

theorem r3400_vanishes :
    (tab.r3400.full K N tab).Vanishes bad value :=
  r3400_ok.vanishes tab_ready (by decide +kernel)

theorem r3425_vanishes :
    (tab.r3425.full K N tab).Vanishes bad value :=
  r3425_ok.vanishes tab_ready (by decide +kernel)

theorem r3433_vanishes :
    (tab.r3433.full K N tab).Vanishes bad value :=
  r3433_ok.vanishes tab_ready (by decide +kernel)

theorem r3441_vanishes :
    (tab.r3441.full K N tab).Vanishes bad value :=
  r3441_ok.vanishes tab_ready (by decide +kernel)

theorem r3442_vanishes :
    (tab.r3442.full K N tab).Vanishes bad value :=
  r3442_ok.vanishes tab_ready (by decide +kernel)

theorem r3444_vanishes :
    (tab.r3444.full K N tab).Vanishes bad value :=
  r3444_ok.vanishes tab_ready (by decide +kernel)

theorem r3445_vanishes :
    (tab.r3445.full K N tab).Vanishes bad value :=
  r3445_ok.vanishes tab_ready (by decide +kernel)

theorem r3446_vanishes :
    (tab.r3446.full K N tab).Vanishes bad value :=
  r3446_ok.vanishes tab_ready (by decide +kernel)

theorem r3447_vanishes :
    (tab.r3447.full K N tab).Vanishes bad value :=
  r3447_ok.vanishes tab_ready (by decide +kernel)

theorem r3448_vanishes :
    (tab.r3448.full K N tab).Vanishes bad value :=
  r3448_ok.vanishes tab_ready (by decide +kernel)

theorem r3449_vanishes :
    (tab.r3449.full K N tab).Vanishes bad value :=
  r3449_ok.vanishes tab_ready (by decide +kernel)

theorem r3450_vanishes :
    (tab.r3450.full K N tab).Vanishes bad value :=
  r3450_ok.vanishes tab_ready (by decide +kernel)

theorem r3451_vanishes :
    (tab.r3451.full K N tab).Vanishes bad value :=
  r3451_ok.vanishes tab_ready (by decide +kernel)

theorem r3452_vanishes :
    (tab.r3452.full K N tab).Vanishes bad value :=
  r3452_ok.vanishes tab_ready (by decide +kernel)

theorem r3455_vanishes :
    (tab.r3455.full K N tab).Vanishes bad value :=
  r3455_ok.vanishes tab_ready (by decide +kernel)

theorem r3465_vanishes :
    (tab.r3465.full K N tab).Vanishes bad value :=
  r3465_ok.vanishes tab_ready (by decide +kernel)

theorem r3467_vanishes :
    (tab.r3467.full K N tab).Vanishes bad value :=
  r3467_ok.vanishes tab_ready (by decide +kernel)

theorem r3468_vanishes :
    (tab.r3468.full K N tab).Vanishes bad value :=
  r3468_ok.vanishes tab_ready (by decide +kernel)

theorem r3469_vanishes :
    (tab.r3469.full K N tab).Vanishes bad value :=
  r3469_ok.vanishes tab_ready (by decide +kernel)

theorem r3470_vanishes :
    (tab.r3470.full K N tab).Vanishes bad value :=
  r3470_ok.vanishes tab_ready (by decide +kernel)

theorem r3471_vanishes :
    (tab.r3471.full K N tab).Vanishes bad value :=
  r3471_ok.vanishes tab_ready (by decide +kernel)

theorem r3472_vanishes :
    (tab.r3472.full K N tab).Vanishes bad value :=
  r3472_ok.vanishes tab_ready (by decide +kernel)

theorem r3474_vanishes :
    (tab.r3474.full K N tab).Vanishes bad value :=
  r3474_ok.vanishes tab_ready (by decide +kernel)

theorem r3475_vanishes :
    (tab.r3475.full K N tab).Vanishes bad value :=
  r3475_ok.vanishes tab_ready (by decide +kernel)

theorem r3476_vanishes :
    (tab.r3476.full K N tab).Vanishes bad value :=
  r3476_ok.vanishes tab_ready (by decide +kernel)

theorem r3477_vanishes :
    (tab.r3477.full K N tab).Vanishes bad value :=
  r3477_ok.vanishes tab_ready (by decide +kernel)

theorem r3478_vanishes :
    (tab.r3478.full K N tab).Vanishes bad value :=
  r3478_ok.vanishes tab_ready (by decide +kernel)

theorem r3479_vanishes :
    (tab.r3479.full K N tab).Vanishes bad value :=
  r3479_ok.vanishes tab_ready (by decide +kernel)

theorem r3492_vanishes :
    (tab.r3492.full K N tab).Vanishes bad value :=
  r3492_ok.vanishes tab_ready (by decide +kernel)

theorem r3494_vanishes :
    (tab.r3494.full K N tab).Vanishes bad value :=
  r3494_ok.vanishes tab_ready (by decide +kernel)

theorem r3495_vanishes :
    (tab.r3495.full K N tab).Vanishes bad value :=
  r3495_ok.vanishes tab_ready (by decide +kernel)

theorem r3496_vanishes :
    (tab.r3496.full K N tab).Vanishes bad value :=
  r3496_ok.vanishes tab_ready (by decide +kernel)

theorem r3497_vanishes :
    (tab.r3497.full K N tab).Vanishes bad value :=
  r3497_ok.vanishes tab_ready (by decide +kernel)

theorem r3498_vanishes :
    (tab.r3498.full K N tab).Vanishes bad value :=
  r3498_ok.vanishes tab_ready (by decide +kernel)

theorem r3499_vanishes :
    (tab.r3499.full K N tab).Vanishes bad value :=
  r3499_ok.vanishes tab_ready (by decide +kernel)

theorem r3500_vanishes :
    (tab.r3500.full K N tab).Vanishes bad value :=
  r3500_ok.vanishes tab_ready (by decide +kernel)

theorem r3502_vanishes :
    (tab.r3502.full K N tab).Vanishes bad value :=
  r3502_ok.vanishes tab_ready (by decide +kernel)

theorem r3504_vanishes :
    (tab.r3504.full K N tab).Vanishes bad value :=
  r3504_ok.vanishes tab_ready (by decide +kernel)

theorem r3513_vanishes :
    (tab.r3513.full K N tab).Vanishes bad value :=
  r3513_ok.vanishes tab_ready (by decide +kernel)

theorem r3514_vanishes :
    (tab.r3514.full K N tab).Vanishes bad value :=
  r3514_ok.vanishes tab_ready (by decide +kernel)

theorem r3516_vanishes :
    (tab.r3516.full K N tab).Vanishes bad value :=
  r3516_ok.vanishes tab_ready (by decide +kernel)

theorem r3517_vanishes :
    (tab.r3517.full K N tab).Vanishes bad value :=
  r3517_ok.vanishes tab_ready (by decide +kernel)

theorem r3518_vanishes :
    (tab.r3518.full K N tab).Vanishes bad value :=
  r3518_ok.vanishes tab_ready (by decide +kernel)

theorem r3519_vanishes :
    (tab.r3519.full K N tab).Vanishes bad value :=
  r3519_ok.vanishes tab_ready (by decide +kernel)

theorem r3520_vanishes :
    (tab.r3520.full K N tab).Vanishes bad value :=
  r3520_ok.vanishes tab_ready (by decide +kernel)

theorem r3521_vanishes :
    (tab.r3521.full K N tab).Vanishes bad value :=
  r3521_ok.vanishes tab_ready (by decide +kernel)

theorem r3523_vanishes :
    (tab.r3523.full K N tab).Vanishes bad value :=
  r3523_ok.vanishes tab_ready (by decide +kernel)

theorem r3524_vanishes :
    (tab.r3524.full K N tab).Vanishes bad value :=
  r3524_ok.vanishes tab_ready (by decide +kernel)

theorem r3525_vanishes :
    (tab.r3525.full K N tab).Vanishes bad value :=
  r3525_ok.vanishes tab_ready (by decide +kernel)

theorem r3528_vanishes :
    (tab.r3528.full K N tab).Vanishes bad value :=
  r3528_ok.vanishes tab_ready (by decide +kernel)

theorem r3529_vanishes :
    (tab.r3529.full K N tab).Vanishes bad value :=
  r3529_ok.vanishes tab_ready (by decide +kernel)

theorem r3530_vanishes :
    (tab.r3530.full K N tab).Vanishes bad value :=
  r3530_ok.vanishes tab_ready (by decide +kernel)

theorem r3531_vanishes :
    (tab.r3531.full K N tab).Vanishes bad value :=
  r3531_ok.vanishes tab_ready (by decide +kernel)

theorem r3532_vanishes :
    (tab.r3532.full K N tab).Vanishes bad value :=
  r3532_ok.vanishes tab_ready (by decide +kernel)

theorem r3533_vanishes :
    (tab.r3533.full K N tab).Vanishes bad value :=
  r3533_ok.vanishes tab_ready (by decide +kernel)

theorem r3534_vanishes :
    (tab.r3534.full K N tab).Vanishes bad value :=
  r3534_ok.vanishes tab_ready (by decide +kernel)

theorem r3535_vanishes :
    (tab.r3535.full K N tab).Vanishes bad value :=
  r3535_ok.vanishes tab_ready (by decide +kernel)

theorem r3536_vanishes :
    (tab.r3536.full K N tab).Vanishes bad value :=
  r3536_ok.vanishes tab_ready (by decide +kernel)

theorem r3538_vanishes :
    (tab.r3538.full K N tab).Vanishes bad value :=
  r3538_ok.vanishes tab_ready (by decide +kernel)

theorem r3539_vanishes :
    (tab.r3539.full K N tab).Vanishes bad value :=
  r3539_ok.vanishes tab_ready (by decide +kernel)

theorem r3540_vanishes :
    (tab.r3540.full K N tab).Vanishes bad value :=
  r3540_ok.vanishes tab_ready (by decide +kernel)

theorem r3543_vanishes :
    (tab.r3543.full K N tab).Vanishes bad value :=
  r3543_ok.vanishes tab_ready (by decide +kernel)

theorem r3544_vanishes :
    (tab.r3544.full K N tab).Vanishes bad value :=
  r3544_ok.vanishes tab_ready (by decide +kernel)

theorem r3545_vanishes :
    (tab.r3545.full K N tab).Vanishes bad value :=
  r3545_ok.vanishes tab_ready (by decide +kernel)

theorem r3571_vanishes :
    (tab.r3571.full K N tab).Vanishes bad value :=
  r3571_ok.vanishes tab_ready (by decide +kernel)

theorem r3573_vanishes :
    (tab.r3573.full K N tab).Vanishes bad value :=
  r3573_ok.vanishes tab_ready (by decide +kernel)

theorem r3574_vanishes :
    (tab.r3574.full K N tab).Vanishes bad value :=
  r3574_ok.vanishes tab_ready (by decide +kernel)

theorem r3575_vanishes :
    (tab.r3575.full K N tab).Vanishes bad value :=
  r3575_ok.vanishes tab_ready (by decide +kernel)

theorem r3576_vanishes :
    (tab.r3576.full K N tab).Vanishes bad value :=
  r3576_ok.vanishes tab_ready (by decide +kernel)

theorem r3580_vanishes :
    (tab.r3580.full K N tab).Vanishes bad value :=
  r3580_ok.vanishes tab_ready (by decide +kernel)

theorem r3583_vanishes :
    (tab.r3583.full K N tab).Vanishes bad value :=
  r3583_ok.vanishes tab_ready (by decide +kernel)

theorem r3584_vanishes :
    (tab.r3584.full K N tab).Vanishes bad value :=
  r3584_ok.vanishes tab_ready (by decide +kernel)

theorem r3585_vanishes :
    (tab.r3585.full K N tab).Vanishes bad value :=
  r3585_ok.vanishes tab_ready (by decide +kernel)

theorem r3586_vanishes :
    (tab.r3586.full K N tab).Vanishes bad value :=
  r3586_ok.vanishes tab_ready (by decide +kernel)

theorem r3587_vanishes :
    (tab.r3587.full K N tab).Vanishes bad value :=
  r3587_ok.vanishes tab_ready (by decide +kernel)

theorem r3589_vanishes :
    (tab.r3589.full K N tab).Vanishes bad value :=
  r3589_ok.vanishes tab_ready (by decide +kernel)

theorem r3590_vanishes :
    (tab.r3590.full K N tab).Vanishes bad value :=
  r3590_ok.vanishes tab_ready (by decide +kernel)

theorem r3595_vanishes :
    (tab.r3595.full K N tab).Vanishes bad value :=
  r3595_ok.vanishes tab_ready (by decide +kernel)

theorem r3596_vanishes :
    (tab.r3596.full K N tab).Vanishes bad value :=
  r3596_ok.vanishes tab_ready (by decide +kernel)

theorem r3597_vanishes :
    (tab.r3597.full K N tab).Vanishes bad value :=
  r3597_ok.vanishes tab_ready (by decide +kernel)

theorem r3598_vanishes :
    (tab.r3598.full K N tab).Vanishes bad value :=
  r3598_ok.vanishes tab_ready (by decide +kernel)

theorem r3599_vanishes :
    (tab.r3599.full K N tab).Vanishes bad value :=
  r3599_ok.vanishes tab_ready (by decide +kernel)

theorem r3600_vanishes :
    (tab.r3600.full K N tab).Vanishes bad value :=
  r3600_ok.vanishes tab_ready (by decide +kernel)

theorem r3601_vanishes :
    (tab.r3601.full K N tab).Vanishes bad value :=
  r3601_ok.vanishes tab_ready (by decide +kernel)

theorem r3602_vanishes :
    (tab.r3602.full K N tab).Vanishes bad value :=
  r3602_ok.vanishes tab_ready (by decide +kernel)

theorem r3603_vanishes :
    (tab.r3603.full K N tab).Vanishes bad value :=
  r3603_ok.vanishes tab_ready (by decide +kernel)

theorem r3605_vanishes :
    (tab.r3605.full K N tab).Vanishes bad value :=
  r3605_ok.vanishes tab_ready (by decide +kernel)

theorem r3608_vanishes :
    (tab.r3608.full K N tab).Vanishes bad value :=
  r3608_ok.vanishes tab_ready (by decide +kernel)

theorem r3609_vanishes :
    (tab.r3609.full K N tab).Vanishes bad value :=
  r3609_ok.vanishes tab_ready (by decide +kernel)

theorem r3610_vanishes :
    (tab.r3610.full K N tab).Vanishes bad value :=
  r3610_ok.vanishes tab_ready (by decide +kernel)

theorem r3612_vanishes :
    (tab.r3612.full K N tab).Vanishes bad value :=
  r3612_ok.vanishes tab_ready (by decide +kernel)

theorem r3620_vanishes :
    (tab.r3620.full K N tab).Vanishes bad value :=
  r3620_ok.vanishes tab_ready (by decide +kernel)

theorem r3621_vanishes :
    (tab.r3621.full K N tab).Vanishes bad value :=
  r3621_ok.vanishes tab_ready (by decide +kernel)

theorem r3624_vanishes :
    (tab.r3624.full K N tab).Vanishes bad value :=
  r3624_ok.vanishes tab_ready (by decide +kernel)

theorem r3661_vanishes :
    (tab.r3661.full K N tab).Vanishes bad value :=
  r3661_ok.vanishes tab_ready (by decide +kernel)

theorem r3662_vanishes :
    (tab.r3662.full K N tab).Vanishes bad value :=
  r3662_ok.vanishes tab_ready (by decide +kernel)

theorem r3663_vanishes :
    (tab.r3663.full K N tab).Vanishes bad value :=
  r3663_ok.vanishes tab_ready (by decide +kernel)

theorem r3665_vanishes :
    (tab.r3665.full K N tab).Vanishes bad value :=
  r3665_ok.vanishes tab_ready (by decide +kernel)

theorem r3666_vanishes :
    (tab.r3666.full K N tab).Vanishes bad value :=
  r3666_ok.vanishes tab_ready (by decide +kernel)

theorem r3684_vanishes :
    (tab.r3684.full K N tab).Vanishes bad value :=
  r3684_ok.vanishes tab_ready (by decide +kernel)

theorem r3686_vanishes :
    (tab.r3686.full K N tab).Vanishes bad value :=
  r3686_ok.vanishes tab_ready (by decide +kernel)

theorem r3715_vanishes :
    (tab.r3715.full K N tab).Vanishes bad value :=
  r3715_ok.vanishes tab_ready (by decide +kernel)

theorem r3716_vanishes :
    (tab.r3716.full K N tab).Vanishes bad value :=
  r3716_ok.vanishes tab_ready (by decide +kernel)

theorem r3718_vanishes :
    (tab.r3718.full K N tab).Vanishes bad value :=
  r3718_ok.vanishes tab_ready (by decide +kernel)

theorem r3720_vanishes :
    (tab.r3720.full K N tab).Vanishes bad value :=
  r3720_ok.vanishes tab_ready (by decide +kernel)

theorem r3721_vanishes :
    (tab.r3721.full K N tab).Vanishes bad value :=
  r3721_ok.vanishes tab_ready (by decide +kernel)

theorem r3722_vanishes :
    (tab.r3722.full K N tab).Vanishes bad value :=
  r3722_ok.vanishes tab_ready (by decide +kernel)

theorem r3726_vanishes :
    (tab.r3726.full K N tab).Vanishes bad value :=
  r3726_ok.vanishes tab_ready (by decide +kernel)

theorem r3727_vanishes :
    (tab.r3727.full K N tab).Vanishes bad value :=
  r3727_ok.vanishes tab_ready (by decide +kernel)

theorem r3728_vanishes :
    (tab.r3728.full K N tab).Vanishes bad value :=
  r3728_ok.vanishes tab_ready (by decide +kernel)

theorem r3729_vanishes :
    (tab.r3729.full K N tab).Vanishes bad value :=
  r3729_ok.vanishes tab_ready (by decide +kernel)

theorem r3730_vanishes :
    (tab.r3730.full K N tab).Vanishes bad value :=
  r3730_ok.vanishes tab_ready (by decide +kernel)

theorem r3731_vanishes :
    (tab.r3731.full K N tab).Vanishes bad value :=
  r3731_ok.vanishes tab_ready (by decide +kernel)

theorem r3732_vanishes :
    (tab.r3732.full K N tab).Vanishes bad value :=
  r3732_ok.vanishes tab_ready (by decide +kernel)

theorem r3754_vanishes :
    (tab.r3754.full K N tab).Vanishes bad value :=
  r3754_ok.vanishes tab_ready (by decide +kernel)

theorem r3755_vanishes :
    (tab.r3755.full K N tab).Vanishes bad value :=
  r3755_ok.vanishes tab_ready (by decide +kernel)

theorem r3768_vanishes :
    (tab.r3768.full K N tab).Vanishes bad value :=
  r3768_ok.vanishes tab_ready (by decide +kernel)

theorem r3772_vanishes :
    (tab.r3772.full K N tab).Vanishes bad value :=
  r3772_ok.vanishes tab_ready (by decide +kernel)

theorem r3776_vanishes :
    (tab.r3776.full K N tab).Vanishes bad value :=
  r3776_ok.vanishes tab_ready (by decide +kernel)

theorem r3777_vanishes :
    (tab.r3777.full K N tab).Vanishes bad value :=
  r3777_ok.vanishes tab_ready (by decide +kernel)

theorem r3786_vanishes :
    (tab.r3786.full K N tab).Vanishes bad value :=
  r3786_ok.vanishes tab_ready (by decide +kernel)

theorem r3787_vanishes :
    (tab.r3787.full K N tab).Vanishes bad value :=
  r3787_ok.vanishes tab_ready (by decide +kernel)

theorem r3791_vanishes :
    (tab.r3791.full K N tab).Vanishes bad value :=
  r3791_ok.vanishes tab_ready (by decide +kernel)

theorem r3842_vanishes :
    (tab.r3842.full K N tab).Vanishes bad value :=
  r3842_ok.vanishes tab_ready (by decide +kernel)

theorem r3855_vanishes :
    (tab.r3855.full K N tab).Vanishes bad value :=
  r3855_ok.vanishes tab_ready (by decide +kernel)

theorem r3856_vanishes :
    (tab.r3856.full K N tab).Vanishes bad value :=
  r3856_ok.vanishes tab_ready (by decide +kernel)

theorem r3858_vanishes :
    (tab.r3858.full K N tab).Vanishes bad value :=
  r3858_ok.vanishes tab_ready (by decide +kernel)

theorem r3859_vanishes :
    (tab.r3859.full K N tab).Vanishes bad value :=
  r3859_ok.vanishes tab_ready (by decide +kernel)

theorem r3860_vanishes :
    (tab.r3860.full K N tab).Vanishes bad value :=
  r3860_ok.vanishes tab_ready (by decide +kernel)

theorem r3861_vanishes :
    (tab.r3861.full K N tab).Vanishes bad value :=
  r3861_ok.vanishes tab_ready (by decide +kernel)

theorem r3878_vanishes :
    (tab.r3878.full K N tab).Vanishes bad value :=
  r3878_ok.vanishes tab_ready (by decide +kernel)

theorem r3879_vanishes :
    (tab.r3879.full K N tab).Vanishes bad value :=
  r3879_ok.vanishes tab_ready (by decide +kernel)

theorem r3880_vanishes :
    (tab.r3880.full K N tab).Vanishes bad value :=
  r3880_ok.vanishes tab_ready (by decide +kernel)

theorem r3881_vanishes :
    (tab.r3881.full K N tab).Vanishes bad value :=
  r3881_ok.vanishes tab_ready (by decide +kernel)

theorem r3882_vanishes :
    (tab.r3882.full K N tab).Vanishes bad value :=
  r3882_ok.vanishes tab_ready (by decide +kernel)

theorem r3883_vanishes :
    (tab.r3883.full K N tab).Vanishes bad value :=
  r3883_ok.vanishes tab_ready (by decide +kernel)

theorem r3884_vanishes :
    (tab.r3884.full K N tab).Vanishes bad value :=
  r3884_ok.vanishes tab_ready (by decide +kernel)

theorem r3885_vanishes :
    (tab.r3885.full K N tab).Vanishes bad value :=
  r3885_ok.vanishes tab_ready (by decide +kernel)

theorem r3886_vanishes :
    (tab.r3886.full K N tab).Vanishes bad value :=
  r3886_ok.vanishes tab_ready (by decide +kernel)

theorem r3887_vanishes :
    (tab.r3887.full K N tab).Vanishes bad value :=
  r3887_ok.vanishes tab_ready (by decide +kernel)

theorem r3888_vanishes :
    (tab.r3888.full K N tab).Vanishes bad value :=
  r3888_ok.vanishes tab_ready (by decide +kernel)

theorem r3889_vanishes :
    (tab.r3889.full K N tab).Vanishes bad value :=
  r3889_ok.vanishes tab_ready (by decide +kernel)

theorem r3890_vanishes :
    (tab.r3890.full K N tab).Vanishes bad value :=
  r3890_ok.vanishes tab_ready (by decide +kernel)

theorem r3893_vanishes :
    (tab.r3893.full K N tab).Vanishes bad value :=
  r3893_ok.vanishes tab_ready (by decide +kernel)

theorem r3894_vanishes :
    (tab.r3894.full K N tab).Vanishes bad value :=
  r3894_ok.vanishes tab_ready (by decide +kernel)

theorem r3895_vanishes :
    (tab.r3895.full K N tab).Vanishes bad value :=
  r3895_ok.vanishes tab_ready (by decide +kernel)

theorem r3896_vanishes :
    (tab.r3896.full K N tab).Vanishes bad value :=
  r3896_ok.vanishes tab_ready (by decide +kernel)

theorem r3897_vanishes :
    (tab.r3897.full K N tab).Vanishes bad value :=
  r3897_ok.vanishes tab_ready (by decide +kernel)

theorem r3898_vanishes :
    (tab.r3898.full K N tab).Vanishes bad value :=
  r3898_ok.vanishes tab_ready (by decide +kernel)

theorem r3900_vanishes :
    (tab.r3900.full K N tab).Vanishes bad value :=
  r3900_ok.vanishes tab_ready (by decide +kernel)

theorem r3901_vanishes :
    (tab.r3901.full K N tab).Vanishes bad value :=
  r3901_ok.vanishes tab_ready (by decide +kernel)

theorem r3902_vanishes :
    (tab.r3902.full K N tab).Vanishes bad value :=
  r3902_ok.vanishes tab_ready (by decide +kernel)

theorem r3903_vanishes :
    (tab.r3903.full K N tab).Vanishes bad value :=
  r3903_ok.vanishes tab_ready (by decide +kernel)

theorem r3904_vanishes :
    (tab.r3904.full K N tab).Vanishes bad value :=
  r3904_ok.vanishes tab_ready (by decide +kernel)

theorem r3906_vanishes :
    (tab.r3906.full K N tab).Vanishes bad value :=
  r3906_ok.vanishes tab_ready (by decide +kernel)

theorem r3909_vanishes :
    (tab.r3909.full K N tab).Vanishes bad value :=
  r3909_ok.vanishes tab_ready (by decide +kernel)

theorem r3910_vanishes :
    (tab.r3910.full K N tab).Vanishes bad value :=
  r3910_ok.vanishes tab_ready (by decide +kernel)

theorem r3933_vanishes :
    (tab.r3933.full K N tab).Vanishes bad value :=
  r3933_ok.vanishes tab_ready (by decide +kernel)

theorem r3934_vanishes :
    (tab.r3934.full K N tab).Vanishes bad value :=
  r3934_ok.vanishes tab_ready (by decide +kernel)

theorem r3942_vanishes :
    (tab.r3942.full K N tab).Vanishes bad value :=
  r3942_ok.vanishes tab_ready (by decide +kernel)

theorem r3943_vanishes :
    (tab.r3943.full K N tab).Vanishes bad value :=
  r3943_ok.vanishes tab_ready (by decide +kernel)

theorem r3944_vanishes :
    (tab.r3944.full K N tab).Vanishes bad value :=
  r3944_ok.vanishes tab_ready (by decide +kernel)

theorem r3945_vanishes :
    (tab.r3945.full K N tab).Vanishes bad value :=
  r3945_ok.vanishes tab_ready (by decide +kernel)

theorem r3946_vanishes :
    (tab.r3946.full K N tab).Vanishes bad value :=
  r3946_ok.vanishes tab_ready (by decide +kernel)

theorem r3947_vanishes :
    (tab.r3947.full K N tab).Vanishes bad value :=
  r3947_ok.vanishes tab_ready (by decide +kernel)

theorem r3948_vanishes :
    (tab.r3948.full K N tab).Vanishes bad value :=
  r3948_ok.vanishes tab_ready (by decide +kernel)

theorem r3949_vanishes :
    (tab.r3949.full K N tab).Vanishes bad value :=
  r3949_ok.vanishes tab_ready (by decide +kernel)

theorem r3950_vanishes :
    (tab.r3950.full K N tab).Vanishes bad value :=
  r3950_ok.vanishes tab_ready (by decide +kernel)

theorem r3951_vanishes :
    (tab.r3951.full K N tab).Vanishes bad value :=
  r3951_ok.vanishes tab_ready (by decide +kernel)

theorem r3952_vanishes :
    (tab.r3952.full K N tab).Vanishes bad value :=
  r3952_ok.vanishes tab_ready (by decide +kernel)

theorem r3953_vanishes :
    (tab.r3953.full K N tab).Vanishes bad value :=
  r3953_ok.vanishes tab_ready (by decide +kernel)

theorem r3954_vanishes :
    (tab.r3954.full K N tab).Vanishes bad value :=
  r3954_ok.vanishes tab_ready (by decide +kernel)

theorem r3955_vanishes :
    (tab.r3955.full K N tab).Vanishes bad value :=
  r3955_ok.vanishes tab_ready (by decide +kernel)

theorem r3957_vanishes :
    (tab.r3957.full K N tab).Vanishes bad value :=
  r3957_ok.vanishes tab_ready (by decide +kernel)

theorem r3959_vanishes :
    (tab.r3959.full K N tab).Vanishes bad value :=
  r3959_ok.vanishes tab_ready (by decide +kernel)

theorem r3960_vanishes :
    (tab.r3960.full K N tab).Vanishes bad value :=
  r3960_ok.vanishes tab_ready (by decide +kernel)

theorem r3961_vanishes :
    (tab.r3961.full K N tab).Vanishes bad value :=
  r3961_ok.vanishes tab_ready (by decide +kernel)

theorem r3962_vanishes :
    (tab.r3962.full K N tab).Vanishes bad value :=
  r3962_ok.vanishes tab_ready (by decide +kernel)

theorem r3963_vanishes :
    (tab.r3963.full K N tab).Vanishes bad value :=
  r3963_ok.vanishes tab_ready (by decide +kernel)

theorem r3964_vanishes :
    (tab.r3964.full K N tab).Vanishes bad value :=
  r3964_ok.vanishes tab_ready (by decide +kernel)

theorem r3965_vanishes :
    (tab.r3965.full K N tab).Vanishes bad value :=
  r3965_ok.vanishes tab_ready (by decide +kernel)

theorem r3967_vanishes :
    (tab.r3967.full K N tab).Vanishes bad value :=
  r3967_ok.vanishes tab_ready (by decide +kernel)

theorem r3968_vanishes :
    (tab.r3968.full K N tab).Vanishes bad value :=
  r3968_ok.vanishes tab_ready (by decide +kernel)

theorem r3969_vanishes :
    (tab.r3969.full K N tab).Vanishes bad value :=
  r3969_ok.vanishes tab_ready (by decide +kernel)

theorem r3970_vanishes :
    (tab.r3970.full K N tab).Vanishes bad value :=
  r3970_ok.vanishes tab_ready (by decide +kernel)

theorem r3971_vanishes :
    (tab.r3971.full K N tab).Vanishes bad value :=
  r3971_ok.vanishes tab_ready (by decide +kernel)

theorem r3972_vanishes :
    (tab.r3972.full K N tab).Vanishes bad value :=
  r3972_ok.vanishes tab_ready (by decide +kernel)

theorem r3973_vanishes :
    (tab.r3973.full K N tab).Vanishes bad value :=
  r3973_ok.vanishes tab_ready (by decide +kernel)

end QED.FourLoop.LoopC.NumC.System
