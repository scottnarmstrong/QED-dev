/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.System.Ready
public import QED.FourLoop.LoopB.LabelProved
public meta import QED.FourLoop.LoopB.LabelProved
public import QED.FourLoop.LoopD.NumD.System.Rows8
public import QED.FourLoop.LoopD.NumD.System.Rows9

/-!
# The relations of the certificates at `d = 4`, part 5

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopD.NumD.System

system_vanishes tab "
r3257 r3262-3263 r3270 r3275 r3286 r3288 r3291 r3306 r3310 r3317-3319 r3322 r3325-3326 r3340 r3347
r3363-3365 r3370 r3377-3378 r3381-3384 r3429 r3453 r3463 r3466 r3469 r3473 r3476-3478 r3481-3482
r3486 r3490 r3494-3500 r3502 r3504-3508 r3511-3512 r3548 r3585-3586 r3598 r3603 r3606 r3611 r3621
r3634 r3637-3638 r3644-3645 r3647-3649 r3651 r3653-3654 r3656 r3670 r3678 r3680-3682 r3687
r3690-3692 r3705 r3713 r3715-3716 r3718-3719 r3726 r3730 r3732 r3734 r3736 r3738 r3741 r3743 r3747
r3750 r3753-3755 r3760-3761 r3767 r3769 r3775 r3805-3806 r3824 r3830 r3838-3839 r3852 r3856-3857
r3915 r3925-3926 r3928 r3939 r3941 r3947 r3949-3951 r3953 r3956-3957 r3962 r4000 r4004-4005 r4018
r4023 r4028 r4033 r4037 r4040 r4061 r4065 r4074 r4080 r4090-4091 r4093 r4095-4096 r4099 r4102
r4107 r4112 r4114-4115 r4117 r4121-4122 r4125-4126 r4129 r4132 r4142 r4145 r4149 r4159-4162 r4165
r4175-4176 r4178 r4181 r4183-4185 r4203 r4206 r4211 r4215 r4217 r4219 r4233-4235 r4238-4239 r4241
r4246 r4249 r4252-4253 r4256 r4259-4263 r4265-4267 r4271 r4274-4276 r4279-4280 r4286-4287 r4290
r4292 r4294 r4299 r4302 r4312 r4314 r4318 r4321 r4323 r4331 r4334 r4337 r4343 r4346-4347
r4352-4354 r4356 r4358 r4360-4363 r4365 r4367-4368 r4370 r4372 r4378 r4384 r4386 r4397-4398 r4400
r4402 r4405 r4407"

end QED.FourLoop.LoopD.NumD.System
