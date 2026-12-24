/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3iRRay

/-!
# (V) for the rays 0 to 39 of f3i

Each theorem checks five rays in the kernel. Written by `plans/f3i/R/genv.py`.
-/

public section

namespace QED.ThreeLoopE.SetEF3i.R

theorem v0 : rays_0.all data.rayV = true := by decide +kernel

theorem v1 : rays_1.all data.rayV = true := by decide +kernel

theorem v2 : rays_2.all data.rayV = true := by decide +kernel

theorem v3 : rays_3.all data.rayV = true := by decide +kernel

theorem v4 : rays_4.all data.rayV = true := by decide +kernel

theorem v5 : rays_5.all data.rayV = true := by decide +kernel

theorem v6 : rays_6.all data.rayV = true := by decide +kernel

theorem v7 : rays_7.all data.rayV = true := by decide +kernel

end QED.ThreeLoopE.SetEF3i.R
