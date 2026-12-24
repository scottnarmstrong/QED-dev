/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3iRRay

/-!
# (V) for the rays 40 to 79 of f3i

Each theorem checks five rays in the kernel. Written by `plans/f3i/R/genv.py`.
-/

public section

namespace QED.ThreeLoopE.SetEF3i.R

theorem v8 : rays_8.all data.rayV = true := by decide +kernel

theorem v9 : rays_9.all data.rayV = true := by decide +kernel

theorem v10 : rays_10.all data.rayV = true := by decide +kernel

theorem v11 : rays_11.all data.rayV = true := by decide +kernel

theorem v12 : rays_12.all data.rayV = true := by decide +kernel

theorem v13 : rays_13.all data.rayV = true := by decide +kernel

theorem v14 : rays_14.all data.rayV = true := by decide +kernel

theorem v15 : rays_15.all data.rayV = true := by decide +kernel

end QED.ThreeLoopE.SetEF3i.R
