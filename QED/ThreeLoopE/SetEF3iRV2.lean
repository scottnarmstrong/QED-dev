/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3iRRay

/-!
# (V) for the rays 80 to 119 of f3i

Each theorem checks five rays in the kernel. Written by `plans/f3i/R/genv.py`.
-/

public section

namespace QED.ThreeLoopE.SetEF3i.R

theorem v16 : rays_16.all data.rayV = true := by decide +kernel

theorem v17 : rays_17.all data.rayV = true := by decide +kernel

theorem v18 : rays_18.all data.rayV = true := by decide +kernel

theorem v19 : rays_19.all data.rayV = true := by decide +kernel

theorem v20 : rays_20.all data.rayV = true := by decide +kernel

theorem v21 : rays_21.all data.rayV = true := by decide +kernel

theorem v22 : rays_22.all data.rayV = true := by decide +kernel

theorem v23 : rays_23.all data.rayV = true := by decide +kernel

end QED.ThreeLoopE.SetEF3i.R
