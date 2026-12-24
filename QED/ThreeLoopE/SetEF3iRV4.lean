/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3iRRay

/-!
# (V) for the rays 160 to 199 of f3i

Each theorem checks five rays in the kernel. Written by `plans/f3i/R/genv.py`.
-/

public section

namespace QED.ThreeLoopE.SetEF3i.R

theorem v32 : rays_32.all data.rayV = true := by decide +kernel

theorem v33 : rays_33.all data.rayV = true := by decide +kernel

theorem v34 : rays_34.all data.rayV = true := by decide +kernel

theorem v35 : rays_35.all data.rayV = true := by decide +kernel

theorem v36 : rays_36.all data.rayV = true := by decide +kernel

theorem v37 : rays_37.all data.rayV = true := by decide +kernel

theorem v38 : rays_38.all data.rayV = true := by decide +kernel

theorem v39 : rays_39.all data.rayV = true := by decide +kernel

end QED.ThreeLoopE.SetEF3i.R
