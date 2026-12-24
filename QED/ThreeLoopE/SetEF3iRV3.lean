/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3iRRay

/-!
# (V) for the rays 120 to 159 of f3i

Each theorem checks five rays in the kernel. Written by `plans/f3i/R/genv.py`.
-/

public section

namespace QED.ThreeLoopE.SetEF3i.R

theorem v24 : rays_24.all data.rayV = true := by decide +kernel

theorem v25 : rays_25.all data.rayV = true := by decide +kernel

theorem v26 : rays_26.all data.rayV = true := by decide +kernel

theorem v27 : rays_27.all data.rayV = true := by decide +kernel

theorem v28 : rays_28.all data.rayV = true := by decide +kernel

theorem v29 : rays_29.all data.rayV = true := by decide +kernel

theorem v30 : rays_30.all data.rayV = true := by decide +kernel

theorem v31 : rays_31.all data.rayV = true := by decide +kernel

end QED.ThreeLoopE.SetEF3i.R
