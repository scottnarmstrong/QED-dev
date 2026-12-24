/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3iRRay

/-!
# (V) for the rays 200 to 239 of f3i

Each theorem checks five rays in the kernel. Written by `plans/f3i/R/genv.py`.
-/

public section

namespace QED.ThreeLoopE.SetEF3i.R

theorem v40 : rays_40.all data.rayV = true := by decide +kernel

theorem v41 : rays_41.all data.rayV = true := by decide +kernel

theorem v42 : rays_42.all data.rayV = true := by decide +kernel

theorem v43 : rays_43.all data.rayV = true := by decide +kernel

theorem v44 : rays_44.all data.rayV = true := by decide +kernel

theorem v45 : rays_45.all data.rayV = true := by decide +kernel

theorem v46 : rays_46.all data.rayV = true := by decide +kernel

theorem v47 : rays_47.all data.rayV = true := by decide +kernel

end QED.ThreeLoopE.SetEF3i.R
