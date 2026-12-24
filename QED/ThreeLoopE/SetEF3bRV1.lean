/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3bRRay
public import QED.ThreeLoopE.SetEThmRFastV

/-!
# (V) for the rays 40 to 79 of f3b

Each theorem checks at most five rays in the kernel, with the fast check.
-/

public section

namespace QED.ThreeLoopE.SetEF3b.R

open ThmR.Fast

theorem v8 : rays_8.all (rayVF data) = true := by decide +kernel

theorem v9 : rays_9.all (rayVF data) = true := by decide +kernel

theorem v10 : rays_10.all (rayVF data) = true := by decide +kernel

theorem v11 : rays_11.all (rayVF data) = true := by decide +kernel

theorem v12 : rays_12.all (rayVF data) = true := by decide +kernel

theorem v13 : rays_13.all (rayVF data) = true := by decide +kernel

theorem v14 : rays_14.all (rayVF data) = true := by decide +kernel

theorem v15 : rays_15.all (rayVF data) = true := by decide +kernel

end QED.ThreeLoopE.SetEF3b.R
