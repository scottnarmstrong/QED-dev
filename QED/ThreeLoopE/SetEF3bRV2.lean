/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3bRRay
public import QED.ThreeLoopE.SetEThmRFastV

/-!
# (V) for the rays 80 to 119 of f3b

Each theorem checks at most five rays in the kernel, with the fast check.
-/

public section

namespace QED.ThreeLoopE.SetEF3b.R

open ThmR.Fast

theorem v16 : rays_16.all (rayVF data) = true := by decide +kernel

theorem v17 : rays_17.all (rayVF data) = true := by decide +kernel

theorem v18 : rays_18.all (rayVF data) = true := by decide +kernel

theorem v19 : rays_19.all (rayVF data) = true := by decide +kernel

theorem v20 : rays_20.all (rayVF data) = true := by decide +kernel

theorem v21 : rays_21.all (rayVF data) = true := by decide +kernel

theorem v22 : rays_22.all (rayVF data) = true := by decide +kernel

theorem v23 : rays_23.all (rayVF data) = true := by decide +kernel

end QED.ThreeLoopE.SetEF3b.R
