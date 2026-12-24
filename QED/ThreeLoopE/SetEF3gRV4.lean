/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3gRRay
public import QED.ThreeLoopE.SetEThmRFastV

/-!
# (V) for the rays 160 to 195 of f3g

Each theorem checks at most five rays in the kernel, with the fast check.
-/

public section

namespace QED.ThreeLoopE.SetEF3g.R

open ThmR.Fast

theorem v32 : rays_32.all (rayVF data) = true := by decide +kernel

theorem v33 : rays_33.all (rayVF data) = true := by decide +kernel

theorem v34 : rays_34.all (rayVF data) = true := by decide +kernel

theorem v35 : rays_35.all (rayVF data) = true := by decide +kernel

theorem v36 : rays_36.all (rayVF data) = true := by decide +kernel

theorem v37 : rays_37.all (rayVF data) = true := by decide +kernel

theorem v38 : rays_38.all (rayVF data) = true := by decide +kernel

theorem v39 : rays_39.all (rayVF data) = true := by decide +kernel

end QED.ThreeLoopE.SetEF3g.R
