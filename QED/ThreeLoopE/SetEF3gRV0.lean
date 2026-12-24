/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3gRRay
public import QED.ThreeLoopE.SetEThmRFastV

/-!
# (V) for the rays 0 to 39 of f3g

Each theorem checks at most five rays in the kernel, with the fast check.
-/

public section

namespace QED.ThreeLoopE.SetEF3g.R

open ThmR.Fast

theorem v0 : rays_0.all (rayVF data) = true := by decide +kernel

theorem v1 : rays_1.all (rayVF data) = true := by decide +kernel

theorem v2 : rays_2.all (rayVF data) = true := by decide +kernel

theorem v3 : rays_3.all (rayVF data) = true := by decide +kernel

theorem v4 : rays_4.all (rayVF data) = true := by decide +kernel

theorem v5 : rays_5.all (rayVF data) = true := by decide +kernel

theorem v6 : rays_6.all (rayVF data) = true := by decide +kernel

theorem v7 : rays_7.all (rayVF data) = true := by decide +kernel

end QED.ThreeLoopE.SetEF3g.R
