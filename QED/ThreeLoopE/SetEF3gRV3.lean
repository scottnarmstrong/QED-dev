/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3gRRay
public import QED.ThreeLoopE.SetEThmRFastV

/-!
# (V) for the rays 120 to 159 of f3g

Each theorem checks at most five rays in the kernel, with the fast check.
-/

public section

namespace QED.ThreeLoopE.SetEF3g.R

open ThmR.Fast

theorem v24 : rays_24.all (rayVF data) = true := by decide +kernel

theorem v25 : rays_25.all (rayVF data) = true := by decide +kernel

theorem v26 : rays_26.all (rayVF data) = true := by decide +kernel

theorem v27 : rays_27.all (rayVF data) = true := by decide +kernel

theorem v28 : rays_28.all (rayVF data) = true := by decide +kernel

theorem v29 : rays_29.all (rayVF data) = true := by decide +kernel

theorem v30 : rays_30.all (rayVF data) = true := by decide +kernel

theorem v31 : rays_31.all (rayVF data) = true := by decide +kernel

end QED.ThreeLoopE.SetEF3g.R
