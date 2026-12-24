/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRF3hDat

/-!
# Kernel checks for f3h: the data, (F), the margins, and (V) on the rays
-/

public section

namespace QED.ThreeLoopE.SetEF3h.R

open ThmR

theorem wf : data.wfOK 6 = true := by decide +kernel

theorem rayF : ray.all data.rayF = true := by decide +kernel

theorem marg : ray.all (data.margOK 1 8 6 240) = true := by decide +kernel

theorem len : (ray.all fun r => decide (r.v.length ≤ 6)) = true := by decide +kernel

theorem ray_v : ray.map Ray.v = vs := by decide +kernel

theorem V0 : ((ray.drop 0).take 28).all chk = true := by decide +kernel

theorem V1 : ((ray.drop 28).take 1).all chk = true := by decide +kernel

theorem V2 : ((ray.drop 29).take 32).all chk = true := by decide +kernel

theorem V3 : ((ray.drop 61).take 5).all chk = true := by decide +kernel

theorem V4 : (ray.drop 66).all chk = true := by decide +kernel

end QED.ThreeLoopE.SetEF3h.R
