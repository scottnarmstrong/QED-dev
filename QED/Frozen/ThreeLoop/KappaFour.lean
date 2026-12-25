/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.FFour

@[expose] public section

namespace QED.ThreeLoop

/-- (Mu₃) The space-like kernel of the fourth-order vertex with one photon line dressed, `κ⁽⁴⁾(x) =
(2-x)/(x(x-1)) · 2 F⁽⁴⁾(x-1)`, `0 < x < 1` (same source, eq. (24)). It includes the graphs with the
electron's own one-loop bubble on the same photon line. -/
noncomputable def kappaFour (x : ℝ) : ℝ := (2 - x) / (x * (x - 1)) * (2 * fFour (x - 1))

end QED.ThreeLoop

end
