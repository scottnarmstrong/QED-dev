/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import QED.Frozen.ThreeLoop.KappaFour
public import QED.Frozen.ThreeLoop.PiHatFour
public import QED.Frozen.ThreeLoop.PiHatTwo

@[expose] public section

namespace QED.FourLoop

/-- **The coefficient of group II(a)**, 36 diagrams: one fourth-order vacuum polarization on one
photon of the two-loop vertex without closed loop,
`∫₀¹ λ⁽⁴⁾(x) Π̂⁽⁴⁾(x²/(1 - x)) dx = -0.420 482 262 508 962 276 527 470 333 838 …`.
Here `λ⁽⁴⁾(x) = κ⁽⁴⁾(x) - 2 (1 - x) Π̂⁽²⁾(x²/(1 - x))` is the space-like kernel of the two-loop
vertex with one photon dressed, without the graphs that have a bubble of the electron itself on
that photon (`QED.ThreeLoop.kappaFour`). The same kernel with `Π̂⁽²⁾` in place of `Π̂⁽⁴⁾` gives the
coefficient of the three-loop set (c). -/
noncomputable def a1EightSetIIa : ℝ :=
  ∫ x in (0 : ℝ)..1, (ThreeLoop.kappaFour x - 2 * (1 - x) * ThreeLoop.piHatTwo (x ^ 2 / (1 - x))) *
    ThreeLoop.piHatFour (x ^ 2 / (1 - x))

end QED.FourLoop

end
