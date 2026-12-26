/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.KappaFour
public import QED.Frozen.ThreeLoop.PiHatTwo
public import QED.Frozen.ThreeLoop.PiHatFour

/-!
# The coefficients of the four-loop groups I(a), I(b), II(a), II(c)

Each number is the contribution of one group to the coefficient of `(α/π)⁴`, `α = e²/(4π)`, in
`F₂(0)`. Three of them are closed forms, written with series and no function defined in this
project. The coefficient of II(a) is a one-dimensional integral of functions that the three-loop
statements use. The names of the groups are those of Aoyama, Hayakawa, Kinoshita, Nio,
arXiv:1205.5368, Table I. The published values quoted below are for comparison only.
-/

@[expose] public section

namespace QED.FourLoop

/-- **The coefficient of group I(a)**, one diagram: three second-order vacuum polarizations on the
photon of the one-loop vertex,
`151849/40824 + (32/63) ζ(3) - (2/45) π⁴ = 0.000 876 865 858 889 990 …`.
It is the value of `∫₀¹ (1 - x) Π̂⁽²⁾(x²/(1 - x))³ dx` (`a1EightSetIa_eq_integral`). -/
noncomputable def a1EightSetIa : ℝ :=
  151849 / 40824 + 32 / 63 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 - 2 / 45 * Real.pi ^ 4

/-- **The coefficient of group I(b)**, 6 diagrams: one second-order and one fourth-order vacuum
polarization on the photon of the one-loop vertex. With `ζ(k) = ∑_{n ≥ 1} n⁻ᵏ` and
`a₄ = ∑_{n ≥ 1} 2⁻ⁿ n⁻⁴`:
`-36653/3600 + (470/243) π² - (1561/1350) ζ(3) - (175/18) ζ(5) - (7/6075) π⁴ - (1664/135) a₄
  + (208/405) π² ln² 2 - (70/27) π² ζ(3) - (208/405) ln⁴ 2 + (5/9) π⁴ ln 2
  = 0.015 325 282 902 01 …`.
It is the value of `∫₀¹ 2 (1 - x) Π̂⁽²⁾(s) Π̂⁽⁴⁾(s) dx` with `s = x²/(1 - x)`
(`a1EightSetIb_eq_integral`). -/
noncomputable def a1EightSetIb : ℝ :=
  -36653 / 3600 + 470 / 243 * Real.pi ^ 2 - 1561 / 1350 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 -
    175 / 18 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5 - 7 / 6075 * Real.pi ^ 4 -
    1664 / 135 * ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 4 +
    208 / 405 * Real.pi ^ 2 * Real.log 2 ^ 2 -
    70 / 27 * Real.pi ^ 2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 - 208 / 405 * Real.log 2 ^ 4 +
    5 / 9 * Real.pi ^ 4 * Real.log 2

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

/-- **The coefficient of group II(c)**, 12 diagrams: two second-order vacuum polarizations on the
same photon of the two-loop vertex without closed loop. With `ζ(k) = ∑_{n ≥ 1} n⁻ᵏ`:
`-3067/6480 - (151/405) π² + (1459/270) ζ(3) - (385/36) ζ(5) - (139/864) π⁴ - (77/54) π² ζ(3)
  + (11/18) π⁴ ln 2 = -0.073 452 153 518 888 …`. -/
noncomputable def a1EightSetIIc : ℝ :=
  -3067 / 6480 - 151 / 405 * Real.pi ^ 2 + 1459 / 270 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 -
    385 / 36 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5 - 139 / 864 * Real.pi ^ 4 -
    77 / 54 * Real.pi ^ 2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 +
    11 / 18 * Real.pi ^ 4 * Real.log 2

end QED.FourLoop

end
