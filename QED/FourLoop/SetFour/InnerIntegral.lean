/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerLine

/-!
# Group IV(d): the integral

`a1EightSetIVd` is an integral over three Euclidean momenta and three Feynman parameters. The
energies are moved to `a₀ - i r / (2 (1 + r))`, where `r` is the length of the spatial part, so
that the electron denominators vanish only at zero momentum and no photon pole is met. The mean over
the four cyclic permutations of the axes removes the logarithmic part at large momenta.

These are definitions only. `integrable_a1EightSetIVd` in `InnerConverge.lean` proves that the
integral converges absolutely, `isOrderNineLimit_IVd` in `InnerGroup.lean` that it is the
coefficient of the group.
-/

@[expose] public section

open Complex MeasureTheory

namespace QED.FourLoop.InnerLight

/-- The integrand at complex momenta: the four photon propagators, the open line and the loop. -/
noncomputable def kernel (z : Fin 3 → Fin 4 → ℂ) : ℂ :=
  (∏ j, (sqC (photon z j))⁻¹) * ∑ ν : Fin 4 → Fin 4, lineProj z ν * box (photon z) ν

/-- The length of the spatial part. -/
noncomputable def spaceNorm (a : Fin 4 → ℝ) : ℝ := √(∑ k : Fin 3, a k.succ ^ 2)

/-- The energy `a₀` moved to `a₀ - i r / (2 (1 + r))`, `r = |𝐚|`. The spatial part stays real. -/
noncomputable def path (a : Fin 4 → ℝ) : Fin 4 → ℂ :=
  Fin.cons ((a 0 : ℂ) - I * (spaceNorm a / (2 * (1 + spaceNorm a)) : ℝ)) fun k => (a k.succ : ℂ)

/-- The real integrand on the shifted path. -/
noncomputable def density (a : Fin 3 → Fin 4 → ℝ) : ℝ := (kernel fun j => path (a j)).re

/-- The axes of all three momenta moved cyclically by `n` places. -/
def turn (n : Fin 4) (a : Fin 3 → Fin 4 → ℝ) : Fin 3 → Fin 4 → ℝ := fun j μ => a j (μ + n)

/-- **The coefficient of group IV(d).** The mean over the four cyclic permutations of the axes does
not change an absolutely convergent integral. It removes the logarithmic part of the integrand at
large momenta. -/
noncomputable def a1EightSetIVd : ℝ :=
  -(1 / (256 * Real.pi ^ 6)) * ∫ a : Fin 3 → Fin 4 → ℝ, (1 / 4) * ∑ n, density (turn n a)

end QED.FourLoop.InnerLight

end
