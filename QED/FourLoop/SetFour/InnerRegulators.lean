/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerIntegral

/-!
# Group IV(d): the integral at fixed regulators

The integrand of group IV(d) with a photon mass `μ`, a photon cutoff `Λ` and the loop mass `M`, all
in units of the electron mass, and the functions which bound it.

* `kernelReg`, `valueReg`: the integrand and the value for one loop mass;
* `leadReg`: the leading part at large momenta;
* `majorant`, `powers`: the functions for the bounds;
* `constPath`: the path with constant shifts of the energies.

These are definitions only.
-/

@[expose] public section

open Complex MeasureTheory Matrix
open QED.TotalProof.Lbl (gammaE slashE castE)

namespace QED.FourLoop.InnerLight

/-- The photon propagators with the photon mass `μ` and the cutoff `Λ`. -/
noncomputable def photonReg (μ Λ : ℝ) (s : ℂ) : ℂ :=
  (s + (μ : ℂ) ^ 2)⁻¹ - (s + (Λ : ℂ) ^ 2)⁻¹

/-- The integrand at fixed regulators, in units of the electron mass; `M` is the mass of the
loop. -/
noncomputable def kernelReg (μ Λ M : ℝ) (z : Fin 3 → Fin 4 → ℂ) : ℂ :=
  (∏ j, photonReg μ Λ (sqC (photon z j))) *
    ∑ ν : Fin 4 → Fin 4, lineProj z ν * box (((M⁻¹ : ℝ) : ℂ) • photon z) ν

/-- The leading part of the open line at large momenta. -/
noncomputable def lineLead (a : Fin 3 → Fin 4 → ℝ) (ν : Fin 4 → Fin 4) (μ : Fin 4) : ℂ :=
  trace (gammaE μ *
    lineOne (fun j => ((sqC (castE (a j)) + 1)⁻¹ : ℂ) • slashE (castE (a j))) ν μ)

/-- **The leading part of the integrand at large momenta**, at real momenta. -/
noncomputable def leadReg (μ Λ M : ℝ) (a : Fin 3 → Fin 4 → ℝ) : ℂ :=
  let k := photon fun j => castE (a j)
  (∏ j, photonReg μ Λ (sqC (k j))) * ∑ ν : Fin 4 → Fin 4,
    (1 / 4 * lineLead a ν 0 - 1 / 12 * ∑ l : Fin 3, lineLead a ν l.succ) *
      box (((M⁻¹ : ℝ) : ℂ) • k) ν

/-- The size of the integrand without the factor of the loop. -/
noncomputable def size (a : Fin 3 → Fin 4 → ℝ) : ℝ :=
  (‖a 0‖ ^ 2 * ‖a 1 - a 0‖ ^ 2 * ‖a 2 - a 1‖ ^ 2 * ‖a 2‖ ^ 2)⁻¹ *
    (‖a 0‖ * ‖a 1‖ * ‖a 2‖)⁻¹ * ∑ j, ‖a j‖⁻¹

/-- The softness of the two outer photons. -/
noncomputable def soft (a : Fin 3 → Fin 4 → ℝ) : ℝ := (‖a 0‖ * ‖a 2‖ / (1 + ‖a‖) ^ 2) ^ (1 / 8 : ℝ)

/-- What the energy shift and the masses gain at large momenta. -/
noncomputable def gain (a : Fin 3 → Fin 4 → ℝ) : ℝ :=
  min 1 (∑ j, ‖a j‖ ^ (-(1 / 16) : ℝ) + ‖a 1 - a 0‖ ^ (-(1 / 16) : ℝ) +
    ‖a 2 - a 1‖ ^ (-(1 / 16) : ℝ))

/-- The majorant. -/
noncomputable def majorant (a : Fin 3 → Fin 4 → ℝ) : ℝ := size a * soft a * gain a

/-- A product of powers which is integrable at small and at large momenta. -/
noncomputable def powers (α β γ s t : ℝ) (a : Fin 3 → Fin 4 → ℝ) : ℝ :=
  ‖a 0‖ ^ (-α) * ‖a 1‖ ^ (-β) * ‖a 2‖ ^ (-γ) * ‖a 1 - a 0‖ ^ (-s) * ‖a 2 - a 1‖ ^ (-t)

/-- The value at fixed regulators for one loop mass. There is no mean over the axes. -/
noncomputable def valueReg (μ Λ M : ℝ) : ℝ :=
  -(1 / (256 * Real.pi ^ 6)) * ∫ a : Fin 3 → Fin 4 → ℝ, (kernelReg μ Λ M fun j => path (a j)).re

/-- The energies moved by the constants `β`. -/
noncomputable def constPath (β : Fin 3 → ℝ) (a : Fin 3 → Fin 4 → ℝ) : Fin 3 → Fin 4 → ℂ :=
  fun j => Fin.cons ((a j 0 : ℂ) - I * β j) fun k => (a j k.succ : ℂ)

end QED.FourLoop.InnerLight

end
