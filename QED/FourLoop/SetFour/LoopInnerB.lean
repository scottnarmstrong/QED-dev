/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopTensorB

/-!
# Definitions for the lemmas on the two-loop tensor of group IV(b)

* `innerTensor φ`: the 60 graphs `chordB` with a function `φ` of the squared momentum as propagator
  of the inner photon; `chordTensor s` is the case `φ q = exp (-s q)`, and `regTensor` contains the
  case `φ = photonE μ Λ`;
* `Damped φ`: the decay `|φ q| ≤ C / (1 + q)²` of this propagator;
* `restRing`: the loop of a graph at zero momentum transfer, without derivative;
* `IsTransverse`: the Ward identities of the three photons between the loop and the open line;
* `antisym`: the antisymmetric part in the index of the external photon and that of the derivative;
* `setIVbLimit`: the integral for a loop of mass `M` without photon regulators.

These are definitions only.
-/

@[expose] public section

open MeasureTheory
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-- The antisymmetric part in the index of the external photon and that of the derivative. -/
noncomputable def antisym (W : SoftTensor) : SoftTensor := fun a u ρ => (W a u ρ - W a ρ u) / 2

/-- The Ward identities of the three photons with the momenta `k₁`, `k₃ - k₁`, `-k₃`. -/
structure IsTransverse (k₁ k₃ : E4) (W : SoftTensor) : Prop where
  /-- The photon with the momentum `k₁`. -/
  first : ∀ a u ρ, ∑ μ, (k₁ μ : ℂ) * W (Function.update a 0 μ) u ρ = 0
  /-- The photon with the momentum `k₃ - k₁`. -/
  middle : ∀ a u ρ, ∑ μ, ((k₃ - k₁) μ : ℂ) * W (Function.update a 1 μ) u ρ = 0
  /-- The photon with the momentum `-k₃`. -/
  last : ∀ a u ρ, ∑ μ, (k₃ μ : ℂ) * W (Function.update a 2 μ) u ρ = 0

/-- The 60 graphs without counterterm, with the function `φ` of the squared momentum as propagator
of the inner photon. -/
noncomputable def innerTensor (φ : ℝ → ℝ) (k₁ k₃ : E4) : SoftTensor := fun a u ρ =>
  ((4 * Real.pi ^ 4 : ℝ) : ℂ)⁻¹ * ∫ x : E4 × E4, (φ (sqE x.2) : ℂ) * chordRing k₁ k₃ x.1 x.2 a u ρ

/-- The function `φ` of the squared momentum is measurable and decays like the inverse square of
its argument. -/
def Damped (φ : ℝ → ℝ) : Prop := Measurable φ ∧ ∃ C, ∀ q, 0 ≤ q → |φ q| ≤ C / (1 + q) ^ 2

/-- The loop of a graph at zero momentum transfer, without derivative. -/
noncomputable def restRing (H : Host) (ℓ : Fin H.l → E4) (d : Fin H.b → Fin 4) (u : Fin 4) : ℂ :=
  (ringProd (fun j => siteE u d (H.ringRule j)) fun j => propE (lineE H ℓ j)).trace

/-- The integral for a loop of mass `M` without photon regulators, with the external mass `m`. The
mass counterterm is that of the fermion of mass `m`; written with the counterterm of the loop
itself, the tensor has the additional term `(3/2) log (M/m)` times `massTensor`. -/
noncomputable def setIVbLimit (m M : ℝ) : ℝ := -(1 / (3072 * Real.pi ^ 4 * (m / M))) *
  ∫ k : E4 × E4, (sqE k.1 * sqE (k.2 - k.1) * sqE k.2)⁻¹ * (contraction (m / M) (fun k₁ k₃ =>
    renTensor k₁ k₃ + ((3 / 2 * Real.log (M / m) : ℝ) : ℂ) • massTensor k₁ k₃) k).re

end QED.FourLoop.LoopB

end
