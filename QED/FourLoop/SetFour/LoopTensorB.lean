/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.RegDecouple
public import QED.FourLoop.SetFour.GraphHost
public import QED.FourLoop.SetOneD.EuclideanForm
public import QED.TotalProof.LblEuclid

/-!
# The coefficient of group IV(b) as an integral

The closed loop of the light-by-light diagrams with one more photon inside the loop, at zero
momentum of the external photon, in Euclidean momenta and in units of the mass of the loop. The
photons between the loop and the open line leave the loop with the momenta `k₁`, `k₃ - k₁`, `-k₃`
and have the indices `a 0`, `a 1`, `a 2`; `u` is the index of the external photon and `ρ` that of
the derivative in its momentum.

* `softRing`: the trace of the loop of a graph with this derivative;
* `chordTensor`: the 60 graphs `chordB`, as a density in the parameter `s` of the inner photon,
  whose propagator is `∫ s in Ioi 0, exp (-s q²)`;
* `massTensor`: the 24 graphs `massB` with a mass insertion in place of the counterterm;
* `radTensor`: the renormalized density, `renTensor` its integral over `s`;
* `a1EightSetIVb`: the integral of the contraction with the electron line over two four-momenta;
* `setIVbValue`: the same at fixed regulators, with the Pauli–Villars sum.

The graphs `currentB` do not occur: the counterterms at the vertices cancel against the kinetic
part of the counterterms on the lines. The mass counterterm is that of the electron for all three
flavours. So in units of its mass a loop of mass `M` has the relative mass shift `massShiftE` at
`μ / m`, `Λ / m` and not at `μ / M`, `Λ / M`.

These are definitions only. `integrable_integrandIVb` in `LoopFactsB.lean` proves that the integral
over the two four-momenta converges, `isOrderNineLimit_IVb` in `LoopGroupB.lean` that it is the
coefficient of the group.
-/

@[expose] public section

open MeasureTheory Set
open QED.ChainPilot.Mixed (realize)
open QED.ChainPilot.Marked (Rule)
open QED.TotalProof.Lbl
open QED.ChainProof.RegDecouple (pvValue)
open QED.FourLoop.QuenchedLoop (massOne)

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-- Four-momenta. -/
abbrev E4 := Fin 4 → ℝ

/-- Tensors with the indices of the three photons, of the external photon and of the derivative. -/
abbrev SoftTensor := (Fin 3 → Fin 4) → Fin 4 → Fin 4 → ℂ

/-! ### The loop of a graph -/

/-- The momentum of the line `j` of the loop at zero external momenta. -/
noncomputable def lineE (H : Host) (ℓ : Fin H.l → E4) (j : Fin (H.c + 1)) : E4 :=
  realize 0 0 ℓ (H.ring j)

/-- The Euclidean propagator of mass `1`. -/
noncomputable def propE (k : E4) : Mat := ((sqE k + 1 : ℝ) : ℂ)⁻¹ • numE 1 (castE k)

/-- The matrix of a site of the loop. `u` is the index of the external photon, `d` gives the indices
of the other photon ends. A self-energy counterterm becomes a mass insertion, the unit matrix. -/
noncomputable def siteE {b : ℕ} (u : Fin 4) (d : Fin b → Fin 4) : Rule b → Mat
  | .gauge a => gammaE (a.elim u d)
  | .current a => gammaE (a.elim u d)
  | .kinetic => 1

/-- **The loop of a graph with one derivative** in the momentum `p' - p` of the external photon, at
zero. The line `s` contains `p'` with the coefficient `H.ring s (.inr true)`. The derivative doubles
the propagator of the line, with `γ_ρ` between the two copies. -/
noncomputable def softRing (H : Host) (ℓ : Fin H.l → E4) (d : Fin H.b → Fin 4) (u ρ : Fin 4) : ℂ :=
  ∑ s, ((-(H.ring s (.inr true)) : ℤ) : ℂ) *
    (ringProd (fun j => siteE u d (H.ringRule j)) fun j =>
      if j = s then propE (lineE H ℓ j) * gammaE ρ * propE (lineE H ℓ j)
      else propE (lineE H ℓ j)).trace

/-- The 60 graphs without counterterm: `L` is the loop momentum, `l` that of the inner photon. The
propagator of the inner photon is not included. -/
noncomputable def chordRing (k₁ k₃ L l : E4) : SoftTensor := fun a u ρ =>
  ∑ i : Fin 6, ∑ c : Fin 10, ∑ ν : Fin 4, softRing (chordB i c) ![k₁, k₃ - k₁, L, l]
    (Fin.append ![a 0, a 1, a 2, ν] ![a 0, a 1, a 2, ν]) u ρ

/-- The 24 graphs with a mass insertion on a line of the loop. -/
noncomputable def massRing (k₁ k₃ L : E4) : SoftTensor := fun a u ρ =>
  ∑ i : Fin 6, ∑ v : Fin 4, softRing (massB i v) ![k₁, k₃ - k₁, L] (Fin.append a a) u ρ

/-! ### The tensors -/

/-- The 60 graphs without counterterm at the parameter `s` of the inner photon, in units of `α/π`
times the loop without inner photon. -/
noncomputable def chordTensor (s : ℝ) (k₁ k₃ : E4) : SoftTensor := fun a u ρ =>
  ((4 * Real.pi ^ 4 : ℝ) : ℂ)⁻¹ *
    ∫ x : E4 × E4, (Real.exp (-s * sqE x.2) : ℂ) * chordRing k₁ k₃ x.1 x.2 a u ρ

/-- The one-loop tensor with one mass insertion. -/
noncomputable def massTensor (k₁ k₃ : E4) : SoftTensor := fun a u ρ =>
  ((Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ L : E4, massRing k₁ k₃ L a u ρ

/-- The renormalized tensor of the two-loop graphs as a density in the parameter `s` of the inner
photon. The density `massOne` of the mass counterterm is negative. -/
noncomputable def radTensor (s : ℝ) (k₁ k₃ : E4) : SoftTensor := fun a u ρ =>
  chordTensor s k₁ k₃ a u ρ - (massOne s : ℂ) * massTensor k₁ k₃ a u ρ

/-- **The renormalized two-loop tensor.** -/
noncomputable def renTensor (k₁ k₃ : E4) : SoftTensor := fun a u ρ =>
  ∫ s in Ioi (0 : ℝ), radTensor s k₁ k₃ a u ρ

/-! ### The coefficient -/

/-- The electron line at the electron mass `m` contracted with a tensor. -/
noncomputable def contraction (m : ℝ) (W : E4 → E4 → SoftTensor) (k : E4 × E4) : ℂ :=
  ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4,
    electronLine m k.1 k.2 a u ρ * W k.1 k.2 a u ρ

/-- The integrand of the coefficient: three photon propagators, the electron line and the
renormalized two-loop tensor. -/
noncomputable def integrandIVb (k : E4 × E4) : ℝ :=
  (sqE k.1 * sqE (k.2 - k.1) * sqE k.2)⁻¹ * (contraction 1 renTensor k).re

/-- **The coefficient of group IV(b)** in units of `(α/π)⁴`: the light-by-light diagrams with one
more photon inside the closed loop. -/
noncomputable def a1EightSetIVb : ℝ := -(1 / (3072 * Real.pi ^ 4)) * ∫ k, integrandIVb k

/-! ### Fixed regulators -/

/-- The relative mass shift of the electron in units of `α/π`, for the photon mass `μ` and the
photon cut-off `Λ` in units of the electron mass. -/
noncomputable def massShiftE (μ Λ : ℝ) : ℝ :=
  -∫ s in Ioi (0 : ℝ), (Real.exp (-(μ ^ 2 * s)) - Real.exp (-(Λ ^ 2 * s))) * massOne s

/-- The two-loop tensor with the regulated inner photon and the relative mass shift `δ`. -/
noncomputable def regTensor (μ Λ δ : ℝ) (k₁ k₃ : E4) : SoftTensor := fun a u ρ =>
  ((4 * Real.pi ^ 4 : ℝ) : ℂ)⁻¹ *
      (∫ x : E4 × E4, (photonE μ Λ (sqE x.2) : ℂ) * chordRing k₁ k₃ x.1 x.2 a u ρ) +
    (δ : ℂ) * massTensor k₁ k₃ a u ρ

/-- The integrand of the value of one loop of mass `M`, in units of `M`. -/
noncomputable def integrandAt (m μ Λ M : ℝ) (k : E4 × E4) : ℝ :=
  photonE (μ / M) (Λ / M) (sqE k.1) * photonE (μ / M) (Λ / M) (sqE (k.2 - k.1)) *
      photonE (μ / M) (Λ / M) (sqE k.2) *
    (contraction (m / M) (regTensor (μ / M) (Λ / M) (massShiftE (μ / m) (Λ / m))) k).re

/-- The value of the graphs with a loop of mass `M`, for the external mass `m` and the photon
regulators `μ`, `Λ`. -/
noncomputable def setIVbFlavour (m μ Λ M : ℝ) : ℝ :=
  -(1 / (3072 * Real.pi ^ 4 * (m / M))) * ∫ k, integrandAt m μ Λ M k

/-- The value of group IV(b) at fixed regulators: the sum over the electron and the two regulator
fermions. -/
noncomputable def setIVbValue (m μ Λ M₁ M₂ : ℝ) : ℝ := pvValue m (setIVbFlavour m) μ Λ M₁ M₂

end QED.FourLoop.LoopB

end
