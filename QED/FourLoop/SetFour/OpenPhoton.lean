/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.EuclideanForm
public import QED.TotalProof.LblEuclid
public import QED.ThreeLoopE.SetEOneWard
public import QED.ChainProof.RegDecouple

/-!
# Group IV(c): the coefficient as an integral

The light-by-light loop carries the external photon and is joined to the open line by three
photons. The open line carries one more photon. The derivative in the momentum transfer falls on the
loop only, so the open line is needed at rest.

* `chordLine s c`: the line with the inner photon at one of eight places, at the photon parameter `s`;
* `waveOne`, `QuenchedLoop.massOne`: the counterterms of the electron as densities in `s`;
* `radLine s`: the renormalized line. The infrared logarithm cancels between the photon around all
  three vertices and the one charge counterterm that is left over, at fixed `k₁, k₃`, for `s → ∞`;
* `a1EightSetIVc`: the coefficient;
* `valueReg`, `setIVcValue`: the value at fixed regulators, for one mass of the loop and summed.

These are definitions only. `integrable_a1EightSetIVc` in `OpenLineFacts.lean` proves that the
integral converges, `isOrderNineLimit_IVc` in `OpenGroup.lean` that it is the coefficient of the
group.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set
open QED.TotalProof.Lbl (gammaE numE castE sqE restE pauliE electronDen electronLine loopTensor
  photonE)
open QED.FourLoop.QuenchedLoop (massOne)

namespace QED.FourLoop.OpenPhoton

abbrev E4 := Fin 4 → ℝ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

/-! ### The open line. Unit: the mass of the electron -/

/-- The electron propagator with the momentum `p - k`, for `p` at rest. -/
noncomputable def lineProp (k : E4) : Mat := (electronDen 1 k)⁻¹ • numE 1 (restE 1 - castE k)

/-- The three photons of the loop cut the open line in four segments with the momenta `p`,
`p - k₁`, `p - k₃`, `p`. -/
def segment (k₁ k₃ : E4) : Fin 4 → E4 := ![0, k₁, k₃, 0]

/-- A segment without the inner photon. The two outer ones carry no propagator. -/
noncomputable def bare (κ : Fin 4 → E4) (r : Fin 4) : Mat :=
  if r = 0 ∨ r = 3 then 1 else lineProp (κ r)

/-- The segment `r` when the inner photon with the momentum `l` and the index `ν` starts in the
segment `i` and ends in the segment `j`. -/
noncomputable def dressed (κ : Fin 4 → E4) (l : E4) (ν i j r : Fin 4) : Mat :=
  if r < i ∨ j < r then bare κ r else
    (if r = i then bare κ r * gammaE ν else 1) * lineProp (κ r + l) *
      (if r = j then gammaE ν * bare κ r else 1)

/-- The four segments, the three vertices of the loop photons and the Pauli projector. -/
noncomputable def lineWord (S : Fin 4 → Mat) (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ℂ :=
  trace (S 0 * gammaE (a 0) * S 1 * gammaE (a 1) * S 2 * gammaE (a 2) * S 3 * pauliE 1 u ρ)

/-- The eight places of the inner photon. The self-energies of the outer segments are absent. -/
def chords : Finset (Fin 4 × Fin 4) := {c | c.1 ≤ c.2 ∧ c ≠ (0, 0) ∧ c ≠ (3, 3)}

/-- The line with the inner photon at the place `c`, at the photon parameter `s`. -/
noncomputable def chordLine (s : ℝ) (c : Fin 4 × Fin 4) (k₁ k₃ : E4) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) : ℂ :=
  (4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∫ l : E4, (Real.exp (-(s * sqE l)) : ℂ) *
    ∑ ν, lineWord (dressed (segment k₁ k₃) l ν c.1 c.2) a u ρ

/-- The line with a unit mass insertion on each of the two inner segments in turn. -/
noncomputable def massLine (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ℂ :=
  ∑ q ∈ ({1, 2} : Finset (Fin 4)), lineWord
    (fun r => bare (segment k₁ k₃) r * if r = q then bare (segment k₁ k₃) r else 1) a u ρ

/-- The one-loop charge counterterm `d₁ = d₂` of the electron as a density in the photon
parameter, in units of `α/π`. -/
noncomputable def waveOne (s : ℝ) : ℝ := ThreeLoopE.OneBlock.zFix 4 s / 4

/-- **The open line with one radiative correction**, renormalized, as a density in the parameter
`s` of the inner photon. Of the counterterms `3 d₁ - 2 d₂` one `d₁` is left. -/
noncomputable def radLine (s : ℝ) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ℂ :=
  ∑ c ∈ chords, chordLine s c k₁ k₃ a u ρ + waveOne s * electronLine 1 k₁ k₃ a u ρ -
    massOne s * massLine k₁ k₃ a u ρ

/-- The contraction with the loop of mass `M`, without the three photons. -/
noncomputable def contraction (M s : ℝ) (k₁ k₃ : E4) : ℂ :=
  ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4,
    radLine s k₁ k₃ a u ρ * loopTensor (M⁻¹ • k₁) (M⁻¹ • k₃) a u ρ

/-- The integrand of the coefficient. -/
noncomputable def density (x : ℝ × E4 × E4) : ℝ :=
  (sqE x.2.1 * sqE (x.2.2 - x.2.1) * sqE x.2.2)⁻¹ * (contraction 1 x.1 x.2.1 x.2.2).re

/-- The domain of `(s, k₁, k₃)`. -/
abbrev region : Set (ℝ × E4 × E4) := Ioi 0 ×ˢ univ

/-- **The coefficient of group IV(c).** -/
noncomputable def a1EightSetIVc : ℝ :=
  -(1 / (3072 * Real.pi ^ 4)) * ∫ x in region, density x

/-! ### The value at fixed regulators -/

/-- The weight of a regulated photon in its parameter; the masses in units of the electron mass. -/
noncomputable def photonW (μ Λ s : ℝ) : ℝ := Real.exp (-(μ ^ 2 * s)) - Real.exp (-(Λ ^ 2 * s))

noncomputable def densityReg (μ Λ M : ℝ) (x : ℝ × E4 × E4) : ℝ :=
  photonW μ Λ x.1 * (photonE μ Λ (sqE x.2.1) * photonE μ Λ (sqE (x.2.2 - x.2.1)) *
    photonE μ Λ (sqE x.2.2)) * (contraction M x.1 x.2.1 x.2.2).re

/-- The value for a loop of mass `M`; all masses in units of the electron mass. -/
noncomputable def valueReg (μ Λ M : ℝ) : ℝ :=
  -(1 / (3072 * Real.pi ^ 4 * M)) * ∫ x in region, densityReg μ Λ M x

/-- The value for a loop of mass `M` without photon regulators. -/
noncomputable def massValue (M : ℝ) : ℝ := -(1 / (3072 * Real.pi ^ 4 * M)) * ∫ x in region,
  (sqE x.2.1 * sqE (x.2.2 - x.2.1) * sqE x.2.2)⁻¹ * (contraction M x.1 x.2.1 x.2.2).re

theorem massValue_one : massValue 1 = a1EightSetIVc := by
  simp only [massValue, a1EightSetIVc, density, mul_one]

/-- The Pauli–Villars sum over the masses of the loop. -/
noncomputable def setIVcValue (m : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ :=
  ChainProof.RegDecouple.pvValue m fun μ Λ M => valueReg (μ / m) (Λ / m) (M / m)

end QED.FourLoop.OpenPhoton

end
