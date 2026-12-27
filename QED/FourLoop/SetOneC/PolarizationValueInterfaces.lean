/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.PolarizationValuePairing
public import QED.FourLoop.Shares.PhotonShare
public import QED.GradedProof.RPi4QDens

/-!
# The dressed polarization as a functional of its inner photon: interface statement

`DressedFunctionalStatement` says that at one external momentum the two-loop polarization with a
massive inner photon and the nine graphs of the dressed polarization are the same functional
`h ↦ ∫ E h(z)` of the inner photon `h`, where `z` is the squared momentum of this photon in units
of the squared electron mass. It is proved as `dressedFunctionalStatement` in
`QED.FourLoop.SetOneC.PolarizationValueFinal`. In it
* for the two-loop graphs with a photon pair of masses `a < b`, `h = 1 / (z + a²) - 1 / (z + b²)`;
* for the dressed graphs, `h` is `e² / (4 π²)` times the superposition with weight `density` of the
  photon `(b / (z + b) - a / (z + a))² / (z + T)`, at the squared photon regulators `a` and `b`.
-/

@[expose] public section

open Filter Topology MeasureTheory QED.WickModel QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct (density)
open QED.ChainPilot.Same.Folded (mass)
open QED.GradedProof.RPi4 (wV)
open QED.GradedProof.VP2
open QED.GradedProof.SE2 (nullVec)
open scoped Real

namespace QED.FourLoop.DressedLoop.PolarizationValue

noncomputable section

/-- The sum of the three two-loop polarization graphs at the photon pair `(a, b)`: the limit
`ε → 0⁺`, without the counterterms and without the factor `i`. -/
def twoLoopSum (X : Params) (a b : ℝ) (k : Fin 4 → ℝ) (μ ν : Fin 4) : ℂ :=
  wV (flavors X) X.e aVA baseVA cVA a b k μ ν + wV (flavors X) X.e aVB baseVB cVB a b k μ ν +
    wV (flavors X) X.e aVC baseVC cVC a b k μ ν

/-- The inner photon with one electron pair of squared mass `T`, at the photon regulators of `X`, in
units of the electron mass. -/
def pairPhoton (X : Params) (z : ℂ) (T : ℝ) : ℂ :=
  ((X.Λ ^ 2 / X.m ^ 2 : ℝ) / (z + (X.Λ ^ 2 / X.m ^ 2 : ℝ)) -
    (X.mγ ^ 2 / X.m ^ 2 : ℝ) / (z + (X.mγ ^ 2 / X.m ^ 2 : ℝ))) ^ 2 / (z + T)

/-- **One functional for both polarizations**, at the external momentum `k` and the indices `μ`,
`ν`. -/
structure Represents (X : Params) (D : Ct) (k : Fin 4 → ℝ) (μ ν : Fin 4) {Ω : Type}
    [MeasurableSpace Ω] (ρ : Measure Ω) (E z : Ω → ℂ) (N : Ω → ℝ) (C : ℝ) : Prop where
  weighs : Weighs ρ E z N C
  pair : ∀ a b : ℝ, 0 < a → a < b → twoLoopSum X a b k μ ν =
    ∫ w, E w * ((z w + (a ^ 2 / X.m ^ 2 : ℝ))⁻¹ - (z w + (b ^ 2 / X.m ^ 2 : ℝ))⁻¹) ∂ρ
  dressed : Tendsto (fun ε => vacuumPolarizationSelPart { X with ε } (flavors X) D
      Shares.DressedSel 3 k μ ν) (𝓝[>] 0)
    (𝓝 (Complex.I * ((X.e ^ 2 / (4 * π ^ 2) : ℝ) : ℂ) *
      ∫ v, (density X v : ℂ) * ∫ w, E w * pairPhoton X (z w) (mass v) ∂ρ ∂QFT.Corner.μ))

/-- **The interface statement**: the functional exists at every spacelike momentum and at the
light-like momentum `nullVec`. This is proved as `dressedFunctionalStatement`. -/
def DressedFunctionalStatement : Prop :=
  ∀ (X : Params) (D : Ct), Physical X → lower X D → ∀ k : Fin 4 → ℝ,
    (0 < Minkowski.dot k k ∨ k = nullVec) → ∀ μ ν : Fin 4,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (_ : SFinite ρ) (E z : Ω → ℂ)
        (N : Ω → ℝ) (C : ℝ), Represents X D k μ ν ρ E z N C

end

end QED.FourLoop.DressedLoop.PolarizationValue

end
