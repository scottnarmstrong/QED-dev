/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.Assembly
public import QED.FourLoop.SetOneD.Interfaces

/-!
# A polarization on the photon of the one-loop vertex: the hypotheses

An amplitude of order `e⁸` that is the one-loop vertex with a vacuum polarization of order `e⁶` on
its photon (`IsNestedVertex`) has a value that depends only on this polarization at spacelike
momentum. This file states what has to be known about the polarization, for three functions of the
Euclidean momentum squared `s`, in units of the squared electron mass and of `(α/π)³`:
* `R X s`: at all regulators of `X`;
* `S X s`: without the photon regulators, at fixed fermion regulators;
* `T s`: without regulators.

`QED.FourLoop.Nested.Assembly` proves that the amplitude then has the vertex value `value T`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set QED.WickModel QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Dispersion (Current HasSpectrum)
open QED.TwoLoop.UnitVPLink (photonVar)
open QED.ChainProof.SetANestedAt (spVec)
open scoped Real

namespace QED.FourLoop.Nested

noncomputable section

/-- **The value of the nested vertex**: `∫₀¹ (1 - y) T(y² / (1 - y)) dy`. -/
def value (T : ℝ → ℝ) : ℝ := ∫ y in Ioo (0 : ℝ) 1, (1 - y) * T (photonVar y)

/-- **The spectral form for `0 < ε ≤ 1`.** -/
def SpectralForm (Pol : Params → Ct → Current) : Prop :=
  ∀ (X : Params) (D : Ct), Physical X → lower X D → HasSpectrum X 1 (Pol X D)

/-- **The limit `ε → 0+` at spacelike momentum.** Only one component is needed: at the momentum
`(0, √K, 0, 0)` the component `2 2`, transverse to it, tends to `(α/π)³ K R(K / m²)`. For a
transverse tensor `(k² g - k k) Π(k²)` this says that `Π` tends to `(α/π)³ R(k² / m²)`. -/
def EuclideanLimit (Pol : Params → Ct → Current) (R : Params → ℝ → ℝ) : Prop :=
  ∀ (X : Params) (D : Ct), Physical X → lower X D → ∀ K : ℝ, 0 < K →
    Tendsto (fun ε => Pol X D ε (spVec K) 2 2) (𝓝[>] 0)
      (𝓝 ((X.e ^ 6 / (64 * π ^ 6) * R X (K / X.m ^ 2) * K : ℝ) : ℂ))

/-- The regulators of `X` with the photon mass `a` and the photon cutoff `b`. -/
abbrev withPhoton (X : Params) (a b : ℝ) : Params := { X with mγ := a, Λ := b }

/-- **The photon regulators at fixed fermion regulators.** For photon masses below and cutoffs above
the electron mass, `R` is continuous in `s` and bounded by `C (1 + s) ^ r` with `r < 2`, uniformly
in the photon regulators, and it tends to `S`. The constants may depend on the fermion
regulators. -/
def PhotonLimit (R S : Params → ℝ → ℝ) : Prop :=
  ∀ X : Params, Regulated X → ∃ C r : ℝ, r < 2 ∧
    (∀ a b, 0 < a → a < X.m → X.m < b → ContinuousOn (R (withPhoton X a b)) (Ioi 0) ∧
      ∀ s, 0 < s → |R (withPhoton X a b) s| ≤ C * (1 + s) ^ r) ∧
    ∀ s, 0 < s → Tendsto (fun p : ℝ × ℝ => R (withPhoton X p.1 p.2) s) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (S X s))

/-- **The fermion regulators.** `S` is bounded by `C (1 + s) ^ r` with `r < 2`, uniformly in the
fermion regulators, and tends to `T`. -/
def FermionLimit (S : Params → ℝ → ℝ) (T : ℝ → ℝ) : Prop :=
  (∃ C r : ℝ, r < 2 ∧ ∀ᶠ X in DressedLoop.fermionRemoval, ∀ s, 0 < s →
    |S X s| ≤ C * (1 + s) ^ r) ∧
  ∀ s, 0 < s → Tendsto (fun X => S X s) DressedLoop.fermionRemoval (𝓝 (T s))

end

end QED.FourLoop.Nested

end
