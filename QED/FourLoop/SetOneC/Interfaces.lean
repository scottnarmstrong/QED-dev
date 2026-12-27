/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Results.GroupLimitC
public import QED.FourLoop.SetTwo.DistinctWeight
public import QED.FourLoop.Statement.KsIntegrated
public import QED.ChainProof.SetAKSKDRed

/-!
# Group I(c): definitions and interface statements

The propositions `...Statement` below are the interfaces between the parts of the proof. Each is
proved in another file of this directory, and its docstring says where. The file
`QED.FourLoop.SetOneC.Assembly` proves that the statements of the first group together give the
value of `dressedVertex`, and `QED.FourLoop.SetOneC.GroupTheorem` applies this to their proofs.

Units: masses are divided by the electron mass, `s` is the Euclidean momentum squared, `u` is the
squared mass of the inner photon, and `T = 4 / v ^ 4` with `v ∈ (0, 1)` is the squared mass of the
electron pair in the inner bubble.

* `twoLoopDensity X s u`: the density in `u` of the two-loop vacuum polarization with inner photon
  `1 / (k² + u)²`, minus its value at `s = 0`, for the electron with its two Pauli-Villars copies.
* `innerPairing f a b T`: the inner photon `k⁴ D(k²)² / (k² + T)`, `D` the regulated propagator with
  squared masses `a` and `b`, paired with a density whose derivative is `f`.
* `regulatedPol`, `decoupledPol`, `dressedPol`: the dressed polarization at all regulators, after
  the photon regulators are removed, and after all regulators are removed.
* `coefficientIc`: the coefficient of group I(c).
-/

@[expose] public section

open Filter Topology MeasureTheory Set QED.WickModel QED.OrderNine QED.ChainProof.SetAKS
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Dispersion (Current HasSpectrum)
open QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct (density)
open QED.ChainPilot.Same.Folded (profile mass)
open QED.Integration.Feynman (simplexSet simplexPoint)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.TwoLoop.VPHalfAtAssembly (vpT)
open scoped Real

namespace QED.FourLoop.DressedLoop

noncomputable section

/-! ### The inner photon -/

/-- The integral of `f` over the segment or triangle spanned by three squared masses: `∫ f(x λ₀ + y
λ₁ + z λ₂)` over the simplex `λ₀ + λ₁ + λ₂ = 1`, of total mass `1/2`. It pairs a density with
derivative `f` with `-1 / ((k² + x) (k² + y) (k² + z))`. -/
def knots (f : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  ∫ l in simplexSet 2, f (x * simplexPoint l 0 + y * simplexPoint l 1 + z * simplexPoint l 2)

/-- **The regulated inner photon with one electron pair of squared mass `T`**, paired with a density
whose derivative is `f`. The photon factor is
`(b / (k² + b) - a / (k² + a))² / (k² + T) = k⁴ D(k²)² / (k² + T)`. -/
def innerPairing (f : ℝ → ℝ) (a b T : ℝ) : ℝ :=
  -(b ^ 2 * knots f b b T - 2 * a * b * knots f a b T + a ^ 2 * knots f a a T)

/-! ### The two-loop density -/

/-- **The two-loop density at the fermion regulators of `X`**, minus its value at `s = 0`, in units
of the electron mass and of `(α/π)²`. It does not depend on the photon regulators. -/
def twoLoopDensity (X : Params) (s u : ℝ) : ℝ :=
  16 * π ^ 4 / X.e ^ 4 * X.m ^ 2 *
    (GradedProof.RPi4.qDens (flavors X) Graded.leptonRep X.e X.m (ksDTilt (X.m ^ 2 * s))
        (X.m ^ 2 * s) (X.m ^ 2 * u) -
      GradedProof.RPi4.qDens (flavors X) Graded.leptonRep X.e X.m (ksDTilt 0) 0 (X.m ^ 2 * u)).re

/-- The derivative of `twoLoopDensity` in the squared photon mass. -/
def densitySlope (X : Params) (s : ℝ) : ℝ → ℝ := deriv (twoLoopDensity X s)

/-- **The dressed polarization at fixed regulators**, in units of `(α/π)³`. -/
def regulatedPol (X : Params) (s : ℝ) : ℝ :=
  ∫ v, density X v *
    innerPairing (densitySlope X s) (X.mγ ^ 2 / X.m ^ 2) (X.Λ ^ 2 / X.m ^ 2) (mass v) ∂QFT.Corner.μ

/-- **The dressed polarization without photon regulators**, at fixed fermion regulators. -/
def decoupledPol (X : Params) (s : ℝ) : ℝ :=
  ∫ v, density X v * (∫ u in Ioi (mass v), twoLoopDensity X s u) ∂QFT.Corner.μ

/-! ### The coefficient -/

/-- The self-energy class of the two-loop density for one flavour of mass `1`, minus its value at
`s = 0`. -/
def unitNestA (s u : ℝ) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, x⁻¹ * ∫ y in simplexSet 2,
    (ksDGA 1 u x s (simplexPoint y) - ksDGA 1 u x 0 (simplexPoint y))

/-- The vertex class of the two-loop density for one flavour of mass `1`, minus its value at
`s = 0`. -/
def unitNestB (s u : ℝ) : ℝ :=
  ∫ q in simplexSet 2, (1 - simplexPoint q 2)⁻¹ * ∫ y in simplexSet 2,
    (ksDGB 1 u (simplexPoint q) s (simplexPoint y) - ksDGB 1 u (simplexPoint q) 0 (simplexPoint y))

/-- The two diagram classes of the two-loop density for one flavour of mass `1`. -/
def unitClasses (s u : ℝ) : ℝ := (2 * unitNestA s u + unitNestB s u) / 16

/-- The density in the squared photon mass of the on-shell mass counterterm, at mass `1`. -/
def massShare (u : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, (1 - x ^ 2) / (x ^ 2 + (1 - x) * u)

/-- **The two-loop density of the electron without regulators**, with its on-shell mass counterterm,
minus its value at `s = 0`. -/
def unitDensity (s u : ℝ) : ℝ := unitClasses s u - massShare u * ksDm s / 2

/-- **The dressed polarization without regulators**, in units of `(α/π)³`. -/
def dressedPol (s : ℝ) : ℝ :=
  ∫ v, 4 / v * profile 1 v * (∫ u in Ioi (mass v), unitDensity s u) ∂QFT.Corner.μ

/-- **The coefficient of group I(c)**, as an explicit integral. -/
def coefficientIc : ℝ := ∫ y in Ioo (0 : ℝ) 1, (1 - y) * dressedPol (photonVar y)

/-! ### The nested form -/

/-- **The dressed polarization with its counterterms**, at fixed `ε`: the graphs of the photon
condition in `IsDressedVPShareOnShell`, at the counterterm share. -/
def dressedPolarization (X : Params) (D : Ct) : Current := fun ε k =>
  vacuumPolarizationSelPart { X with ε } (flavors X) (withPhotonShare D (dressedShare X D))
    (fun C g => IsOnePI C ∧ (IsDressedPolarization C g ∨ IsPolarizationInsertion C g)) 3 k

/-- **The photon function of group I(c)** at fixed regulators. -/
def photonFunction (X : Params) (K : ℝ) : ℝ :=
  if 0 < K then X.e ^ 6 / (64 * π ^ 6) * regulatedPol X (K / X.m ^ 2) * K * photonD X.mγ X.Λ K ^ 2
  else 0

/-! ### Interface statements used by the assembly -/

/-- **Statement N1**: for physical parameters `X`, counterterms `D` with `lower X D` and momenta
`p'`, `p` with `IsPairQ X.m p' p`, for all sufficiently small `ε > 0`, group I(c) with its
insertions is the one-loop vertex whose photon carries the dressed polarization. How small `ε` has
to be may depend on `X`, `D`, `p'` and `p`. This is proved by `Nest.nestedVertex_of_spectrum`,
applied to `spectrumStatement`. -/
def NestedVertexStatement : Prop :=
  ∀ (X : Params) (D : Ct), Physical X → lower X D → ∀ p' p, ChainProof.IsPairQ X.m p' p →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), dressedVertex X D p' p ε =
      ChainPilot.Dispersion.vertex X
        (ChainPilot.Dispersion.dressed X (dressedPolarization X D)) p' p ε

/-- **Statement N2**: the dressed polarization has a spectral representation for `0 < ε ≤ 1`. This
is proved as `spectrumStatement`. -/
def SpectrumStatement : Prop :=
  ∀ (X : Params) (D : Ct), Physical X → lower X D → HasSpectrum X 1 (dressedPolarization X D)

/-- **Statement N3**: at spacelike momentum the dressed polarization tends to the transverse tensor
with form factor `regulatedPol`. This is proved as
`PolarizationValue.polarizationValueStatement`. -/
def PolarizationValueStatement : Prop :=
  ∀ (X : Params) (D : Ct), Physical X → lower X D → ∀ k : Fin 4 → ℝ, 0 < Minkowski.dot k k →
    ∀ μ ν : Fin 4, Tendsto (fun ε => dressedPolarization X D ε k μ ν) (𝓝[>] 0)
      (𝓝 (vpT ((X.e ^ 6 / (64 * π ^ 6) *
        regulatedPol X (Minkowski.dot k k / X.m ^ 2) : ℝ) : ℂ) 0 k μ ν))

/-- **Statement D**: at fixed fermion regulators the two-loop density is differentiable in `u`,
vanishes at infinity, and its derivative is continuous and bounded by
`K (1 + s) ^ r u ^ (-2 - β)` with `r < 2` and `0 < β < 1`. The constants may depend on the
regulators. This is proved as `slope_statement`. -/
def SlopeStatement : Prop :=
  ∀ X : Params, Regulated X →
    ContinuousOn (fun p : ℝ × ℝ => densitySlope X p.1 p.2) (Ici 0 ×ˢ Ioi 0) ∧
    (∀ s, 0 ≤ s → (∀ u, 0 < u → DifferentiableAt ℝ (twoLoopDensity X s) u) ∧
      Tendsto (twoLoopDensity X s) atTop (𝓝 0)) ∧
    ∃ K r β : ℝ, 0 ≤ K ∧ r < 2 ∧ 0 < β ∧ β < 1 ∧ ∀ s u, 0 ≤ s → 0 < u →
      |densitySlope X s u| ≤ K * (1 + s) ^ r * u ^ (-2 - β)

/-- **Statement P**: a statement of real analysis about the regulated inner photon. The pairing is
bounded by `C K T ^ (-β)`, uniformly in the photon regulators, and tends to the integral of the
density over `(T, ∞)`. This is proved as `pairing_statement`. -/
def PairingStatement : Prop :=
  ∀ β : ℝ, 0 < β → β < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ (F f : ℝ → ℝ) (K : ℝ), 0 ≤ K →
    (∀ u, 0 < u → HasDerivAt F (f u) u) → Tendsto F atTop (𝓝 0) → ContinuousOn f (Ioi 0) →
    (∀ u, 0 < u → |f u| ≤ K * u ^ (-2 - β)) → ∀ T, 4 ≤ T →
      (∀ a b, 0 < a → a ≤ 1 → 1 ≤ b → |innerPairing f a b T| ≤ C * K * T ^ (-β)) ∧
      Tendsto (fun p : ℝ × ℝ => innerPairing f p.1 p.2 T) (𝓝[>] 0 ×ˢ atTop)
        (𝓝 (∫ u in Ioi T, F u))

/-- The filter of fermion regulators tending to infinity. -/
def fermionRemoval : Filter Params :=
  comap (fun X : Params => min (X.M₁ / X.m) (X.M₂ / X.m)) atTop ⊓ 𝓟 {X | Regulated X}

/-- **Statement H**: when the photon regulators are gone, the dressed polarization is bounded by
`C (1 + s) ^ r` with `r < 2`, uniformly in the fermion regulators, and converges pointwise to the
one without regulators. This is proved as `decoupling_statement`. -/
def DecouplingStatement : Prop :=
  (∃ C r : ℝ, r < 2 ∧ ∀ᶠ X in fermionRemoval, ∀ s, 0 ≤ s → |decoupledPol X s| ≤ C * (1 + s) ^ r) ∧
    ∀ s, 0 ≤ s → Tendsto (fun X => decoupledPol X s) fermionRemoval (𝓝 (dressedPol s))

/-! ### Interface statements for the two density statements

Statements D and H follow from the three statements below: `Flavour.slopeStatement_of` gives D
from F and G, and `decoupling_of` gives H from F, G and B. -/

/-- **Statement F**: the two-loop density at the fermion regulators of `X` is the signed sum over
the flavours of `unitClasses` rescaled to their masses, minus the mass counterterm of the electron,
which the Pauli-Villars copies share. This is proved as `Flavour.flavourStatement`. -/
def FlavourStatement : Prop :=
  ∀ X : Params, Regulated X → ∀ s u, 0 ≤ s → 0 < u →
    let x := X.M₁ ^ 2 / X.m ^ 2
    let y := X.M₂ ^ 2 / X.m ^ 2
    twoLoopDensity X s u =
      unitClasses s u + X.c₁ * (unitClasses (s / x) (u / x) / x) +
          X.c₂ * (unitClasses (s / y) (u / y) / y) -
        massShare u * (ksDm s + X.c₁ * ksDm (s / x) + X.c₂ * ksDm (s / y)) / 2

/-- **Statement G**: the estimates for the one-flavour density. The derivative in `s` is bounded by
`C u ^ (-1 - β)` and the mixed derivative by `C u ^ (-2 - β)`, uniformly in `s ≥ 0` and `u > 0`.
This is proved as `unitBound`. -/
def UnitBoundStatement : Prop :=
  ∃ C β : ℝ, 0 < β ∧ β < 1 ∧ ∃ g h : ℝ → ℝ → ℝ,
    ContinuousOn (Function.uncurry g) (Ici 0 ×ˢ Ioi 0) ∧
    ContinuousOn (Function.uncurry h) (Ici 0 ×ˢ Ioi 0) ∧
    ∀ s u, 0 ≤ s → 0 < u →
      HasDerivWithinAt (fun s => unitDensity s u) (g s u) (Ici 0) s ∧
      HasDerivAt (g s) (h s u) u ∧
      |g s u| ≤ C * u ^ (-1 - β) ∧ |h s u| ≤ C * u ^ (-2 - β)

/-- **Statement B**: the weight of the inner bubble converges to the one without regulators, with
the weight `T ^ (-β)`. This is proved as `bubble_statement`. -/
def BubbleStatement : Prop :=
  ∀ β : ℝ, 0 < β → β < 1 → Tendsto
    (fun X => ∫ v, |density X v - 4 / v * profile 1 v| * mass v ^ (-β) ∂QFT.Corner.μ)
    fermionRemoval (𝓝 0)

end

end QED.FourLoop.DressedLoop

end
