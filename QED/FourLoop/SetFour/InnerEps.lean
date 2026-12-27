/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtProjContour
public import QED.FourLoop.SetFour.GraphHost
public import QED.FourLoop.SetFour.InnerLine

/-!
# Group IV(d): the integrand at a positive prescription

The amplitude `amplitudeIVd` has four loop momenta. This file defines its integrand after the loop
momentum of the closed loop is integrated, at the prescription `ε` and at complex energies.

* `toE`, `realE`: Minkowski momenta in Euclidean components, `k₀ = -i k⁰`;
* `lineAt`: the open line with the external vertex on each of its three lines;
* `ringSumAt`: the integrand of the loop momentum, all orders and all masses;
* `boxAt`: the loop after its integral, over the Feynman parameters;
* `outerKer`, `front`: the integrand of the three outer momenta and the constant in front;
* `limitVertex`: the integral on the path with the energies `i τ + c`, at the prescription zero.

These are definitions only.
-/

@[expose] public section

open Complex MeasureTheory Matrix
open QED.TotalProof.Lbl (gammaE numE)
open QED.WickModel (Params)
open QED.OrderNine

namespace QED.FourLoop.InnerLight

/-! ### The integrand -/

/-- Minkowski components as Euclidean ones: the energy is multiplied by `-i`. -/
noncomputable def toE (v : Fin 4 → ℂ) : Fin 4 → ℂ := Fin.cons (-I * v 0) fun k => v k.succ

/-- A real momentum in Euclidean components. -/
noncomputable def realE (v : Fin 4 → ℝ) : Fin 4 → ℂ := toE fun μ => (v μ : ℂ)

/-- The electron propagator of mass `M` with the constant `s` in the denominator. -/
noncomputable def propAt (M : ℝ) (s : ℂ) (v : Fin 4 → ℂ) : Spin := (sqC v + s)⁻¹ • numE M v

/-- The photon propagators at the prescription `ε`. -/
noncomputable def photonAt (μ Λ ε : ℝ) (s : ℂ) : ℂ :=
  (s + ((μ ^ 2 : ℝ) - ε * I))⁻¹ - (s + ((Λ ^ 2 : ℝ) - ε * I))⁻¹

/-- The open line between `P` and `P'`, with the external vertex on each of the three lines. -/
noncomputable def lineAt (m : ℝ) (s : ℂ) (P' P : Fin 4 → ℂ) (z : Fin 3 → Fin 4 → ℂ)
    (ν : Fin 4 → Fin 4) (μ : Fin 4) : Spin :=
  ∑ j, lineWord ν fun i =>
    if i < j then propAt m s (P' - z i)
    else if j < i then propAt m s (P - z i)
    else propAt m s (P' - z j) * Dirac.gamma μ * propAt m s (P - z j)

/-- The integrand of the loop momentum at the prescription `ε`: all orders and all masses. -/
noncomputable def ringSumAt (X : Params) (ε : ℝ) (k : Fin 4 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4)
    (q : Fin 4 → ℂ) : ℂ :=
  ∑ f, ((flavors X).coeff f : ℂ) * ∑ σ : Equiv.Perm (Fin 3),
    ringWord (fun j => gammaE (ν (order σ j))) fun j =>
      propAt ((flavors X).mass f) (((flavors X).mass f ^ 2 : ℝ) - ε * I) (q + ringMom (order σ) k j)

/-- One order of the loop of mass `M` with the constant `s` in the denominator. -/
noncomputable def ringTermAt (M : ℝ) (s : ℂ) (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ)
    (ν : Fin 4 → Fin 4) (x : Fin 4 → ℝ) : ℂ :=
  let H := fun j => gammaE (ν (o j))
  let S := fun j => numE M (ringMom o k j - ringMean o k x)
  let D := s - 1 + ringDen o k x
  ringWord H S / D ^ 2 + ringWord₂ H S / (2 * D) - Complex.log D / 4 * ringWord₄ H

/-- The loop at the prescription `ε`: all masses, integrated over the Feynman parameters. There is
no subtraction, because the coefficients of the masses have the sum zero. -/
noncomputable def boxAt (X : Params) (ε : ℝ) (k : Fin 4 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4) : ℂ :=
  ∑ f, ((flavors X).coeff f : ℂ) * ∫ x in simplex, ∑ σ : Equiv.Perm (Fin 3),
    ringTermAt ((flavors X).mass f) (((flavors X).mass f ^ 2 : ℝ) - ε * I) (order σ) k ν (weights x)

/-- The partial sums `k₀`, `k₀ + k₁`, `k₀ + k₁ + k₂` of the photon momenta. -/
def partialSums (ℓ : Fin 3 → Fin 4 → ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![ℓ 0, ℓ 0 + ℓ 1, ℓ 0 + ℓ 1 + ℓ 2]

/-- The integrand after the loop integral, at the complex momenta `w` of the three lines. -/
noncomputable def outerKer (X : Params) (ε : ℝ) (w : Fin 3 → Fin 4 → ℂ) (P' P : Fin 4 → ℝ)
    (μ : Fin 4) : Spin :=
  let z := fun j => toE (w j)
  ∑ ν : Fin 4 → Fin 4, ((∏ j, photonAt X.mγ X.Λ ε (sqC (photon z j))) * boxAt X ε (photon z) ν) •
    lineAt X.m ((X.m ^ 2 : ℝ) - ε * I) (realE P') (realE P) z ν μ

/-- The constant in front: `-i e⁹ / (2π)¹⁶` from the vertices, the closed loop and the four loop
integrals, `i π²` from the loop, `1 / i` from the amplitude. -/
noncomputable def front (X : Params) : ℂ := -(I * (X.e : ℂ) ^ 9 * Real.pi ^ 2 / (2 * Real.pi) ^ 16)

/-- The integral of the outer momenta at the prescription zero, with the energies `i τ + c`. -/
noncomputable def limitVertex (X : Params) (c : Fin 3 → ℝ) (p' p : Fin 4 → ℝ) (μ : Fin 4) : Spin :=
  Matrix.of fun α β => front X * (I ^ 3 * ∫ ℓ : Fin 3 → Fin 4 → ℝ,
    outerKer X 0 (ChainProof.SetECtProj.shiftPt I c ℓ) p' p μ α β)

end QED.FourLoop.InnerLight

end
