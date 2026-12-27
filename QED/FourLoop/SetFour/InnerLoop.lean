/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblEuclid

/-!
# Group IV(d): the closed loop

Group IV(d) consists of the diagrams with a light-by-light loop inside the open line. This file
defines the loop of electron mass `1` with four photons in Euclidean momenta.

* `ringTerm`: one order of the photons after the loop momentum integral, at fixed Feynman
  parameters, divided by `π²`;
* `box`: the light-by-light tensor, the sum over the six orders minus its value at vanishing
  momenta, integrated over the Feynman parameters;
* `Tame`: the complex momenta at which the tensor is used;
* `ringSum`: the integrand of the loop momentum with three masses.

These are definitions only.
-/

@[expose] public section

open Complex MeasureTheory Matrix
open QED.TotalProof.Lbl (gammaE numE castE)

namespace QED.FourLoop.InnerLight

/-- Spin matrices. -/
abbrev Spin := Matrix (Fin 4) (Fin 4) ℂ

/-- The complex Euclidean square `∑ v_μ²`. -/
def sqC (v : Fin 4 → ℂ) : ℂ := ∑ μ, v μ ^ 2

/-! ### The closed loop: the box with its value at zero momenta subtracted -/

/-- The four photon momenta which enter the open line at its four vertices, from the output to the
input. The lines between them have the momenta `p - z 0`, `p - z 1`, `p - z 2`. -/
def photon (z : Fin 3 → Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ := ![z 0, z 1 - z 0, z 2 - z 1, -z 2]

/-- The word `γ S₀ γ S₁ γ S₂ γ S₃` of the loop. -/
noncomputable def ringWord (H S : Fin 4 → Spin) : ℂ :=
  trace (H 0 * S 0 * H 1 * S 1 * H 2 * S 2 * H 3 * S 3)

/-- The words with one contracted pair of propagators. -/
noncomputable def ringWord₂ (H S : Fin 4 → Spin) : ℂ :=
  ∑ i : Fin 4, ∑ j ∈ Finset.Ioi i, ∑ ν : Fin 4,
    ringWord H (Function.update (Function.update S i (gammaE ν)) j (gammaE ν))

/-- The words with two contracted pairs of propagators. -/
noncomputable def ringWord₄ (H : Fin 4 → Spin) : ℂ :=
  ∑ ν : Fin 4, ∑ τ : Fin 4,
    (ringWord H ![gammaE ν, gammaE ν, gammaE τ, gammaE τ] +
      ringWord H ![gammaE ν, gammaE τ, gammaE ν, gammaE τ] +
      ringWord H ![gammaE ν, gammaE τ, gammaE τ, gammaE ν])

/-- The momentum of the line `j` of the loop, without the loop momentum. The photons `k` leave the
loop at the vertices `0, 1, 2, 3` in the order `o`. The line `j` goes from the vertex `j + 1` to
the vertex `j`, so the photons `o s` with `s > j` have left before. -/
def ringMom (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (j : Fin 4) : Fin 4 → ℂ :=
  -∑ s ∈ Finset.Ioi j, k (o s)

/-- The mean of the four line momenta with the Feynman parameters `x`. -/
def ringMean (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (x : Fin 4 → ℝ) : Fin 4 → ℂ :=
  ∑ j, (x j : ℂ) • ringMom o k j

/-- The Feynman denominator `1 + ∑ x_j w_j² - (∑ x_j w_j)²`. -/
def ringDen (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  1 + ∑ j, (x j : ℂ) * sqC (ringMom o k j) - sqC (ringMean o k x)

/-- One order of the loop of mass `1` at fixed Feynman parameters, divided by `π²`. The constant
which the logarithm leaves open cancels in the sum over the orders. -/
noncomputable def ringTerm (o : Fin 4 → Fin 4) (k : Fin 4 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4)
    (x : Fin 4 → ℝ) : ℂ :=
  let H := fun j => gammaE (ν (o j))
  let S := fun j => numE 1 (ringMom o k j - ringMean o k x)
  let D := ringDen o k x
  ringWord H S / D ^ 2 + ringWord₂ H S / (2 * D) - Complex.log D / 4 * ringWord₄ H

/-- The six orders: the photon `0`, then the photons `1, 2, 3` permuted. -/
def order (σ : Equiv.Perm (Fin 3)) : Fin 4 → Fin 4 := Fin.cons 0 fun j => (σ j).succ

/-- The simplex of three Feynman parameters. The fourth one is `1 - x 0 - x 1 - x 2`. -/
def simplex : Set (Fin 3 → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- The four Feynman parameters. -/
def weights (x : Fin 3 → ℝ) : Fin 4 → ℝ := Fin.cons (1 - ∑ i, x i) x

/-- **The light-by-light tensor** of the four photon momenta `k` with the indices `ν`: the sum over
the six orders, minus its value at vanishing momenta. -/
noncomputable def box (k : Fin 4 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4) : ℂ :=
  ∫ x in simplex, ∑ σ : Equiv.Perm (Fin 3),
    (ringTerm (order σ) k ν (weights x) - ringTerm (order σ) 0 ν (weights x))

/-! ### The admissible complex momenta -/

/-- The momenta sum to zero and only their energies are complex. The imaginary part of one energy
is at most half of the spatial part, and that of the sum of two energies at most `1`. For the sum of
the photons `0` and `2` on the shifted path of the integral the imaginary part need not be smaller
than the spatial part, and the mass of the loop is needed. -/
def Tame (k : Fin 4 → Fin 4 → ℂ) : Prop :=
  ∑ j, k j = 0 ∧ (∀ j, ∀ l : Fin 3, (k j l.succ).im = 0) ∧
    (∀ j, |(k j 0).im| ≤ 1 / 2 * √(∑ l : Fin 3, (k j l.succ).re ^ 2)) ∧
    ∀ i j, i ≠ j → |(k i 0 + k j 0).im| ≤ 1

/-- The real part of the momenta. -/
def realPart (k : Fin 4 → Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ := fun j μ => ((k j μ).re : ℂ)

/-! ### The loop momentum -/

/-- The integrand of the loop momentum `q`: three masses `M` with the weights `c`, six orders. -/
noncomputable def ringSum (c M : Fin 3 → ℝ) (k : Fin 4 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4)
    (q : Fin 4 → ℝ) : ℂ :=
  ∑ f, (c f : ℂ) * ∑ σ : Equiv.Perm (Fin 3), ringWord (fun j => gammaE (ν (order σ j))) fun j =>
    (sqC (castE q + ringMom (order σ) k j) + (M f : ℂ) ^ 2)⁻¹ •
      numE (M f) (castE q + ringMom (order σ) k j)

end QED.FourLoop.InnerLight

end
