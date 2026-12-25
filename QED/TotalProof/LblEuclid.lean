/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPauliValue
public import QED.ThreeLoopD.SetDTraceCovNumerator
public import QED.TotalProof.LblMaster

/-!
# The Euclidean form of the light-by-light value at fixed photon regulators

Definitions for the statement `LblEuclidForm`: the value `sdPauliFlavour 1 m μ Λ 1` (electron mass
`m`, loop mass `1`, charge `1`) is an absolutely convergent integral over two Euclidean photon
momenta `k₁, k₃ ∈ ℝ⁴`. The three photons carry `k₁`, `k₃ - k₁` and `-k₃` into the electron line,
whose external momentum at rest is `restE m = (-i m, 0, 0, 0)` in Euclidean components.

* `gammaE`: Euclidean gamma matrices, `γ_μ γ_ν + γ_ν γ_μ = -2 δ_μν`;
* `electronLine`: the electron line with its two propagators and the Pauli projector;
* `loopTensor`: the closed loop of mass `1` with the derivative insertion at zero external
  momentum, as an integral over the Feynman parameters `x, y` of the lines `L + k₁`, `L + k₃`.

The loop is a sum over the six orders `σ` of the photons and the slots `j` which carry the external
momentum. A term is a trace of five propagators. After the shift of the loop momentum, `loopNum₀`,
`loopNum₂` and `loopNum₄` are the parts of degree zero, two and four in the loop momentum, with the
Euclidean contractions carried out.

These are definitions only.
-/

@[expose] public section

open MeasureTheory Matrix Complex
open QED.ThreeLoopD.SetDTrace
open QED.ChainProof.SetDPauli (sdPauliFlavour)

namespace QED.TotalProof.Lbl

/-! ### Euclidean Dirac matrices -/

/-- The Euclidean gamma matrices: `-i γ⁰` and the spatial `γᵏ`. -/
noncomputable def gammaE (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  if μ = 0 then (-I) • Dirac.gamma 0 else Dirac.gamma μ

/-- The Euclidean slash of a complex vector. -/
noncomputable def slashE (v : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ := ∑ μ, v μ • gammaE μ

/-- The numerator `M - v̸` of a propagator. -/
noncomputable def numE (M : ℝ) (v : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (M : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - slashE v

/-- The complex vector with the given real components. -/
def castE (k : Fin 4 → ℝ) : Fin 4 → ℂ := fun μ => (k μ : ℂ)

/-- The Euclidean square. -/
def sqE (k : Fin 4 → ℝ) : ℝ := ∑ μ, k μ ^ 2

/-! ### The electron line -/

/-- The rest momentum in Euclidean components. -/
noncomputable def restE (m : ℝ) : Fin 4 → ℂ := ![-(I * m), 0, 0, 0]

/-- The Pauli projector `(m - p̸) [γ_ρ, γ_u] (m - p̸)`. -/
noncomputable def pauliE (m : ℝ) (u ρ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  numE m (restE m) * (gammaE ρ * gammaE u - gammaE u * gammaE ρ) * numE m (restE m)

/-- The electron denominator `(p - k)² + m² = k² + 2 i m k₀`. -/
noncomputable def electronDen (m : ℝ) (k : Fin 4 → ℝ) : ℂ := (sqE k : ℂ) + 2 * I * m * k 0

/-- The projected electron line with the photon indices `a`. -/
noncomputable def electronLine (m : ℝ) (k₁ k₃ : Fin 4 → ℝ) (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ℂ :=
  trace (gammaE (a 0) * numE m (restE m - castE k₁) * gammaE (a 1) *
      numE m (restE m - castE k₃) * gammaE (a 2) * pauliE m u ρ) /
    (electronDen m k₁ * electronDen m k₃)

/-! ### The closed loop -/

/-- The trace of five vertices and five propagator numerators. -/
noncomputable def loopWord (H S : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  trace (H 0 * S 0 * H 1 * S 1 * H 2 * S 2 * H 3 * S 3 * H 4 * S 4)

/-- The loop line in each place of the word; the line of slot `j` occurs twice. -/
def loopLine (σ : Fin 6) (j : Fin 4) (i : Fin 5) : Fin 3 := sdTraceLoopOrder σ (j.predAbove i)

/-- The vertices of the word: the external one, the three photons in the order `σ`, and the
derivative insertion `ρ` between the two copies of the line of slot `j`. -/
noncomputable def loopVertex (σ : Fin 6) (j : Fin 4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Fin 5 → Matrix (Fin 4) (Fin 4) ℂ :=
  Fin.insertNth (α := fun _ => Matrix (Fin 4) (Fin 4) ℂ) j.succ (gammaE ρ)
    ![gammaE u, gammaE (a (sdTracePhotonOrder σ 0)), gammaE (a (sdTracePhotonOrder σ 1)),
      gammaE (a (sdTracePhotonOrder σ 2))]

/-- The numerators of the three loop lines `L`, `L + k₁`, `L + k₃` at `L = -(x k₁ + y k₃)`. -/
noncomputable def loopNumerator (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ) (q : Fin 3) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  numE 1 (castE ((![0, k₁, k₃] : Fin 3 → Fin 4 → ℝ) q - x • k₁ - y • k₃))

/-- The part of degree zero in the loop momentum. -/
noncomputable def loopNum₀ (H S : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) : ℂ := loopWord H S

/-- The part of degree two: one contracted pair of propagators. -/
noncomputable def loopNum₂ (H S : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, ∑ ν : Fin 4,
    loopWord H (Function.update (Function.update S i (gammaE ν)) j (gammaE ν))

/-- The part of degree four: two disjoint contracted pairs. -/
noncomputable def loopNum₄ (H S : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  ∑ i : Fin 5, ∑ j ∈ Finset.Ioi i, ∑ h ∈ Finset.Ioi i, ∑ l ∈ Finset.Ioi h,
    if h ≠ j ∧ l ≠ j then ∑ ν : Fin 4, ∑ τ : Fin 4,
      loopWord H (Function.update (Function.update (Function.update (Function.update S
        i (gammaE ν)) j (gammaE ν)) h (gammaE τ)) l (gammaE τ))
    else 0

/-- The multiplicity of a loop line in the word. -/
def loopMult (σ : Fin 6) (j : Fin 4) (q : Fin 3) : ℕ :=
  (Finset.univ.filter fun i => loopLine σ j i = q).card

/-- The Feynman weight `∏ x_q ^ (n_q - 1) / (n_q - 1)!` with `x₀ = 1 - x - y`. -/
noncomputable def loopWeight (σ : Fin 6) (j : Fin 4) (x y : ℝ) : ℝ :=
  ∏ q : Fin 3, (![1 - x - y, x, y] : Fin 3 → ℝ) q ^ (loopMult σ j q - 1) /
    ((loopMult σ j q - 1).factorial : ℝ)

/-- The Feynman denominator `1 + x y (k₃ - k₁)² + x (1 - x - y) k₁² + y (1 - x - y) k₃²`. -/
noncomputable def loopDen (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ) : ℝ :=
  denA (sqE (k₃ - k₁)) (sqE k₁) (sqE k₃) x y

/-- One term of the loop at fixed Feynman parameters. -/
noncomputable def loopTerm (σ : Fin 6) (j : Fin 4) (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ℂ :=
  let H := loopVertex σ j a u ρ
  let S := fun i => loopNumerator k₁ k₃ x y (loopLine σ j i)
  let D : ℂ := (loopDen k₁ k₃ x y : ℂ)
  (loopWeight σ j x y : ℂ) *
    (2 * loopNum₀ H S / D ^ 3 + loopNum₂ H S / (2 * D ^ 2) + loopNum₄ H S / (4 * D))

/-- The loop at fixed Feynman parameters: all orders and all slots with the external momentum. -/
noncomputable def loopParam (k₁ k₃ : Fin 4 → ℝ) (x y : ℝ) (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ℂ :=
  ∑ σ : Fin 6, sdTraceRouteSign σ *
    ((sdTraceActiveSlots σ).map fun j => loopTerm σ j k₁ k₃ x y a u ρ).sum

/-- The closed loop after the loop momentum integral, divided by `π²`. -/
noncomputable def loopTensor (k₁ k₃ : Fin 4 → ℝ) (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ℂ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), loopParam k₁ k₃ x y a u ρ

/-! ### The integral -/

/-- The regulated photon propagator as a function of `s = Q²`. -/
noncomputable def photonE (μ Λ s : ℝ) : ℝ := 1 / (s + μ ^ 2) - 1 / (s + Λ ^ 2)

/-- The electron line contracted with the closed loop. -/
noncomputable def euclidContraction (m : ℝ) (k₁ k₃ : Fin 4 → ℝ) : ℂ :=
  ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4,
    electronLine m k₁ k₃ a u ρ * loopTensor k₁ k₃ a u ρ

/-- The integrand of the Euclidean form at photon regulators `μ, Λ`. -/
noncomputable def euclidIntegrand (m μ Λ : ℝ) (k : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  photonE μ Λ (sqE k.1) * photonE μ Λ (sqE (k.2 - k.1)) * photonE μ Λ (sqE k.2) *
    (euclidContraction m k.1 k.2).re

/-- The Euclidean form of the light-by-light value at fixed photon regulators. -/
def LblEuclidForm : Prop :=
  ∀ m μ Λ : ℝ, 0 < m → 0 < μ → μ ≤ Λ →
    Integrable (euclidIntegrand m μ Λ) ∧
      sdPauliFlavour 1 m μ Λ 1 =
        -(1 / (3072 * Real.pi ^ 4 * m)) * ∫ k, euclidIntegrand m μ Λ k

end QED.TotalProof.Lbl

end
