/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECertF3jData0
public import QED.ThreeLoopE.SetEF3jTable
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The parametric data of the family f3j

The family f3j (the triple rainbow) has the photon lines `0, 1, 2` and the electron lines
`3, 4, 5`, with the powers `ν = (1, 1, 1, 3, 3, 2)` (`jNu`) after the labels of
`QED.ThreeLoopE.SetECert.f3jTarget` have been lifted to common powers.

**Conventions.** The Euclidean denominator `Dᵢ` is minus the denominator of
`QED.ThreeLoopE.SetECert.f3j`: with `ℓᵢ = Σₐ jLine i a • kₐ` and `p² = -1`,
`Dᵢ = ℓᵢ² - 2 εᵢ ℓᵢ·p`, where `εᵢ = 1` on the lines `3, 4, 5` and `εᵢ = 0` on the others. In
dimension `d` the Gaussian integral of `exp (-Σ βᵢ Dᵢ)` over the three loop momenta is
`π ^ (3 d / 2)` times `jGauss d β = U ^ (-d / 2) exp (-F / U)`. The factor `Dᵢ` acts as `-∂ᵢ`.
This defines the mean of a polynomial in the `Dᵢ` for every complex `d`
(`jLiftNum`, a sum over the labels of `f3jTarget`).

**Closed form.** The loops are integrated from the inside out. The block `V = α₂ + α₅` belongs to
the subgraph `{2, 5}`, the block `W` to `{1, 2, 4, 5}`, and `T` to the whole graph; `X`, `Y`, `Z`
are the photon fractions of the three blocks. Then `U = V W T`, and `jMean` is a polynomial in
`X, Y, Z, 1 / V, 1 / W, 1 / T, d`. This file contains only definitions.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3j

open QED.Algebra.IBPCert

/-! ### Polynomials and blocks -/

/-- The powers of the six lines. -/
def jNu : Fin 6 → ℕ := ![1, 1, 1, 3, 3, 2]

/-- The first Symanzik polynomial of f3j, expanded. -/
def jU (α : Fin 6 → ℝ) : ℝ :=
  α 0 * α 1 * α 2 + α 0 * α 1 * α 5 + α 0 * α 2 * α 4 + α 0 * α 2 * α 5 + α 0 * α 4 * α 5 +
    α 1 * α 2 * α 3 + α 1 * α 2 * α 4 + α 1 * α 2 * α 5 + α 1 * α 3 * α 5 + α 1 * α 4 * α 5 +
    α 2 * α 3 * α 4 + α 2 * α 3 * α 5 + α 3 * α 4 * α 5

/-- The on-shell second Symanzik polynomial of f3j, expanded. -/
def jF (α : Fin 6 → ℝ) : ℝ :=
  α 0 * α 1 * α 5 ^ 2 + α 0 * α 2 * α 4 ^ 2 + 2 * α 0 * α 2 * α 4 * α 5 +
    α 0 * α 2 * α 5 ^ 2 + α 0 * α 4 ^ 2 * α 5 + α 0 * α 4 * α 5 ^ 2 + α 1 * α 2 * α 3 ^ 2 +
    2 * α 1 * α 2 * α 3 * α 4 + 2 * α 1 * α 2 * α 3 * α 5 + α 1 * α 2 * α 4 ^ 2 +
    2 * α 1 * α 2 * α 4 * α 5 + α 1 * α 2 * α 5 ^ 2 + α 1 * α 3 ^ 2 * α 5 +
    2 * α 1 * α 3 * α 4 * α 5 + α 1 * α 3 * α 5 ^ 2 + α 1 * α 4 ^ 2 * α 5 +
    α 1 * α 4 * α 5 ^ 2 + α 2 * α 3 ^ 2 * α 4 + α 2 * α 3 ^ 2 * α 5 + α 2 * α 3 * α 4 ^ 2 +
    2 * α 2 * α 3 * α 4 * α 5 + α 2 * α 3 * α 5 ^ 2 + α 3 ^ 2 * α 4 * α 5 +
    α 3 * α 4 ^ 2 * α 5 + α 3 * α 4 * α 5 ^ 2

/-- The block of the subgraph `{2, 5}`. -/
noncomputable def jV (α : Fin 6 → ℝ) : ℝ := α 2 + α 5

/-- The block of the subgraph `{1, 2, 4, 5}` after integration of `{2, 5}`. -/
noncomputable def jW (α : Fin 6 → ℝ) : ℝ := α 1 + α 4 + α 2 * α 5 / jV α

/-- The outer block. -/
noncomputable def jT (α : Fin 6 → ℝ) : ℝ :=
  α 0 + α 3 + α 1 * (α 4 + α 2 * α 5 / jV α) / jW α

/-- The photon fraction of the block `V`. -/
noncomputable def jX (α : Fin 6 → ℝ) : ℝ := α 2 / jV α

/-- The photon fraction of the block `W`. -/
noncomputable def jY (α : Fin 6 → ℝ) : ℝ := α 1 / jW α

/-- The photon fraction of the block `T`. -/
noncomputable def jZ (α : Fin 6 → ℝ) : ℝ := α 0 / jT α

/-! ### The closed form of the mean -/

/-- The value of a list of terms `p(d) X ^ a Y ^ b Z ^ c`. -/
noncomputable def jRows (d : ℂ) (X Y Z : ℝ) (L : List JRow) : ℂ :=
  (L.map fun r => Poly.eval d r.2.2.2 * ((X : ℂ) ^ r.1 * (Y : ℂ) ^ r.2.1 * (Z : ℂ) ^ r.2.2.1)).sum

/-- The `d`-dimensional Gaussian mean of the lifted numerator of f3j, in closed form. -/
noncomputable def jMean (d : ℂ) (α : Fin 6 → ℝ) : ℂ :=
  -(d - 1) * (d - 2) * (jTable.map fun b => jRows d (jX α) (jY α) (jZ α) b.2 /
    ((jV α : ℂ) ^ b.1.1 * (jW α : ℂ) ^ b.1.2.1 * (jT α : ℂ) ^ b.1.2.2)).sum

/-- The unsubtracted density `∏ αᵢ ^ (νᵢ - 1) U ^ (-d / 2) exp (-F / U) E[N]` of f3j. -/
noncomputable def jBare (d : ℂ) (α : Fin 6 → ℝ) : ℂ :=
  (∏ i, (α i : ℂ) ^ (jNu i - 1)) * (jU α : ℂ) ^ (-d / 2) *
    (Real.exp (-(jF α / jU α)) : ℂ) * jMean d α

/-! ### The lift of the labels -/

/-- The loop momentum `ℓᵢ` of each of the nine denominators, in terms of `k₁, k₂, k₃`. -/
def jLine : Fin 9 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, 0], ![1, 1, 1],
    ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]

/-- The coefficient of the external momentum on each line. -/
def jExt : Fin 9 → ℝ := ![0, 0, 0, 1, 1, 1, 0, 0, 0]

/-- The matrix of the quadratic form `Σ βᵢ ℓᵢ²`. -/
def jMat (β : Fin 9 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => ∑ i, β i * (jLine i a * jLine i b)

/-- The vector of the linear form `Σ βᵢ εᵢ ℓᵢ`. -/
def jVec (β : Fin 9 → ℝ) : Fin 3 → ℝ := fun a => ∑ i, β i * (jExt i * jLine i a)

/-- The first Symanzik polynomial with all nine denominators. -/
def jU9 (β : Fin 9 → ℝ) : ℝ := (jMat β).det

/-- The on-shell second Symanzik polynomial with all nine denominators. -/
def jF9 (β : Fin 9 → ℝ) : ℝ := jVec β ⬝ᵥ ((jMat β).adjugate.mulVec (jVec β))

/-- The Gaussian integral of `exp (-Σ βᵢ Dᵢ)`, without its power of `π`. -/
noncomputable def jGauss (d : ℂ) (β : Fin 9 → ℝ) : ℂ :=
  (jU9 β : ℂ) ^ (-d / 2) * (Real.exp (-(jF9 β / jU9 β)) : ℂ)

/-- Minus the partial derivative in the parameter `i`: the insertion of `Dᵢ`. -/
noncomputable def jIns (i : Fin 9) (f : (Fin 9 → ℝ) → ℂ) : (Fin 9 → ℝ) → ℂ :=
  fun β => -deriv (fun t => f (Function.update β i t)) (β i)

/-- The insertion of `∏ Dᵢ ^ kᵢ`. -/
noncomputable def jInsPow (k : Fin 9 → ℕ) (f : (Fin 9 → ℝ) → ℂ) : (Fin 9 → ℝ) → ℂ :=
  ([5, 4, 3, 2, 1, 0, 8, 7, 6] : List (Fin 9)).foldr (fun i g => (jIns i)^[k i] g) f

/-- The six parameters, with zeros on the three numerator-only denominators. -/
def jExtend (α : Fin 6 → ℝ) : Fin 9 → ℝ := ![α 0, α 1, α 2, α 3, α 4, α 5, 0, 0, 0]

/-- The power of `Dᵢ` in the numerator when the label `t` is lifted to the powers `jNu`. -/
def jLiftPow (t : List ℤ) (i : Fin 9) : ℕ :=
  ((![1, 1, 1, 3, 3, 2, 0, 0, 0] : Fin 9 → ℤ) i - t.getD i 0).toNat

/-- The sign `(-1) ^ Σ tᵢ` between the denominators of the certificate and the `Dᵢ`. -/
def jLiftSign (t : List ℤ) : ℤ := if t.sum % 2 = 0 then 1 else -1

/-- The Gaussian mean of the lifted numerator of f3j, as a sum over the labels `t` of the target:
`Σ cₜ(d) (-1) ^ Σ tᵢ E[∏ Dᵢ ^ (νᵢ - tᵢ)]`. -/
noncomputable def jLiftNum (d : ℂ) (α : Fin 6 → ℝ) : ℂ :=
  (SetECert.f3jTarget.map fun t => Poly.eval d t.2 * (jLiftSign t.1 : ℂ) *
    (jInsPow (jLiftPow t.1) (jGauss d) (jExtend α) / jGauss d (jExtend α))).sum

end QED.ThreeLoopE.SetEF3j
