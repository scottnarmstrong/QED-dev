/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussLift
public import QED.ThreeLoopE.SetEGaussRun
public import QED.ThreeLoopE.SetECertF3dData3
public import QED.ThreeLoopE.SetETraceCompletionDEFG
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The parametric data of the family f3d, with sharp damping

The family f3d has the photon lines `0, 1, 2` and the electron lines `3, …, 7`, with the powers
`ν = (1, 1, 1, 2, 2, 2, 2, 2)` (`dNu`) after the labels have been lifted to common powers. The
conventions are those of `QED.ThreeLoopE.SetEGaussLift`: `Dᵢ = ℓᵢ² - 2 εᵢ ℓᵢ·p` with
`ℓᵢ = Σₐ dLine i a • kₐ`, `εᵢ = dExt i` and `p² = -1`.

**Forest.** The ultraviolet blocks are the vertex blocks `A = {2, 5, 6}` (loop `k₃`),
`P = {1, 2, 4, 5, 6, 7}` (loops `k₂, k₃`) and `Q = {0, 2, 3, 4, 5, 6}` (loops `k₁, k₃`). The
forest has the six elements `1, A, P, Q, PA, QA` (`DForest`). There are no soft terms.

**Subtraction terms.** For the forest element `X`
* `dLineX X` are the lines with the momenta outside a block set to zero on the lines of the block;
* `dUX X` is the determinant of their quadratic form, the product of the exact block polynomials;
* the exponent `dEX X` is the on-shell exponent of the lines outside the blocks plus the sum of the
  photon parameters inside the blocks (sharp damping, D-70);
* `dTop X` is the leading coefficient of the numerator: the part with the largest number of
  covariances of loop momenta of the block. For `PA` and `QA` this is the leading coefficient along
  `A` of the leading coefficient along the larger block.

`dSharp d = T₁ - T_A - T_P - T_Q + T_PA + T_QA`. This file contains only definitions. At `d ≠ 4` the
numerator uses `QED.ThreeLoopE.SetETrace.f3dScalelessCompletion`, a table from computer algebra; its
relation to a trace is not proved in Lean.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3d

open MvPolynomial QED.Algebra.IBPCert SetEGauss

/-! ### Lines and numerator -/

/-- The powers of the eight lines. -/
def dNu : Fin 8 → ℕ := ![1, 1, 1, 2, 2, 2, 2, 2]

/-- The loop momentum `ℓᵢ` of each of the nine denominators, in terms of `k₁, k₂, k₃`. -/
def dLine : Fin 9 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, 0], ![1, 1, 1], ![0, 1, 1],
    ![0, 1, 0], ![0, 1, 1]]

/-- The coefficient `εᵢ` of the external momentum on each line. -/
def dExt : Fin 9 → ℤ := ![0, 0, 0, 1, 1, 1, 1, 1, 0]

/-- The eight parameters, with a zero on the numerator-only denominator. -/
def dPad (α : Fin 8 → ℝ) : Fin 9 → ℝ := ![α 0, α 1, α 2, α 3, α 4, α 5, α 6, α 7, 0]

/-- The powers to which the labels are lifted, as a list. -/
def dNuL : List ℤ := [1, 1, 1, 2, 2, 2, 2, 2, 0]

/-- The labels of the full numerator (times 48): the certificate target and the scaleless labels. -/
noncomputable def dLabels : LinComb := SetECert.f3dTarget ++ SetETrace.f3dScalelessCompletion

/-- The sign `(-1) ^ Σ tᵢ` between the denominators of the certificate and the `Dᵢ`. -/
def dLiftSign (t : List ℤ) : ℤ := if t.sum % 2 = 0 then 1 else -1

/-- **The lifted numerator after Gaussian integration**, a polynomial in the means
`s₁, s₂, s₃`, the covariances `c₁₁, c₁₂, c₁₃, c₂₂, c₂₃, c₃₃` and the dimension. -/
noncomputable def dNum : MvPolynomial (Fin 10) ℤ :=
  (dLabels.map fun t => C (dLiftSign t.1) * gDim t.2 * gOpPow dLine dExt (gPow dNuL t.1)).sum

/-! ### The forest -/

/-- The elements of the forest of f3d. -/
inductive DForest
  | one | a | p | q | pa | qa
  deriving DecidableEq

/-- The lines of the graph in which the blocks of `X` are contracted, with the momenta outside a
block set to zero on its lines. -/
def dLineX : DForest → Fin 9 → Fin 3 → ℤ
  | .one => dLine
  | .a => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, 0], ![0, 0, 1], ![0, 0, 1],
      ![0, 1, 0], ![0, 1, 1]]
  | .p => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ![0, 1, 1], ![0, 1, 1],
      ![0, 1, 0], ![0, 1, 1]]
  | .q => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 0, 0], ![1, 0, 1], ![0, 0, 1],
      ![0, 1, 0], ![0, 1, 1]]
  | .pa => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1],
      ![0, 1, 0], ![0, 1, 1]]
  | .qa => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 0, 0], ![0, 0, 1], ![0, 0, 1],
      ![0, 1, 0], ![0, 1, 1]]

/-- The coefficients `εᵢ` on the lines outside the blocks of `X`, zero on the lines of a block. -/
def dExtX : DForest → Fin 9 → ℤ
  | .one => dExt
  | .a => ![0, 0, 0, 1, 1, 0, 0, 1, 0]
  | .p | .pa => ![0, 0, 0, 1, 0, 0, 0, 0, 0]
  | .q | .qa => ![0, 0, 0, 0, 0, 0, 0, 1, 0]

/-- The sum of the photon parameters inside the blocks of `X`. -/
def dDamp : DForest → (Fin 8 → ℝ) → ℝ
  | .one, _ => 0
  | .a, α => α 2
  | .p, α | .pa, α => α 1 + α 2
  | .q, α | .qa, α => α 0 + α 2

/-- The first Symanzik polynomial of `X`: the product of those of its blocks. -/
def dUX (X : DForest) (α : Fin 8 → ℝ) : ℝ := gU (dLineX X) (dPad α)

/-- **The exponent of `X`**: on-shell outside the blocks, the photon parameters inside. -/
noncomputable def dEX (X : DForest) (α : Fin 8 → ℝ) : ℝ :=
  gF (dLineX X) (dExtX X) (dPad α) / dUX X α + dDamp X α

/-- The weight that counts the covariance `c₃₃` of the block `A`. -/
def dWtA : Fin 10 → ℕ := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

/-- The weight that counts the covariances `c₂₂, c₂₃, c₃₃` of the block `P`. -/
def dWtP : Fin 10 → ℕ := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0]

/-- The weight that counts the covariances `c₁₁, c₁₃, c₃₃` of the block `Q`. -/
def dWtQ : Fin 10 → ℕ := ![0, 0, 0, 1, 0, 1, 0, 0, 1, 0]

/-- **The leading coefficient of the numerator along `X`.** -/
noncomputable def dTop : DForest → MvPolynomial (Fin 10) ℤ
  | .one => dNum
  | .a => weightedHomogeneousComponent dWtA 3 dNum
  | .p => weightedHomogeneousComponent dWtP 6 dNum
  | .q => weightedHomogeneousComponent dWtQ 6 dNum
  | .pa => weightedHomogeneousComponent dWtA 3 (weightedHomogeneousComponent dWtP 6 dNum)
  | .qa => weightedHomogeneousComponent dWtA 3 (weightedHomogeneousComponent dWtQ 6 dNum)

/-- **The term of the forest element `X`**, without its sign. -/
noncomputable def dTerm (X : DForest) (d : ℂ) (α : Fin 8 → ℝ) : ℂ :=
  (∏ i, (α i : ℂ) ^ (dNu i - 1)) * (dUX X α : ℂ) ^ (-d / 2) * (Real.exp (-dEX X α) : ℂ) *
    aeval (gPt (dLineX X) (dExtX X) d (dPad α)) (dTop X)

/-- **The subtracted density of f3d with sharp damping**, with the forest
`{1, A, P, Q, PA, QA}`. -/
noncomputable def dSharp (d : ℂ) (α : Fin 8 → ℝ) : ℂ :=
  dTerm .one d α - dTerm .a d α - dTerm .p d α - dTerm .q d α + dTerm .pa d α + dTerm .qa d α

end QED.ThreeLoopE.SetEF3d
