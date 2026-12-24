/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussLift
public import QED.ThreeLoopE.SetECertF3aData3
public import QED.ThreeLoopE.SetETraceCompletionABC
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The density of the family f3a with sharp damping

The family f3a has the photon lines `0, 1, 2` and the electron lines `3, …, 7`, with the powers
`ν = (1, 1, 1, 2, 2, 2, 2, 2)` (`aNu`) after the labels have been lifted to common powers. The
conventions are those of `QED.ThreeLoopE.SetEGaussLift`: `Dᵢ = ℓᵢ² - 2 εᵢ ℓᵢ·p` with
`ℓᵢ = Σₐ aLine i a • kₐ`, `εᵢ = aExt i` and `p² = -1`.

**Forest.** The ultraviolet blocks are the one-loop vertex blocks `A = {2, 6, 7}` (loop `k₃`) and
`B = {0, 3, 4}` (loop `k₁`), and the two-loop vertex blocks `P = {1, 2, 4, 5, 6, 7}` (loops
`k₂, k₃`) and `Q = {0, 1, 3, 4, 5, 6}` (loops `k₁, k₂`). `A` lies in `P` and `B` in `Q`, `A` and `B`
are disjoint, and the pairs `P, Q`, `A, Q` and `B, P` overlap. So the forest has the eight elements
`1, A, B, P, Q, AB, PA, QB` (`AForest`). There is no self-energy block, hence no mass row, and no
soft term.

**Subtraction terms.** For the forest element `X`
* `aLineX X` are the lines with the momenta outside a block set to zero on the lines of the block;
* `aUX X` is the determinant of their quadratic form, the product of the exact block polynomials;
* the exponent `aEX X` is the on-shell exponent of the lines outside the blocks plus the sum of the
  photon parameters inside the blocks (sharp damping, D-70);
* `aTop X` is the leading coefficient of the numerator: the part with the largest number of
  covariances of loop momenta of the block. For `PA` and `QB` this is the leading coefficient along
  the inner block of the leading coefficient along the larger block.

`aSharp d = T₁ - T_A - T_B - T_P - T_Q + T_AB + T_PA + T_QB`.

**Normalization.** The numerator is the certificate numerator with the raw projector (`48` times the
trace at `d = 4`). The product `∏ Γ(νᵢ)` is `1`, and it is not part of the density. The constant of
the family is therefore `QED.ThreeLoopE.setEConst d / ∏ Γ(νᵢ) = setEConst d`, which is `1 / 3072` at
`d = 4`. This value is in Lean: `QED.ChainProof.SetEThree.familyDiagLink_f3a` gives the value of the
diagrams of f3a with this factor and the density `aTerm .one 4`. For other `d` the factor is an
offline derivation (`docs/campaign/SETE-NORMALIZATION.md`), which no theorem assumes.

This file contains only definitions. That `aTop X` is the leading coefficient, and that the list of
blocks is complete, was checked by computer algebra and is not proved here. At `d ≠ 4` the numerator
uses `QED.ThreeLoopE.SetETrace.f3aScalelessCompletion`, a table from computer algebra; its relation
to a trace is not proved in Lean, and (HE₆) does not assume it.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3a

open MvPolynomial QED.Algebra.IBPCert SetEGauss

/-! ### Lines and numerator -/

/-- The powers of the eight lines. -/
def aNu : Fin 8 → ℕ := ![1, 1, 1, 2, 2, 2, 2, 2]

/-- The loop momentum `ℓᵢ` of each of the nine denominators, in terms of `k₁, k₂, k₃`. -/
def aLine : Fin 9 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, 0],
    ![0, 1, 0], ![0, 1, 1], ![0, 0, 1], ![1, 0, 1]]

/-- The coefficient `εᵢ` of the external momentum on each line. -/
def aExt : Fin 9 → ℤ := ![0, 0, 0, 1, 1, 1, 1, 1, 0]

/-- The eight parameters, with a zero on the numerator-only denominator. -/
def aPad (α : Fin 8 → ℝ) : Fin 9 → ℝ := ![α 0, α 1, α 2, α 3, α 4, α 5, α 6, α 7, 0]

/-- The powers to which the labels are lifted. -/
def aNuL : Fin 9 → ℤ := ![1, 1, 1, 2, 2, 2, 2, 2, 0]

/-- The labels of the full numerator (times 48): the certificate target and the scaleless labels. -/
noncomputable def aLabels : LinComb := SetECert.f3aTarget ++ SetETrace.f3aScalelessCompletion

/-- The power of `Dᵢ` in the numerator when the label `t` is lifted to the powers `aNu`. -/
def aLiftPow (t : List ℤ) (i : Fin 9) : ℕ := (aNuL i - t.getD i 0).toNat

/-- The sign `(-1) ^ Σ tᵢ` between the denominators of the certificate and the `Dᵢ`. -/
def aLiftSign (t : List ℤ) : ℤ := if t.sum % 2 = 0 then 1 else -1

/-- **The lifted numerator after Gaussian integration**, a polynomial in the means
`s₁, s₂, s₃`, the covariances `c₁₁, c₁₂, c₁₃, c₂₂, c₂₃, c₃₃` and the dimension. -/
noncomputable def aNum : MvPolynomial (Fin 10) ℤ :=
  (aLabels.map fun t => C (aLiftSign t.1) * gDim t.2 * gOpPow aLine aExt (aLiftPow t.1)).sum

/-! ### The forest -/

/-- The elements of the forest of f3a. -/
inductive AForest
  | one | a | b | p | q | ab | pa | qb
  deriving DecidableEq

/-- The lines of the graph in which the blocks of `X` are contracted, with the momenta outside a
block set to zero on its lines. -/
def aLineX : AForest → Fin 9 → Fin 3 → ℤ
  | .one => aLine
  | .a => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, 0],
      ![0, 1, 0], ![0, 0, 1], ![0, 0, 1], ![1, 0, 1]]
  | .b => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 0, 0],
      ![0, 1, 0], ![0, 1, 1], ![0, 0, 1], ![1, 0, 1]]
  | .p => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![0, 1, 0],
      ![0, 1, 0], ![0, 1, 1], ![0, 0, 1], ![1, 0, 1]]
  | .q => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, 0],
      ![0, 1, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 1]]
  | .ab => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 0, 0],
      ![0, 1, 0], ![0, 0, 1], ![0, 0, 1], ![1, 0, 1]]
  | .pa => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![0, 1, 0],
      ![0, 1, 0], ![0, 0, 1], ![0, 0, 1], ![1, 0, 1]]
  | .qb => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 0, 0],
      ![0, 1, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 1]]

/-- The coefficients `εᵢ` on the lines outside the blocks of `X`, zero on the lines of a block. -/
def aExtX : AForest → Fin 9 → ℤ
  | .one => aExt
  | .a => ![0, 0, 0, 1, 1, 1, 0, 0, 0]
  | .b => ![0, 0, 0, 0, 0, 1, 1, 1, 0]
  | .p | .pa => ![0, 0, 0, 1, 0, 0, 0, 0, 0]
  | .q | .qb => ![0, 0, 0, 0, 0, 0, 0, 1, 0]
  | .ab => ![0, 0, 0, 0, 0, 1, 0, 0, 0]

/-- The sum of the photon parameters inside the blocks of `X`. -/
def aDamp : AForest → (Fin 8 → ℝ) → ℝ
  | .one, _ => 0
  | .a, α => α 2
  | .b, α => α 0
  | .p, α | .pa, α => α 1 + α 2
  | .q, α | .qb, α => α 0 + α 1
  | .ab, α => α 0 + α 2

/-- The first Symanzik polynomial of `X`: the product of those of its blocks. -/
def aUX (X : AForest) (α : Fin 8 → ℝ) : ℝ := gU (aLineX X) (aPad α)

/-- **The exponent of `X`**: on-shell outside the blocks, the photon parameters inside. -/
noncomputable def aEX (X : AForest) (α : Fin 8 → ℝ) : ℝ :=
  gF (aLineX X) (aExtX X) (aPad α) / aUX X α + aDamp X α

/-- The weight that counts the covariance `c₃₃` of the block `A`. -/
def aWtA : Fin 10 → ℕ := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

/-- The weight that counts the covariance `c₁₁` of the block `B`. -/
def aWtB : Fin 10 → ℕ := ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0]

/-- The weight that counts the covariances `c₂₂, c₂₃, c₃₃` of the block `P`. -/
def aWtP : Fin 10 → ℕ := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0]

/-- The weight that counts the covariances `c₁₁, c₁₂, c₂₂` of the block `Q`. -/
def aWtQ : Fin 10 → ℕ := ![0, 0, 0, 1, 1, 0, 1, 0, 0, 0]

/-- **The leading coefficient of the numerator along `X`.** -/
noncomputable def aTop : AForest → MvPolynomial (Fin 10) ℤ
  | .one => aNum
  | .a => weightedHomogeneousComponent aWtA 3 aNum
  | .b => weightedHomogeneousComponent aWtB 3 aNum
  | .p => weightedHomogeneousComponent aWtP 6 aNum
  | .q => weightedHomogeneousComponent aWtQ 6 aNum
  | .ab => weightedHomogeneousComponent aWtA 3 (weightedHomogeneousComponent aWtB 3 aNum)
  | .pa => weightedHomogeneousComponent aWtA 3 (weightedHomogeneousComponent aWtP 6 aNum)
  | .qb => weightedHomogeneousComponent aWtB 3 (weightedHomogeneousComponent aWtQ 6 aNum)

/-- **The term of the forest element `X`**, without its sign. -/
noncomputable def aTerm (X : AForest) (d : ℂ) (α : Fin 8 → ℝ) : ℂ :=
  (∏ i, (α i : ℂ) ^ (aNu i - 1)) * (aUX X α : ℂ) ^ (-d / 2) * (Real.exp (-aEX X α) : ℂ) *
    aeval (gPt (aLineX X) (aExtX X) d (aPad α)) (aTop X)

/-- **The subtracted density of f3a with sharp damping**, with the forest
`{1, A, B, P, Q, AB, PA, QB}`. -/
noncomputable def aSharp (d : ℂ) (α : Fin 8 → ℝ) : ℂ :=
  aTerm .one d α - aTerm .a d α - aTerm .b d α - aTerm .p d α - aTerm .q d α +
    aTerm .ab d α + aTerm .pa d α + aTerm .qb d α

end QED.ThreeLoopE.SetEF3a
