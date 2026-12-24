/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import QED.ThreeLoopE.SetECertF3cTarget4
public import QED.ThreeLoopE.SetETraceCompletionABC

/-!
# The parametric data of the family f3c

The family f3c (the triple cross) has the photon lines `0, 1, 2` and the electron lines `3, …, 7`,
with the powers `ν = (1, 1, 1, 2, 2, 2, 2, 2)` (`cNu`) after the labels have been lifted to common
powers.

**Conventions.** They are those of `QED.ThreeLoopE.SetEF3j`. The Euclidean denominator `Dᵢ` is
minus the denominator of `QED.ThreeLoopE.SetECert.f3c`: with `ℓᵢ = Σₐ cLine i a • kₐ` and
`p² = -1`, `Dᵢ = ℓᵢ² - 2 εᵢ ℓᵢ·p`, where `εᵢ = cExt i`. In dimension `d` the Gaussian integral of
`exp (-Σ αᵢ Dᵢ)` over the three loop momenta is `π ^ (3 d / 2) U ^ (-d / 2) exp (-F / U)`. Under the
normalized weight, `k_j` has mean `s_j p` (`cS`), and `cC j k` is half the entry `(j, k)` of the
inverse of the matrix `cMat` of `Σ αᵢ ℓᵢ²`, the covariance of each component.

**The numerator is not expanded.** Inserting `Dᵢ` acts on `U ^ (-d / 2) exp (-F / U)` times a
polynomial in the `s_j`, `c_jk` and `d` as the first-order operator `cOp i`. The lifted numerator is
the polynomial `cNum` in ten variables, defined as the sum over the labels (`cLabels`) of the
products of these operators applied to `1`. Expanded, it has about 240,000 terms.

**Subtractions.** `P = {1, 2, 4, 5, 6, 7}` and `Q = {0, 1, 3, 4, 5, 6}` are the two-loop vertex
blocks. `cTermP` is the leading term of `cBare` when the parameters of `P` tend to zero together;
`cTermQ` is its mirror image under `cSwap`. This file contains only definitions. That `cMeanP` is the leading
coefficient of `cNum` was checked by computer algebra and is not proved here. At `d ≠ 4`
the numerator uses `QED.ThreeLoopE.SetETrace.f3cScalelessCompletion`, a table from computer algebra;
its relation to a trace is not proved in Lean.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3c

open MvPolynomial QED.Algebra.IBPCert

/-! ### Lines and Symanzik polynomials -/

/-- The powers of the eight lines. -/
def cNu : Fin 8 → ℕ := ![1, 1, 1, 2, 2, 2, 2, 2]

/-- The loop momentum `ℓᵢ` of each of the nine denominators, in terms of `k₁, k₂, k₃`. -/
def cLine : Fin 9 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, 0], ![1, 1, 1], ![0, 1, 1],
    ![0, 0, 1], ![1, 1, 0]]

/-- The coefficient `εᵢ` of the external momentum on each line. -/
def cExt : Fin 9 → ℤ := ![0, 0, 0, 1, 1, 1, 1, 1, 0]

/-- The matrix of the quadratic form `Σ αᵢ ℓᵢ²`. -/
def cMat (α : Fin 8 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![α 0 + α 3 + α 4 + α 5, α 4 + α 5, α 5;
    α 4 + α 5, α 1 + α 4 + α 5 + α 6, α 5 + α 6;
    α 5, α 5 + α 6, α 2 + α 5 + α 6 + α 7]

/-- The vector of the linear form `Σ αᵢ εᵢ ℓᵢ`. -/
def cVec (α : Fin 8 → ℝ) : Fin 3 → ℝ :=
  ![α 3 + α 4 + α 5, α 4 + α 5 + α 6, α 5 + α 6 + α 7]

/-- The first Symanzik polynomial of f3c, expanded. -/
def cU (α : Fin 8 → ℝ) : ℝ :=
  α 0 * α 1 * α 2 + α 0 * α 1 * α 5 + α 0 * α 1 * α 6 + α 0 * α 1 * α 7 + α 0 * α 2 * α 4 + α 0 *
  α 2 * α 5 + α 0 * α 2 * α 6 + α 0 * α 4 * α 5 + α 0 * α 4 * α 6 + α 0 * α 4 * α 7 + α 0 * α 5 *
  α 7 + α 0 * α 6 * α 7 + α 1 * α 2 * α 3 + α 1 * α 2 * α 4 + α 1 * α 2 * α 5 + α 1 * α 3 * α 5 +
  α 1 * α 3 * α 6 + α 1 * α 3 * α 7 + α 1 * α 4 * α 5 + α 1 * α 4 * α 6 + α 1 * α 4 * α 7 + α 1 *
  α 5 * α 6 + α 1 * α 5 * α 7 + α 2 * α 3 * α 4 + α 2 * α 3 * α 5 + α 2 * α 3 * α 6 + α 2 * α 4 *
  α 6 + α 2 * α 5 * α 6 + α 3 * α 4 * α 5 + α 3 * α 4 * α 6 + α 3 * α 4 * α 7 + α 3 * α 5 * α 7 +
  α 3 * α 6 * α 7 + α 4 * α 5 * α 6 + α 4 * α 6 * α 7 + α 5 * α 6 * α 7

/-- The on-shell second Symanzik polynomial of f3c, expanded. -/
def cF (α : Fin 8 → ℝ) : ℝ :=
  α 0 * α 1 * α 5 ^ 2 + 2 * α 0 * α 1 * α 5 * α 6 + 2 * α 0 * α 1 * α 5 * α 7 + α 0 * α 1 * α 6 ^
  2 + 2 * α 0 * α 1 * α 6 * α 7 + α 0 * α 1 * α 7 ^ 2 + α 0 * α 2 * α 4 ^ 2 + 2 * α 0 * α 2 * α 4
  * α 5 + 2 * α 0 * α 2 * α 4 * α 6 + α 0 * α 2 * α 5 ^ 2 + 2 * α 0 * α 2 * α 5 * α 6 + α 0 * α 2
  * α 6 ^ 2 + α 0 * α 4 ^ 2 * α 5 + α 0 * α 4 ^ 2 * α 6 + α 0 * α 4 ^ 2 * α 7 + α 0 * α 4 * α 5 ^
  2 + 2 * α 0 * α 4 * α 5 * α 6 + 2 * α 0 * α 4 * α 5 * α 7 + α 0 * α 4 * α 6 ^ 2 + 2 * α 0 * α 4
  * α 6 * α 7 + α 0 * α 4 * α 7 ^ 2 + α 0 * α 5 ^ 2 * α 7 + 2 * α 0 * α 5 * α 6 * α 7 + α 0 * α 5
  * α 7 ^ 2 + α 0 * α 6 ^ 2 * α 7 + α 0 * α 6 * α 7 ^ 2 + α 1 * α 2 * α 3 ^ 2 + 2 * α 1 * α 2 * α
  3 * α 4 + 2 * α 1 * α 2 * α 3 * α 5 + α 1 * α 2 * α 4 ^ 2 + 2 * α 1 * α 2 * α 4 * α 5 + α 1 * α
  2 * α 5 ^ 2 + α 1 * α 3 ^ 2 * α 5 + α 1 * α 3 ^ 2 * α 6 + α 1 * α 3 ^ 2 * α 7 + 2 * α 1 * α 3 *
  α 4 * α 5 + 2 * α 1 * α 3 * α 4 * α 6 + 2 * α 1 * α 3 * α 4 * α 7 + α 1 * α 3 * α 5 ^ 2 + 2 * α
  1 * α 3 * α 5 * α 6 + 2 * α 1 * α 3 * α 5 * α 7 + α 1 * α 3 * α 6 ^ 2 + 2 * α 1 * α 3 * α 6 * α
  7 + α 1 * α 3 * α 7 ^ 2 + α 1 * α 4 ^ 2 * α 5 + α 1 * α 4 ^ 2 * α 6 + α 1 * α 4 ^ 2 * α 7 + α 1
  * α 4 * α 5 ^ 2 + 2 * α 1 * α 4 * α 5 * α 6 + 2 * α 1 * α 4 * α 5 * α 7 + α 1 * α 4 * α 6 ^ 2 +
  2 * α 1 * α 4 * α 6 * α 7 + α 1 * α 4 * α 7 ^ 2 + α 1 * α 5 ^ 2 * α 6 + α 1 * α 5 ^ 2 * α 7 + α
  1 * α 5 * α 6 ^ 2 + 2 * α 1 * α 5 * α 6 * α 7 + α 1 * α 5 * α 7 ^ 2 + α 2 * α 3 ^ 2 * α 4 + α 2
  * α 3 ^ 2 * α 5 + α 2 * α 3 ^ 2 * α 6 + α 2 * α 3 * α 4 ^ 2 + 2 * α 2 * α 3 * α 4 * α 5 + 2 * α
  2 * α 3 * α 4 * α 6 + α 2 * α 3 * α 5 ^ 2 + 2 * α 2 * α 3 * α 5 * α 6 + α 2 * α 3 * α 6 ^ 2 + α
  2 * α 4 ^ 2 * α 6 + 2 * α 2 * α 4 * α 5 * α 6 + α 2 * α 4 * α 6 ^ 2 + α 2 * α 5 ^ 2 * α 6 + α 2
  * α 5 * α 6 ^ 2 + α 3 ^ 2 * α 4 * α 5 + α 3 ^ 2 * α 4 * α 6 + α 3 ^ 2 * α 4 * α 7 + α 3 ^ 2 * α
  5 * α 7 + α 3 ^ 2 * α 6 * α 7 + α 3 * α 4 ^ 2 * α 5 + α 3 * α 4 ^ 2 * α 6 + α 3 * α 4 ^ 2 * α 7
  + α 3 * α 4 * α 5 ^ 2 + 2 * α 3 * α 4 * α 5 * α 6 + 2 * α 3 * α 4 * α 5 * α 7 + α 3 * α 4 * α 6
  ^ 2 + 4 * α 3 * α 4 * α 6 * α 7 + α 3 * α 4 * α 7 ^ 2 + α 3 * α 5 ^ 2 * α 7 + 2 * α 3 * α 5 * α
  6 * α 7 + α 3 * α 5 * α 7 ^ 2 + α 3 * α 6 ^ 2 * α 7 + α 3 * α 6 * α 7 ^ 2 + α 4 ^ 2 * α 5 * α 6
  + α 4 ^ 2 * α 6 * α 7 + α 4 * α 5 ^ 2 * α 6 + α 4 * α 5 * α 6 ^ 2 + 2 * α 4 * α 5 * α 6 * α 7 +
  α 4 * α 6 ^ 2 * α 7 + α 4 * α 6 * α 7 ^ 2 + α 5 ^ 2 * α 6 * α 7 + α 5 * α 6 ^ 2 * α 7 + α 5 * α
  6 * α 7 ^ 2

/-- The mean of the loop momentum `k_j` is `cS α j` times the external momentum. -/
noncomputable def cS (α : Fin 8 → ℝ) (j : Fin 3) : ℝ :=
  ((cMat α).adjugate.mulVec (cVec α)) j / cU α

/-- Half the entry `(j, k)` of the inverse of `cMat α`. -/
noncomputable def cC (α : Fin 8 → ℝ) (j k : Fin 3) : ℝ := (cMat α).adjugate j k / (2 * cU α)

/-- The values of the ten variables of `cNum`: `s₁, s₂, s₃, c₁₁, c₁₂, c₁₃, c₂₂, c₂₃, c₃₃, d`. -/
noncomputable def cPt (d : ℂ) (α : Fin 8 → ℝ) : Fin 10 → ℂ :=
  ![(cS α 0 : ℂ), (cS α 1 : ℂ), (cS α 2 : ℂ), (cC α 0 0 : ℂ), (cC α 0 1 : ℂ), (cC α 0 2 : ℂ),
    (cC α 1 1 : ℂ), (cC α 1 2 : ℂ), (cC α 2 2 : ℂ), d]

/-! ### The lifted numerator -/

/-- The variable `s_j`. -/
noncomputable def cVarS (j : Fin 3) : MvPolynomial (Fin 10) ℤ := X (![0, 1, 2] j)

/-- The variable `c_jk`. -/
noncomputable def cVarC (j k : Fin 3) : MvPolynomial (Fin 10) ℤ :=
  X ((![![3, 4, 5], ![4, 6, 7], ![5, 7, 8]] : Fin 3 → Fin 3 → Fin 10) j k)

/-- The mean `s·ℓᵢ` of the momentum of a line. -/
noncomputable def cLS (i : Fin 9) : MvPolynomial (Fin 10) ℤ := ∑ j, C (cLine i j) * cVarS j

/-- The covariance `c_j·ℓᵢ`. -/
noncomputable def cLC (i : Fin 9) (j : Fin 3) : MvPolynomial (Fin 10) ℤ :=
  ∑ k, C (cLine i k) * cVarC j k

/-- The mean of `Dᵢ`. -/
noncomputable def cMul (i : Fin 9) : MvPolynomial (Fin 10) ℤ :=
  X 9 * (∑ j, C (cLine i j) * cLC i j) - cLS i ^ 2 + 2 * C (cExt i) * cLS i

/-- The derivatives in the parameter `i` of the nine variables `s_j`, `c_jk` (and `0` for `d`). -/
noncomputable def cDer (i : Fin 9) : Fin 10 → MvPolynomial (Fin 10) ℤ :=
  ![2 * cLC i 0 * (C (cExt i) - cLS i), 2 * cLC i 1 * (C (cExt i) - cLS i),
    2 * cLC i 2 * (C (cExt i) - cLS i), -2 * cLC i 0 * cLC i 0, -2 * cLC i 0 * cLC i 1,
    -2 * cLC i 0 * cLC i 2, -2 * cLC i 1 * cLC i 1, -2 * cLC i 1 * cLC i 2,
    -2 * cLC i 2 * cLC i 2, 0]

/-- The insertion of `Dᵢ`, on the polynomial factor of the Gaussian integral. -/
noncomputable def cOp (i : Fin 9) (P : MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  cMul i * P - ∑ x, cDer i x * pderiv x P

/-- The insertion of `∏ Dᵢ ^ kᵢ`, applied to `1`. -/
noncomputable def cOpPow (k : Fin 9 → ℕ) : MvPolynomial (Fin 10) ℤ :=
  (List.finRange 9).foldr (fun i g => (cOp i)^[k i] g) 1

/-- An integer polynomial in the dimension, as a polynomial in the tenth variable. -/
noncomputable def cDim (p : Poly) : MvPolynomial (Fin 10) ℤ := p.foldr (fun a q => C a + X 9 * q) 0

/-- The labels of the full numerator (times 48): the certificate target and the scaleless labels. -/
noncomputable def cLabels : LinComb := SetECert.f3cTarget ++ SetETrace.f3cScalelessCompletion

/-- The power of `Dᵢ` in the numerator when the label `t` is lifted to the powers `cNu`. -/
def cLiftPow (t : List ℤ) (i : Fin 9) : ℕ :=
  ((![1, 1, 1, 2, 2, 2, 2, 2, 0] : Fin 9 → ℤ) i - t.getD i 0).toNat

/-- The sign `(-1) ^ Σ tᵢ` between the denominators of the certificate and the `Dᵢ`. -/
def cLiftSign (t : List ℤ) : ℤ := if t.sum % 2 = 0 then 1 else -1

/-- **The lifted numerator after Gaussian integration**, a polynomial in the means, the covariances
and the dimension. -/
noncomputable def cNum : MvPolynomial (Fin 10) ℤ :=
  (cLabels.map fun t => C (cLiftSign t.1) * cDim t.2 * cOpPow (cLiftPow t.1)).sum

/-- The `d`-dimensional Gaussian mean of the lifted numerator of f3c. -/
noncomputable def cMean (d : ℂ) (α : Fin 8 → ℝ) : ℂ := aeval (cPt d α) cNum

/-- The unsubtracted density `∏ αᵢ ^ (νᵢ - 1) U ^ (-d / 2) exp (-F / U) E[N]` of f3c. -/
noncomputable def cBare (d : ℂ) (α : Fin 8 → ℝ) : ℂ :=
  (∏ i, (α i : ℂ) ^ (cNu i - 1)) * (cU α : ℂ) ^ (-d / 2) *
    (Real.exp (-(cF α / cU α)) : ℂ) * cMean d α

/-! ### The subtraction terms -/

/-- The first Symanzik polynomial of the block `P = {1, 2, 4, 5, 6, 7}`, expanded. -/
def cUP (α : Fin 8 → ℝ) : ℝ :=
  α 1 * α 2 + α 1 * α 5 + α 1 * α 6 + α 1 * α 7 + α 2 * α 4 + α 2 * α 5 + α 2 * α 6 + α 4 * α 5 +
  α 4 * α 6 + α 4 * α 7 + α 5 * α 7 + α 6 * α 7

/-- The on-shell second Symanzik polynomial of the block `P`, expanded. -/
def cFP (α : Fin 8 → ℝ) : ℝ :=
  α 1 * α 5 ^ 2 + 2 * α 1 * α 5 * α 6 + 2 * α 1 * α 5 * α 7 + α 1 * α 6 ^ 2 + 2 * α 1 * α 6 * α 7
  + α 1 * α 7 ^ 2 + α 2 * α 4 ^ 2 + 2 * α 2 * α 4 * α 5 + 2 * α 2 * α 4 * α 6 + α 2 * α 5 ^ 2 + 2
  * α 2 * α 5 * α 6 + α 2 * α 6 ^ 2 + α 4 ^ 2 * α 5 + α 4 ^ 2 * α 6 + α 4 ^ 2 * α 7 + α 4 * α 5 ^
  2 + 2 * α 4 * α 5 * α 6 + 2 * α 4 * α 5 * α 7 + α 4 * α 6 ^ 2 + 2 * α 4 * α 6 * α 7 + α 4 * α 7
  ^ 2 + α 5 ^ 2 * α 7 + 2 * α 5 * α 6 * α 7 + α 5 * α 7 ^ 2 + α 6 ^ 2 * α 7 + α 6 * α 7 ^ 2

/-- The variable `c₂₂` of the block `P` alone. -/
noncomputable def cP22 (α : Fin 8 → ℝ) : ℝ := (α 2 + α 5 + α 6 + α 7) / (2 * cUP α)

/-- The variable `c₂₃` of the block `P` alone. -/
noncomputable def cP23 (α : Fin 8 → ℝ) : ℝ := -(α 5 + α 6) / (2 * cUP α)

/-- The variable `c₃₃` of the block `P` alone. -/
noncomputable def cP33 (α : Fin 8 → ℝ) : ℝ := (α 1 + α 4 + α 5 + α 6) / (2 * cUP α)

/-- The mean of `k₁` on the outer block `{0, 3}`. -/
noncomputable def cSP (α : Fin 8 → ℝ) : ℝ := α 3 / (α 0 + α 3)

/-- The leading coefficient of the block: `(a, b, c, p)` stands for the term
`p(d) c₂₂ ^ a c₂₃ ^ b c₃₃ ^ c` (generated). -/
def cGTable : List (ℕ × ℕ × ℕ × List ℤ) := [
  (0, 3, 3, [3072, -2176, -448, 48, 8]), (0, 4, 2, [11520, -7728, -1968, 156, 36]), (0, 5, 1,
  [13440, -8512, -2608, 152, 48]), (0, 6, 0, [4864, -2976, -1008, 64, 16]), (1, 1, 4, [768, -160,
  -384, -44, 8, 1]), (1, 2, 3, [10752, -5984, -2664, -144, 50, 6]), (1, 3, 2, [34560, -21120,
  -7168, -112, 128, 12]), (1, 4, 1, [38400, -23616, -7760, 24, 144, 8]), (1, 5, 0, [13440, -8512,
  -2608, 152, 48]), (2, 0, 4, [768, -304, -360, 12, 10]), (2, 1, 3, [9600, -5408, -2704, 20, 64,
  3]), (2, 2, 2, [31488, -18976, -7232, -32, 140, 12]), (2, 3, 1, [34560, -21120, -7168, -112, 128,
  12]), (2, 4, 0, [11520, -7728, -1968, 156, 36]), (3, 0, 3, [2048, -1152, -640, 24, 20]), (3, 1,
  2, [9600, -5408, -2704, 20, 64, 3]), (3, 2, 1, [10752, -5984, -2664, -144, 50, 6]), (3, 3, 0,
  [3072, -2176, -448, 48, 8]), (4, 0, 2, [768, -304, -360, 12, 10]), (4, 1, 1, [768, -160, -384,
  -44, 8, 1])]

/-- The value of `cGTable`, homogeneous of degree `6` in the covariances. -/
noncomputable def cG (d x y z : ℂ) : ℂ :=
  (cGTable.map fun r => Poly.eval d r.2.2.2 * (x ^ r.1 * y ^ r.2.1 * z ^ r.2.2.1)).sum

/-- The leading coefficient of `cMean` when the parameters of `P` tend to zero together. -/
noncomputable def cMeanP (d : ℂ) (α : Fin 8 → ℝ) : ℂ :=
  16 * (d - 1) * (d - 2) ^ 2 * (d + 2) * (d + 4) * (cSP α * ((d - 2) * cSP α - 2)) *
    cG d (cP22 α) (cP23 α) (cP33 α)

/-- **The subtraction term of the block `P`.** -/
noncomputable def cTermP (d : ℂ) (α : Fin 8 → ℝ) : ℂ :=
  (∏ i, (α i : ℂ) ^ (cNu i - 1)) * ((cUP α * (α 0 + α 3) : ℝ) : ℂ) ^ (-d / 2) *
    (Real.exp (-(cFP α / cUP α + α 3 ^ 2 / (α 0 + α 3))) : ℂ) * cMeanP d α

/-- The reflection of the electron line: the lines `0, 3, 4` are exchanged with `2, 7, 6`. -/
def cSwap (α : Fin 8 → ℝ) : Fin 8 → ℝ := ![α 2, α 1, α 0, α 7, α 6, α 5, α 4, α 3]

/-- **The subtraction term of the block `Q = {0, 1, 3, 4, 5, 6}`**, the mirror image of `cTermP`. -/
noncomputable def cTermQ (d : ℂ) (α : Fin 8 → ℝ) : ℂ := cTermP d (cSwap α)

/-- **The subtracted density of f3c**, with the forest `{1, P, Q}`. -/
noncomputable def cSub (d : ℂ) (α : Fin 8 → ℝ) : ℂ := cBare d α - cTermP d α - cTermQ d α

end QED.ThreeLoopE.SetEF3c
