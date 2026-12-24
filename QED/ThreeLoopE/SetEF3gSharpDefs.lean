/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussLift
public import QED.ThreeLoopE.SetEGaussRun
public import QED.ThreeLoopE.SetECertF3gData1
public import QED.ThreeLoopE.SetETraceCompletionDEFG
public import QED.ThreeLoopE.SetEF3gSharpTable
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The density of f3g with sharp damping

The family f3g has the photon lines `0, 1, 2` and the electron lines `3, 4, 5, 6`, with the powers
`ν = (1, 1, 1, 2, 3, 2, 2)` (`fgNu`) after the labels have been lifted to common powers. The
conventions are those of `QED.ThreeLoopE.SetEGaussLift`: `Dᵢ = ℓᵢ² - 2 εᵢ ℓᵢ·p` with
`ℓᵢ = Σₐ fgLine i a • kₐ`, `εᵢ = fgExt i` and `p² = -1`.

**Forests.** The ultraviolet blocks are the self-energy block `A = {2, 5}` (loop `k₃`) and the
vertex blocks `P = {1, 2, 4, 5, 6}` (loops `k₂, k₃`), `Q = {0, 2, 3, 4, 5}` (loops `k₁, k₃`). The
soft letter is `D`, with the soft lines `0, 1, 3, 4, 6`. The forests are
`1, A, P, Q, PA, QA, D, AD` (`FGForest`). There is no one-soft letter, and no forest contains `D`
together with `P` or `Q`.

**Terms**, with the damping of ruling D-70. In a term, `fgLineX` are the lines of the graph that
factorizes into its blocks, and every block carries its exact power.
* `P`, `Q`: the part of degree five in the covariances of the block, times the exponential of minus
  the photon parameters of the block.
* `D`: `fgNumD`, the lift of the soft label `D₃⁻¹ D₄⁻² D₆⁻¹` with exact denominators, times a
  polynomial of the hard one-loop graph `{2, 5}`. There is no damping.
* `A`: with `V = α₂ + α₅`, `u = 1 / V`, `x = α₅ / V`, the leading part of a numerator along `A` is
  `u n₁`, where `n₁` is affine in `x` (`fgRow`), and the term is
  `Δ (u f + ρ) exp (-V x²) + u (n₁ - Δ f) exp (-α₂)` with `f = 2 + (d² - 4) x / 2` and
  `ρ = x (2 - x) (2 + (d - 2) x)`. The mass insertion `Δ` (`fgDel`) is the reduced graph with the
  unit matrix on the line `4`. It is zero after `P`, `Q` and `D`.

`fgSharp d` is the signed sum of the eight terms. This file contains only definitions. The table of
`Δ` and, at `d ≠ 4`, the table `QED.ThreeLoopE.SetETrace.f3gScalelessCompletion` are computer
algebra whose relation to a trace is not proved in Lean. The definition is explained in
`plans/f3gdef/DEF.md`.

**Normalization.** The certificate combination of f3g is the integral of `fgTerm .one` divided by
`∏ Γ(νᵢ) = Γ(2) Γ(3) Γ(2) Γ(2) = 2`. So the family constant is `setEConst d / 2`, which is
`1 / 6144` at `d = 4`. This value is in Lean: `QED.ChainProof.SetEThree.familyDiagLink_f3g` gives
the value of the diagrams of f3g with this factor and the density `fgTerm .one 4`. For other `d` the
factor is an offline derivation (`docs/campaign/SETE-NORMALIZATION.md`), which no theorem assumes.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3g

open MvPolynomial QED.Algebra.IBPCert SetEGauss

/-! ### Lines and numerators -/

/-- The powers of the seven lines. -/
def fgNu : Fin 7 → ℕ := ![1, 1, 1, 2, 3, 2, 2]

/-- The loop momentum `ℓᵢ` of each of the nine denominators, in terms of `k₁, k₂, k₃`. -/
def fgLine : Fin 9 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, 0], ![1, 1, 1], ![0, 1, 0],
    ![1, 0, 1], ![0, 1, 1]]

/-- The coefficient `εᵢ` of the external momentum on each line. -/
def fgExt : Fin 9 → ℤ := ![0, 0, 0, 1, 1, 1, 1, 0, 0]

/-- The seven parameters, with zeros on the two numerator-only denominators. -/
def fgPad (α : Fin 7 → ℝ) : Fin 9 → ℝ := ![α 0, α 1, α 2, α 3, α 4, α 5, α 6, 0, 0]

/-- The powers to which the labels are lifted, as a list. -/
def fgNuL : List ℤ := [1, 1, 1, 2, 3, 2, 2, 0, 0]

/-- The labels of the full numerator (times 48): the certificate target and the scaleless labels. -/
noncomputable def fgLabels : LinComb := SetECert.f3gTarget ++ SetETrace.f3gScalelessCompletion

/-- The sign `(-1) ^ Σ tᵢ` between the denominators of the certificate and the `Dᵢ`. -/
def fgLiftSign (t : List ℤ) : ℤ := if t.sum % 2 = 0 then 1 else -1

/-- The Gaussian mean of labels lifted to the powers `ν`, a polynomial in the means `s₁, s₂, s₃`,
the covariances `c₁₁, c₁₂, c₁₃, c₂₂, c₂₃, c₃₃` and the dimension. -/
noncomputable def fgMean (ν : List ℤ) (l : LinComb) : MvPolynomial (Fin 10) ℤ :=
  (l.map fun t => C (fgLiftSign t.1) * gDim t.2 * gOpPow fgLine fgExt (gPow ν t.1)).sum

/-- **The lifted numerator of f3g after Gaussian integration.** -/
noncomputable def fgNum : MvPolynomial (Fin 10) ℤ := fgMean fgNuL fgLabels

/-- **The mass insertion `Δ`**: the reduced graph with the unit matrix on the line `4`, lifted to
the powers that the lines `0, 1, 3, 4, 6` have in f3g. It contains neither `k₃` nor the lines
`2, 5`. -/
noncomputable def fgDel : MvPolynomial (Fin 10) ℤ := fgMean [1, 1, 0, 2, 3, 0, 2, 0, 0] fgDelLabels

/-- The hard factor of the soft term `D`, in the mean `s₃` and the covariance `c₃₃` of the
one-loop graph `{2, 5}`:
`64 (d - 1) (d - 2) (8 s₃ - 2 (d - 2) s₃³ + 2 (d - 2) ((d + 2) s₃ - 4) c₃₃)`. -/
noncomputable def fgHard : MvPolynomial (Fin 10) ℤ :=
  64 * (X 9 - 1) * (X 9 - 2) * (8 * X 2 - 2 * (X 9 - 2) * X 2 ^ 3 +
    2 * (X 9 - 2) * ((X 9 + 2) * X 2 - 4) * X 8)

/-- **The numerator of the double-soft term `D`**: the hard factor times the lift of the label with
the powers `(1, 1, 1, 2, 1)` of the lines `0, 1, 3, 4, 6` to `(1, 1, 2, 3, 2)`, that is the mean of
`D₃ D₄ D₆`. -/
noncomputable def fgNumD : MvPolynomial (Fin 10) ℤ :=
  fgHard * gOpPow fgLine fgExt ![0, 0, 0, 1, 1, 0, 1, 0, 0]

/-- The weight that counts the covariances `c₂₂, c₂₃, c₃₃` of the block `P`. -/
def fgWtP : Fin 10 → ℕ := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0]

/-- The weight that counts the covariances `c₁₁, c₁₃, c₃₃` of the block `Q`. -/
def fgWtQ : Fin 10 → ℕ := ![0, 0, 0, 1, 0, 1, 0, 0, 1, 0]

/-! ### The forests -/

/-- The forests of f3g. -/
inductive FGForest
  | one | a | p | q | pa | qa | d | ad
  deriving DecidableEq

/-- The lines of the graph that factorizes into the blocks of `X`: the momenta outside a block are
set to zero on its lines, and the soft momenta on the hard lines `2, 5` of `D`. -/
def fgLineX : FGForest → Fin 9 → Fin 3 → ℤ
  | .one => fgLine
  | .a | .d | .ad => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, 0], ![0, 0, 1],
      ![0, 1, 0], ![1, 0, 1], ![0, 1, 1]]
  | .p => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ![0, 1, 1],
      ![0, 1, 0], ![1, 0, 1], ![0, 1, 1]]
  | .q => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 0, 0], ![1, 0, 1],
      ![0, 1, 0], ![1, 0, 1], ![0, 1, 1]]
  | .pa => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
      ![0, 1, 0], ![1, 0, 1], ![0, 1, 1]]
  | .qa => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 0, 0], ![0, 0, 1],
      ![0, 1, 0], ![1, 0, 1], ![0, 1, 1]]

/-- The coefficients `εᵢ` on the lines outside the ultraviolet blocks of `X`, zero on the lines of
a block. -/
def fgExtX : FGForest → Fin 9 → ℤ
  | .one | .d => fgExt
  | .a | .ad => ![0, 0, 0, 1, 1, 0, 1, 0, 0]
  | .p | .pa => ![0, 0, 0, 1, 0, 0, 0, 0, 0]
  | .q | .qa => ![0, 0, 0, 0, 0, 0, 1, 0, 0]

/-- The sum of the photon parameters inside the ultraviolet blocks of `X`. -/
def fgDamp : FGForest → (Fin 7 → ℝ) → ℝ
  | .one, _ | .d, _ => 0
  | .a, α | .ad, α => α 2
  | .p, α | .pa, α => α 1 + α 2
  | .q, α | .qa, α => α 0 + α 2

/-- The first Symanzik polynomial of `X`: the product of those of its blocks. -/
def fgUX (X : FGForest) (α : Fin 7 → ℝ) : ℝ := gU (fgLineX X) (fgPad α)

/-- **The sharp exponent of `X`**: on-shell outside the ultraviolet blocks, the photon parameters
inside. For `D` it is the sum of the on-shell exponents of the soft lines and of the lines `2, 5`;
this is also the exponent of the mass part of `A`. -/
noncomputable def fgEX (X : FGForest) (α : Fin 7 → ℝ) : ℝ :=
  gF (fgLineX X) (fgExtX X) (fgPad α) / fgUX X α + fgDamp X α

/-- The means and covariances of `X`, and the dimension. -/
noncomputable def fgPt (X : FGForest) (d : ℂ) (α : Fin 7 → ℝ) : Fin 10 → ℂ :=
  gPt (fgLineX X) (fgExtX X) d (fgPad α)

/-! ### The leading part along `A` -/

/-- The variables with `k₃ = -x (Σₐ vₐ kₐ - e p) + k₃'`, where `k₃'` is independent of `k₁, k₂` and
has the covariance `c₃₃ = X`. The other variables are those of `t`. The momentum of the line `4`
outside the block is `Σₐ vₐ kₐ - e p`. -/
noncomputable def fgShift (v : Fin 2 → ℤ) (e : ℤ) (x : ℂ) (t : Fin 10 → ℂ) :
    Fin 10 → Polynomial ℂ :=
  ![.C (t 0), .C (t 1), .C (x * (e - v 0 * t 0 - v 1 * t 1)), .C (t 3), .C (t 4),
    .C (-x * (v 0 * t 3 + v 1 * t 4)), .C (t 6), .C (-x * (v 0 * t 4 + v 1 * t 6)),
    .X + .C (x ^ 2 * (v 0 ^ 2 * t 3 + 2 * v 0 * v 1 * t 4 + v 1 ^ 2 * t 6)), .C (t 9)]

/-- **The leading coefficient `n₁` of the numerator `N` along `A`**: the coefficient of
`u = 1 / (α₂ + α₅)`, where `c₃₃ = u / 2`. -/
noncomputable def fgRow (N : MvPolynomial (Fin 10) ℤ) (v : Fin 2 → ℤ) (e : ℤ) (x : ℂ)
    (t : Fin 10 → ℂ) : ℂ :=
  (aeval (fgShift v e x t) N).coeff 1 / 2

/-- The momentum `(v, e)` of the line `4` outside the blocks and without the soft momenta. -/
def fgMom : FGForest → (Fin 2 → ℤ) × ℤ
  | .one | .a | .p | .q => (![1, 1], 1)
  | .pa => (![0, 1], 0)
  | .qa => (![1, 0], 0)
  | .d | .ad => (![0, 0], 1)

/-- The numerator on which the last operation of `X` acts: `N`, its leading part along `P` or `Q`,
or the numerator of `D`. -/
noncomputable def fgBase : FGForest → MvPolynomial (Fin 10) ℤ
  | .one | .a => fgNum
  | .p | .pa => weightedHomogeneousComponent fgWtP 5 fgNum
  | .q | .qa => weightedHomogeneousComponent fgWtQ 5 fgNum
  | .d | .ad => fgNumD

/-- `u = 1 / (α₂ + α₅)`. -/
noncomputable def fgu (α : Fin 7 → ℝ) : ℂ := ((1 / (α 2 + α 5) : ℝ) : ℂ)

/-- `x = α₅ / (α₂ + α₅)`. -/
noncomputable def fgx (α : Fin 7 → ℝ) : ℂ := ((α 5 / (α 2 + α 5) : ℝ) : ℂ)

/-- The graph shape `f = 2 + (d² - 4) x / 2` of the mass part of `A`. -/
noncomputable def fgf (d x : ℂ) : ℂ := 2 + (d ^ 2 - 4) * x / 2

/-- The on-shell shape `ρ = x (2 - x) (2 + (d - 2) x)` of the mass part of `A`. -/
noncomputable def fgrho (d x : ℂ) : ℂ := x * (2 - x) * (2 + (d - 2) * x)

/-- The factor `u n₁` of the leading part along `A`, for the forests `a, pa, qa, ad`. -/
noncomputable def fgLead (X : FGForest) (d : ℂ) (α : Fin 7 → ℝ) : ℂ :=
  fgu α * fgRow (fgBase X) (fgMom X).1 (fgMom X).2 (fgx α) (fgPt X d α)

/-! ### Terms -/

/-- The numerator of the term of `X` with its exponentials. In `a` the mass part has the on-shell
exponent `fgEX .d`. -/
noncomputable def fgNumX (X : FGForest) (d : ℂ) (α : Fin 7 → ℝ) : ℂ :=
  match X with
  | .one | .p | .q | .d => (Real.exp (-fgEX X α) : ℂ) * aeval (fgPt X d α) (fgBase X)
  | .pa | .qa | .ad => (Real.exp (-fgEX X α) : ℂ) * fgLead X d α
  | .a =>
    (Real.exp (-fgEX .d α) : ℂ) * (aeval (fgPt .a d α) fgDel *
        (fgu α * fgf d (fgx α) + fgrho d (fgx α))) +
      (Real.exp (-fgEX .a α) : ℂ) * (fgLead .a d α -
        fgu α * fgf d (fgx α) * aeval (fgPt .a d α) fgDel)

/-- **The term of the forest `X`**, without its sign. -/
noncomputable def fgTerm (X : FGForest) (d : ℂ) (α : Fin 7 → ℝ) : ℂ :=
  (∏ i, (α i : ℂ) ^ (fgNu i - 1)) * (fgUX X α : ℂ) ^ (-d / 2) * fgNumX X d α

/-- **The subtracted density of f3g with sharp damping**, with the forests
`1, A, P, Q, PA, QA, D, AD`. -/
noncomputable def fgSharp (d : ℂ) (α : Fin 7 → ℝ) : ℂ :=
  fgTerm .one d α - fgTerm .a d α - fgTerm .p d α - fgTerm .q d α + fgTerm .pa d α +
    fgTerm .qa d α - fgTerm .d d α + fgTerm .ad d α

end QED.ThreeLoopE.SetEF3g
