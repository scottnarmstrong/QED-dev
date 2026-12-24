/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussLift
public import QED.ThreeLoopE.SetEGaussRun
public import QED.ThreeLoopE.SetECertF3bData3
public import QED.ThreeLoopE.SetETraceCompletionABC
public import QED.ThreeLoopE.SetEF3bSharpTable
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The parametric density of the family f3b, with sharp damping

The family f3b has the photon lines `0, 1, 2` and the electron lines `3, …, 6`, with the powers
`ν = (1, 1, 1, 2, 2, 3, 2)` (`bNu`). The conventions are those of `QED.ThreeLoopE.SetEGaussLift`.

**Forests.** The ultraviolet blocks are the self-energy `A = {2, 6}` and the vertex blocks
`B = {0, 3, 4}` and `P = {1, 2, 4, 5, 6}`. The soft letters are `D` (photons `0, 1`, electron lines
`3, 4, 5`) and `E` (photon `1`, electron line `5`). There are fourteen forests, `S` and `S ∪ {A}`
with `S` one of `1, P, B, D, E, BE, DE` (`BCore`). The forests `BD, ABD, BDE, ABDE` have
coefficient zero and are omitted.

**Terms** (ruling D-70). The ultraviolet letters come first (`P` before `A`), then `D`, then `E`.
* A sharp letter is the leading coefficient of its block with the exact power of the block, times the
  exponential of minus the photon parameters of the block.
* `A` keeps the on-shell mass: with `x = α₆ / (α₂ + α₆)`, `f = 2 + (d² - 4) x / 2`,
  `ρ = x (2 - x) (2 + (d - 2) x)` and the insertion `Δ` its two parts are `Δ (f / V + ρ)` with the
  on-shell exponential, and the leading row minus `Δ f / V` with `exp (-α₂)`. The insertion is zero
  in the forests with `P` or `D`.
* Soft letters are undamped, and `E` acts on the term of `D` as it stands.

**Variables.** `V, W, T` are the block parameters of `k₃`, of `k₁` at fixed `k₂`, and of `k₂`. The
numerators are polynomials in the eight variables of `bPt`, obtained from the general numerator
(`gOpPow`) by the substitution `bPsi`. No numerator is expanded here.

**Constants.** `∏ Γ(νᵢ) = 2` is left out of the density. The family constant is
`setEConst d / ∏ Γ(νᵢ)`, which is `1 / 6144` at `d = 4`. This value is in Lean:
`QED.ChainProof.SetEThree.familyDiagLink_f3b` gives the value of the diagrams of f3b with this
factor and the density `bTerm .one false 4`. For other `d` the factor is an offline derivation
(`docs/campaign/SETE-NORMALIZATION.md`), which no theorem assumes.

`bTerm_one` ties the first term to the certificate labels. At `d ≠ 4` the numerator uses
`QED.ThreeLoopE.SetETrace.f3bScalelessCompletion`; its relation to a trace is not proved in Lean,
and (HE₆) does not assume it.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3b

open MvPolynomial QED.Algebra.IBPCert SetEGauss

/-! ### Lines, labels and the unsubtracted density -/

/-- The powers of the seven lines. -/
def bNu : Fin 7 → ℕ := ![1, 1, 1, 2, 2, 3, 2]

/-- The loop momentum `ℓᵢ` of each of the nine denominators, in terms of `k₁, k₂, k₃`. -/
def bLine : Fin 9 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![0, 1, 1],
    ![1, 0, 1], ![0, 1, 1]]

/-- The coefficient `εᵢ` of the external momentum on each line. -/
def bExt : Fin 9 → ℤ := ![0, 0, 0, 1, 1, 1, 1, 0, 0]

/-- The seven parameters, with zeros on the numerator-only denominators. -/
def bPad (α : Fin 7 → ℝ) : Fin 9 → ℝ := ![α 0, α 1, α 2, α 3, α 4, α 5, α 6, 0, 0]

/-- The powers to which the labels are lifted, as a list. -/
def bNuL : List ℤ := [1, 1, 1, 2, 2, 3, 2, 0, 0]

/-- The powers of the reduced graph without the lines `2, 6`, as a list. -/
def bNuR : List ℤ := [1, 1, 0, 2, 2, 3, 0, 0, 0]

/-- The labels of the full numerator: the certificate target and the scaleless labels. -/
noncomputable def bLabels : LinComb := SetECert.f3bTarget ++ SetETrace.f3bScalelessCompletion

/-- The sign `(-1) ^ Σ tᵢ` between the denominators of the certificate and the `Dᵢ`. -/
def bLiftSign (t : List ℤ) : ℤ := if t.sum % 2 = 0 then 1 else -1

/-- The Gaussian mean of a combination of labels lifted to the powers `ν`, a polynomial in the means
`s₁, s₂, s₃`, the covariances `c₁₁, c₁₂, c₁₃, c₂₂, c₂₃, c₃₃` and the dimension. -/
noncomputable def bMean (ν : List ℤ) (l : LinComb) : MvPolynomial (Fin 10) ℤ :=
  (l.map fun t => C (bLiftSign t.1) * gDim t.2 * gOpPow bLine bExt (gPow ν t.1)).sum

/-- **The lifted numerator of f3b.** -/
noncomputable def bNum : MvPolynomial (Fin 10) ℤ := bMean bNuL bLabels

/-- **The mass insertion `Δ`** in the reduced graph, lifted to the powers of f3b. -/
noncomputable def bDel : MvPolynomial (Fin 10) ℤ := bMean bNuR bDelLabels

/-- The product `∏ αᵢ ^ (νᵢ - 1)`. -/
noncomputable def bPre (α : Fin 7 → ℝ) : ℂ := ∏ i, (α i : ℂ) ^ (bNu i - 1)

/-- The sum over the labels `t` of `cₜ(d) (-1) ^ Σ tᵢ E[∏ Dᵢ ^ (νᵢ - tᵢ)]`, where the insertion of
`Dᵢ` is `-∂ᵢ`. -/
noncomputable def bLiftNum (d : ℂ) (α : Fin 7 → ℝ) : ℂ :=
  (bLabels.map fun t => Poly.eval d t.2 * (bLiftSign t.1 : ℂ) *
    (gInsPow (gPow bNuL t.1) (gGauss bLine bExt d) (bPad α) /
      gGauss bLine bExt d (bPad α))).sum

/-- **The unsubtracted density of f3b**: the parametric integrand of the labels, without the factor
`1 / ∏ Γ(νᵢ) = 1 / 2`. -/
noncomputable def bBare (d : ℂ) (α : Fin 7 → ℝ) : ℂ :=
  bPre α * gGauss bLine bExt d (bPad α) * bLiftNum d α

/-! ### Block variables -/

/-- The forests without the letter `A`. -/
inductive BCore
  | one | p | b | d | e | be | de
  deriving DecidableEq

/-- The means and covariances in the block variables `z, w, p, q, y, u, x, d` of `bPt`: given `k₂`,
the means of `k₁, k₃` are `q - y k₂` and `x (1 - k₂)`, and their covariances are `p`, `u`. -/
noncomputable def bPsi : Fin 10 → MvPolynomial (Fin 8) ℤ :=
  ![X 3 - X 4 * X 0, X 0, X 6 * (1 - X 0), X 2 + X 4 ^ 2 * X 1, -(X 4 * X 1), X 4 * X 6 * X 1,
    X 1, -(X 6 * X 1), X 5 + X 6 ^ 2 * X 1, X 7]

/-- A numerator in the block variables. -/
noncomputable def bBlk (N : MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 8) ℤ := aeval bPsi N

/-- One if the line `4` still depends on both loop momenta `k₁, k₂`, zero if `B` or `E` is
contracted. -/
def bTau : BCore → ℝ
  | .one | .p | .d => 1
  | .b | .e | .be | .de => 0

/-- One if the line `6` still depends on `k₂`, zero if `A` or a soft letter decouples it. -/
def bRho : BCore → Bool → ℝ
  | .one, false | .p, false | .b, false => 1
  | _, _ => 0

/-- The block parameter of `k₃`. -/
def bV (α : Fin 7 → ℝ) : ℝ := α 2 + α 6

/-- The fraction `x` of the electron line in the block `A`. -/
noncomputable def bX (α : Fin 7 → ℝ) : ℝ := α 6 / bV α

/-- The block parameter of `k₁`; in the forests with `P` the line `4` belongs to `k₂`. -/
def bW : BCore → (Fin 7 → ℝ) → ℝ
  | .p, α => α 0 + α 3
  | _, α => α 0 + α 3 + α 4

/-- The mean of `k₁` at `k₂ = 0`. -/
noncomputable def bQ : BCore → (Fin 7 → ℝ) → ℝ
  | .p, α => α 3 / bW .p α
  | S, α => (α 3 + α 4) / bW S α

/-- The response of `k₁` to `k₂`. -/
noncomputable def bY : BCore → (Fin 7 → ℝ) → ℝ
  | .p, _ => 0
  | S, α => α 4 / bW S α

/-- The block parameter of `k₂`. -/
noncomputable def bT : BCore → Bool → (Fin 7 → ℝ) → ℝ
  | .p, a, α => α 1 + α 4 + α 5 + bRho .p a * (α 2 * α 6 / bV α)
  | S, a, α => α 1 + α 5 + bTau S * (α 4 * (α 0 + α 3) / bW S α) + bRho S a * (α 2 * α 6 / bV α)

/-- The mean of `k₂`; it is zero inside the block `P`. -/
noncomputable def bZ : BCore → Bool → (Fin 7 → ℝ) → ℝ
  | .p, _, _ => 0
  | S, a, α => (α 5 + bTau S * (α 4 * α 0 / bW S α) + bRho S a * (α 2 * α 6 / bV α)) / bT S a α

/-- The values of the block variables
`z, w = 1 / (2 T), p = 1 / (2 W), q, y, u = 1 / (2 V), x, d`. -/
noncomputable def bPt (S : BCore) (a : Bool) (d : ℂ) (α : Fin 7 → ℝ) : Fin 8 → ℂ :=
  ![(bZ S a α : ℂ), ((1 / (2 * bT S a α) : ℝ) : ℂ), ((1 / (2 * bW S α) : ℝ) : ℂ), (bQ S α : ℂ),
    (bY S α : ℂ), ((1 / (2 * bV α) : ℝ) : ℂ), (bX α : ℂ), d]

/-! ### The letters on numerators -/

/-- The leading coefficient along `P`: degree five in `c₂₂, c₂₃, c₃₃`. -/
noncomputable def bOpP (N : MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  weightedHomogeneousComponent (![0, 0, 0, 0, 0, 0, 1, 1, 1, 0] : Fin 10 → ℕ) 5 N

/-- The leading coefficient along `B`: degree three in `p`. -/
noncomputable def bOpB (N : MvPolynomial (Fin 8) ℤ) : MvPolynomial (Fin 8) ℤ :=
  weightedHomogeneousComponent (![0, 0, 1, 0, 0, 0, 0, 0] : Fin 8 → ℕ) 3 N

/-- The leading row along `A`: degree one in `u`. -/
noncomputable def bOpA (N : MvPolynomial (Fin 8) ℤ) : MvPolynomial (Fin 8) ℤ :=
  weightedHomogeneousComponent (![0, 0, 0, 0, 0, 1, 0, 0] : Fin 8 → ℕ) 1 N

/-- **Twice the soft letter `E`**: twice the lift `2 z - z² + d w` of the label `(1; 2)` of the
photon `1`, times half the coefficient of `z` at `z = w = 0`. -/
noncomputable def bOpE (N : MvPolynomial (Fin 8) ℤ) : MvPolynomial (Fin 8) ℤ :=
  aeval (![0, 0, X 2, X 3, X 4, X 5, X 6, X 7] : Fin 8 → MvPolynomial (Fin 8) ℤ) (pderiv 0 N) *
    (2 * X 0 - X 0 ^ 2 + X 7 * X 1)

/-- **Sixteen times the soft letter `D`**: the lift `E[D₃ D₄ D₅]` of the label `[1, 2, 1]`, with its
exact denominators, times twice the coefficient of `z q²` at `z = w = p = q = y = 0`. The leading
part of the lift contains `8 z q²`. -/
noncomputable def bOpD (N : MvPolynomial (Fin 8) ℤ) : MvPolynomial (Fin 8) ℤ :=
  aeval (![0, 0, 0, 0, 0, X 5, X 6, X 7] : Fin 8 → MvPolynomial (Fin 8) ℤ)
      (pderiv 3 (pderiv 3 (pderiv 0 N))) *
    bBlk (gOpPow bLine bExt ![0, 0, 0, 1, 1, 1, 0, 0, 0])

/-- The letters of `S` on a numerator, ultraviolet letters first, then `D`, then `E`. -/
noncomputable def bCoreNum (N : MvPolynomial (Fin 10) ℤ) : BCore → MvPolynomial (Fin 8) ℤ
  | .one => bBlk N
  | .p => bBlk (bOpP N)
  | .b => bOpB (bBlk N)
  | .d => bOpD (bBlk N)
  | .e => bOpE (bBlk N)
  | .be => bOpE (bOpB (bBlk N))
  | .de => bOpE (bOpD (bBlk N))

/-- The factor left out in `bOpD` and `bOpE`. -/
noncomputable def bScale : BCore → ℂ
  | .one | .p | .b => 1
  | .d => 1 / 16
  | .e | .be => 1 / 2
  | .de => 1 / 32

/-- The mass insertion that belongs to `S`. It is zero with `P`, since `Δ` has degree at most three
in `c₂₂, c₂₃, c₃₃` and the critical degree is four, and with `D`, since `Δ` has no critical part. -/
noncomputable def bIns : BCore → MvPolynomial (Fin 8) ℤ
  | .p | .d | .de => 0
  | S => bCoreNum bDel S

/-! ### Terms -/

/-- The exponent outside the block `A`: on-shell, with the photon parameter instead in a sharp
block. For `P` the photon parameter `α₂` belongs to `bEA`. -/
noncomputable def bEO : BCore → Bool → (Fin 7 → ℝ) → ℝ
  | .p, _, α => α 1 + bW .p α * bQ .p α ^ 2
  | .b, a, α => α 0 + bT .b a α * bZ .b a α ^ 2
  | .be, a, α => α 0 + bT .be a α * bZ .be a α ^ 2
  | S, a, α => bW S α * bQ S α ^ 2 + bT S a α * bZ S a α ^ 2

/-- The on-shell exponent of the block `A`. -/
noncomputable def bEA (α : Fin 7 → ℝ) : ℝ := bV α * bX α ^ 2

/-- The first Symanzik polynomial of a term, the product of those of its blocks. -/
noncomputable def bU (S : BCore) (a : Bool) (α : Fin 7 → ℝ) : ℝ := bV α * bW S α * bT S a α

/-- The common factor of a term. -/
noncomputable def bFac (S : BCore) (a : Bool) (d : ℂ) (α : Fin 7 → ℝ) : ℂ :=
  bPre α * (bU S a α : ℂ) ^ (-d / 2) * (Real.exp (-bEO S a α) : ℂ) * bScale S

/-- The leading mass shape `f = 2 + (d² - 4) x / 2`, divided by `V`. -/
noncomputable def bShF (d : ℂ) (α : Fin 7 → ℝ) : ℂ :=
  (2 + (d ^ 2 - 4) * (bX α : ℂ) / 2) / (bV α : ℂ)

/-- The rest `ρ = x (2 - x) (2 + (d - 2) x)` of the on-shell mass shape. -/
noncomputable def bShR (d : ℂ) (α : Fin 7 → ℝ) : ℂ :=
  (bX α : ℂ) * (2 - (bX α : ℂ)) * (2 + (d - 2) * (bX α : ℂ))

/-- **The term of the forest `S` (`a = false`) or `S ∪ {A}` (`a = true`)**, without its sign. -/
noncomputable def bTerm (S : BCore) : Bool → ℂ → (Fin 7 → ℝ) → ℂ
  | false, d, α => bFac S false d α *
      (Real.exp (-(match S with | .p => α 2 | _ => bEA α)) : ℂ) *
        aeval (bPt S false d α) (bCoreNum bNum S)
  | true, d, α => bFac S true d α *
      ((Real.exp (-bEA α) : ℂ) * (aeval (bPt S true d α) (bIns S) * (bShF d α + bShR d α)) +
        (Real.exp (-α 2) : ℂ) * (aeval (bPt S true d α) (bOpA (bCoreNum bNum S)) -
          aeval (bPt S true d α) (bIns S) * bShF d α))

/-- The contribution of `S` and `S ∪ {A}`, up to the sign of `S`. -/
noncomputable def bPair (S : BCore) (d : ℂ) (α : Fin 7 → ℝ) : ℂ :=
  bTerm S false d α - bTerm S true d α

/-- **The subtracted density of f3b with sharp damping**: the signed sum of the fourteen terms. -/
noncomputable def bSharp (d : ℂ) (α : Fin 7 → ℝ) : ℂ :=
  bPair .one d α - bPair .p d α - bPair .b d α - bPair .d d α - bPair .e d α + bPair .be d α +
    bPair .de d α

/-! ### The first term is the unsubtracted density -/

variable {α : Fin 7 → ℝ}

private theorem mat_eq (α : Fin 7 → ℝ) : gMat bLine (bPad α) =
    !![α 0 + α 3 + α 4, α 4, 0; α 4, α 1 + α 4 + α 5 + α 6, α 6; 0, α 6, α 2 + α 6] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gMat, bLine, bPad, Fin.sum_univ_succ] <;> ring

private theorem vec_eq (α : Fin 7 → ℝ) :
    gVec bLine bExt (bPad α) = ![α 3 + α 4, α 4 + α 5 + α 6, α 6] := by
  ext i
  fin_cases i <;> simp [gVec, bLine, bExt, bPad, Fin.sum_univ_succ]; ring

private theorem pos_blocks (h : ∀ i, 0 < α i) :
    0 < bV α ∧ 0 < bW .one α ∧ 0 < bT .one false α := by
  have := h 0; have := h 1; have := h 2; have := h 3
  have := h 4; have := h 5; have := h 6
  have hV : 0 < bV α := by unfold bV; positivity
  have hW : 0 < bW .one α := by unfold bW; positivity
  refine ⟨hV, hW, ?_⟩
  simp only [bT, bTau, bRho]
  positivity

/-- The product of the block parameters is the first Symanzik polynomial. -/
theorem bU_one (h : ∀ i, 0 < α i) : gU bLine (bPad α) = bU .one false α := by
  obtain ⟨hV, hW, -⟩ := pos_blocks h
  simp only [bV, bW] at hV hW
  simp only [gU, mat_eq, Matrix.det_fin_three, bU, bT, bTau, bRho, bV, bW]
  simp
  field_simp
  ring

theorem gU_bLine_pos (h : ∀ i, 0 < α i) : 0 < gU bLine (bPad α) := by
  obtain ⟨hV, hW, hT⟩ := pos_blocks h
  rw [bU_one h]
  exact mul_pos (mul_pos hV hW) hT

/-- The photon parameters in terms of the block parameters. -/
private theorem photon_eq (α : Fin 7 → ℝ) :
    α 2 = bV α - α 6 ∧ α 0 = bW .one α - α 3 - α 4 ∧
      α 1 = bT .one false α - α 5 - α 4 * (bW .one α - α 4) / bW .one α -
        (bV α - α 6) * α 6 / bV α := by
  refine ⟨by simp only [bV]; ring, by simp only [bW]; ring, ?_⟩
  simp only [bT, bTau, bRho, bV, bW]
  ring

/-- The means of the full graph in the block variables. -/
private theorem gS_eq (h : ∀ i, 0 < α i) (j : Fin 3) :
    gS bLine bExt (bPad α) j =
      ![bQ .one α - bY .one α * bZ .one false α, bZ .one false α,
        bX α * (1 - bZ .one false α)] j := by
  obtain ⟨hV, hW, hT⟩ := pos_blocks h
  obtain ⟨e2, e0, e1⟩ := photon_eq α
  simp only [gS, mat_eq, vec_eq, bU_one h, bU, bQ, bY, bX, bZ, bTau, bRho]
  generalize bV α = V at *
  generalize bW .one α = W at *
  generalize bT .one false α = T at *
  have := hV.ne'; have := hW.ne'; have := hT.ne'
  simp only [e0, e1, e2]
  fin_cases j <;>
    simp [Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp <;> ring

/-- The covariances of the full graph in the block variables. -/
private theorem gC_eq (h : ∀ i, 0 < α i) (j k : Fin 3) :
    gC bLine (bPad α) j k =
      (!![1 / (2 * bW .one α) + bY .one α ^ 2 * (1 / (2 * bT .one false α)),
          -(bY .one α * (1 / (2 * bT .one false α))),
          bY .one α * bX α * (1 / (2 * bT .one false α));
        -(bY .one α * (1 / (2 * bT .one false α))), 1 / (2 * bT .one false α),
          -(bX α * (1 / (2 * bT .one false α)));
        bY .one α * bX α * (1 / (2 * bT .one false α)), -(bX α * (1 / (2 * bT .one false α))),
          1 / (2 * bV α) + bX α ^ 2 * (1 / (2 * bT .one false α))] :
        Matrix (Fin 3) (Fin 3) ℝ) j k := by
  obtain ⟨hV, hW, hT⟩ := pos_blocks h
  obtain ⟨e2, e0, e1⟩ := photon_eq α
  simp only [gC, mat_eq, bU_one h, bU, bY, bX]
  generalize bV α = V at *
  generalize bW .one α = W at *
  generalize bT .one false α = T at *
  have := hV.ne'; have := hW.ne'; have := hT.ne'
  simp only [e0, e1, e2]
  fin_cases j <;> fin_cases k <;> simp [Matrix.adjugate_fin_three] <;> field_simp <;> ring

/-- The means and covariances of the full graph in the block variables. -/
theorem gPt_eq_bPsi (h : ∀ i, 0 < α i) (d : ℂ) (i : Fin 10) :
    gPt bLine bExt d (bPad α) i = aeval (bPt .one false d α) (bPsi i) := by
  fin_cases i <;> simp [gPt, gS_eq h, gC_eq h, bPsi, bPt]

/-- The on-shell exponents of the blocks add up to that of the graph. -/
theorem bE_one (h : ∀ i, 0 < α i) :
    gF bLine bExt (bPad α) / gU bLine (bPad α) = bEO .one false α + bEA α := by
  have e : gF bLine bExt (bPad α) / gU bLine (bPad α) =
      ∑ j, gVec bLine bExt (bPad α) j * gS bLine bExt (bPad α) j := by
    simp only [gF, dotProduct, gS, Fin.sum_univ_three]
    ring
  obtain ⟨hV, hW, hT⟩ := pos_blocks h
  obtain ⟨e2, e0, -⟩ := photon_eq α
  simp only [e, gS_eq h, vec_eq, Fin.sum_univ_three, bEO, bEA, bQ, bY, bX, bZ, bTau, bRho]
  generalize bV α = V at *
  generalize bW .one α = W at *
  generalize bT .one false α = T at *
  have := hV.ne'; have := hW.ne'; have := hT.ne'
  simp only [e0, e2]
  simp
  field_simp
  ring

theorem aeval_bBlk (h : ∀ i, 0 < α i) (d : ℂ) (N : MvPolynomial (Fin 10) ℤ) :
    aeval (bPt .one false d α) (bBlk N) = aeval (gPt bLine bExt d (bPad α)) N := by
  have e : (aeval (bPt .one false d α)).comp (aeval bPsi) =
      (aeval (gPt bLine bExt d (bPad α)) : MvPolynomial (Fin 10) ℤ →ₐ[ℤ] ℂ) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [gPt_eq_bPsi h d i]
  exact DFunLike.congr_fun e N

/-- **`bNum` is the Gaussian mean of the lifted labels, for every complex `d`.** -/
theorem bLiftNum_eq (d : ℂ) (h : ∀ i, 0 < α i) :
    bLiftNum d α = aeval (gPt bLine bExt d (bPad α)) bNum :=
  gLift_eq d (gU_bLine_pos h) bLiftSign (gPow bNuL) bLabels

/-- **The term of the empty forest is the unsubtracted density of the labels.** -/
theorem bTerm_one (d : ℂ) (h : ∀ i, 0 < α i) : bTerm .one false d α = bBare d α := by
  rw [bBare, bLiftNum_eq d h, gGauss, bE_one h, bU_one h]
  simp only [bTerm, bFac, bScale, bCoreNum, aeval_bBlk h, neg_add, Real.exp_add]
  push_cast
  ring

end QED.ThreeLoopE.SetEF3b
