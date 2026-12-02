/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardLoop
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed

/-! # The directional derivative of the anchored Ward identity -/

public section

open Complex
open scoped Matrix.Norms.Operator

namespace QED.ChainProof.SetDNest

open QED.OneLoop (electronPropagator)
open QED.TwoLoop.Bridge (propDenom propDenom_ne_zero)

@[fun_prop] private theorem sdDiffDenom (M ε : ℝ) {k : ℝ → Fin 4 → ℝ} {h : ℝ}
    (hk : DifferentiableAt ℝ k h) : DifferentiableAt ℝ (fun t => propDenom M ε (k t)) h := by
  unfold propDenom Minkowski.dot
  fun_prop

@[fun_prop] private theorem sdDiffSlash {k : ℝ → Fin 4 → ℝ} {h : ℝ}
    (hk : DifferentiableAt ℝ k h) : DifferentiableAt ℝ (fun t => Dirac.slash (k t)) h := by
  unfold Dirac.slash Minkowski.lower
  fun_prop

@[fun_prop] private theorem sdDiffProp (M ε : ℝ) (hε : 0 < ε) {k : ℝ → Fin 4 → ℝ} {h : ℝ}
    (hk : DifferentiableAt ℝ k h) :
    DifferentiableAt ℝ (fun t => electronPropagator M ε (k t)) h := by
  exact ((sdDiffDenom M ε hk).inv (propDenom_ne_zero hε.ne' _)).smul
    ((differentiableAt_const _).sub (sdDiffSlash hk))

@[fun_prop] private theorem sdDiffTrace {X : ℝ → SetDSpinMatrix} {h : ℝ}
    (hX : DifferentiableAt ℝ X h) :
    DifferentiableAt ℝ (fun t => (X t).trace) h := by
  let T : SetDSpinMatrix →L[ℝ] ℂ := (Matrix.traceLinearMap (Fin 4) ℝ ℂ).toContinuousLinearMap
  exact T.differentiableAt.comp h hX

private theorem sdDiffBoxes (M ε : ℝ) (hε : 0 < ε) (A B C G : SetDSpinMatrix) (L a b : Fin 4 → ℝ)
    {k : ℝ → Fin 4 → ℝ} {h : ℝ} (hk : DifferentiableAt ℝ k h) :
    DifferentiableAt ℝ (fun t => sdAnchoredBoxes M ε A B C G L a b (k t)) h := by
  unfold sdAnchoredBoxes sdGapWords sdTriangleWord
  dsimp only
  fun_prop (disch := assumption)

private theorem sdDiffTriangle (M ε : ℝ) (hε : 0 < ε) (A B C : SetDSpinMatrix) (a b : Fin 4 → ℝ)
    {k : ℝ → Fin 4 → ℝ} {h : ℝ} (hk : DifferentiableAt ℝ k h) :
    DifferentiableAt ℝ (fun t => sdAnchoredTriangle M ε A B C (k t) a b) h := by
  unfold sdAnchoredTriangle sdTriangleWord
  dsimp only
  fun_prop (disch := assumption)

private theorem sdDiffRemainder (M ε : ℝ) (hε : 0 < ε) (A B C : SetDSpinMatrix) (L a b : Fin 4 → ℝ)
    {k : ℝ → Fin 4 → ℝ} {h : ℝ} (hk : DifferentiableAt ℝ k h) :
    DifferentiableAt ℝ (fun t => sdAnchoredRemainder M ε A B C L a b (k t)) h := by
  unfold sdAnchoredRemainder sdGapWords sdTriangleWord
  dsimp only
  fun_prop (disch := solve
    | assumption
    | exact propDenom_ne_zero hε.ne' _
    | exact mul_ne_zero (propDenom_ne_zero hε.ne' _) (propDenom_ne_zero hε.ne' _))

private theorem sdBoxes_add_smul (M ε : ℝ) (A B C G H : SetDSpinMatrix) (z : ℂ)
    (L a b q : Fin 4 → ℝ) :
    sdAnchoredBoxes M ε A B C (G + z • H) L a b q =
      sdAnchoredBoxes M ε A B C G L a b q + z * sdAnchoredBoxes M ε A B C H L a b q := by
  simp only [sdAnchoredBoxes, sdGapWords, sdTriangleWord, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Differentiate the three Ward insertions along the momentum-conserving routing, keeping the
independent photon momenta and the loop origin fixed. -/
theorem sd_anchoredWard_deriv (M ε : ℝ) (hε : 0 < ε) (A B C : SetDSpinMatrix)
    (L a b q v : Fin 4 → ℝ) :
    sdAnchoredBoxes M ε A B C (Dirac.slash v) L a b q =
      -(deriv (fun t : ℝ => sdAnchoredBoxes M ε A B C (Dirac.slash q) L a b (q + t • v)) 0) -
        deriv (fun t : ℝ => sdAnchoredTriangle M ε A B C (q + t • v + L) a b) 0 +
        ((ε : ℂ) * I) *
          deriv (fun t : ℝ => sdAnchoredRemainder M ε A B C L a b (q + t • v)) 0 := by
  let k (t : ℝ) := q + t • v
  let Bq t := sdAnchoredBoxes M ε A B C (Dirac.slash q) L a b (k t)
  let Bv t := sdAnchoredBoxes M ε A B C (Dirac.slash v) L a b (k t)
  let T t := sdAnchoredTriangle M ε A B C (k t + L) a b
  let R t := sdAnchoredRemainder M ε A B C L a b (k t)
  have hk : DifferentiableAt ℝ k 0 := by dsimp [k]; fun_prop
  have hkL : DifferentiableAt ℝ (fun t => k t + L) 0 := hk.add_const L
  have hbq : DifferentiableAt ℝ Bq 0 := sdDiffBoxes M ε hε A B C _ L a b hk
  have hbv : DifferentiableAt ℝ Bv 0 := sdDiffBoxes M ε hε A B C _ L a b hk
  have ht : DifferentiableAt ℝ T 0 := sdDiffTriangle M ε hε A B C a b hkL
  have hr : DifferentiableAt ℝ R 0 := sdDiffRemainder M ε hε A B C L a b hk
  have hw (t : ℝ) : Bq t + (t : ℂ) * Bv t =
      sdAnchoredTriangle M ε A B C L a b - T t + ((ε : ℂ) * I) * R t := by
    have hs : Dirac.slash (k t) = Dirac.slash q + (t : ℂ) • Dirac.slash v := by
      simp only [k, Dirac.slash_add, Dirac.slash_smul]
    simpa only [hs, sdBoxes_add_smul] using sd_anchoredWard M ε hε A B C L a b (k t)
  have hd := congrArg (fun f : ℝ → ℂ => deriv f 0) (funext hw)
  have hBv : HasDerivAt (fun t : ℝ => (t : ℂ) * Bv t) (Bv 0) 0 := by
    change HasDerivAt (fun t : ℝ => t • Bv t) (Bv 0) 0
    exact ((hasDerivAt_id (0 : ℝ)).smul hbv.hasDerivAt).congr_deriv (by simp)
  have hright := ((ht.hasDerivAt.const_sub (sdAnchoredTriangle M ε A B C L a b)).fun_add
    (hr.hasDerivAt.const_mul ((ε : ℂ) * I))).deriv
  rw [(hbq.hasDerivAt.fun_add hBv).deriv, hright] at hd
  have hz : k 0 = q := by simp [k]
  change sdAnchoredBoxes M ε A B C (Dirac.slash v) L a b q =
    -deriv Bq 0 - deriv T 0 + ((ε : ℂ) * I) * deriv R 0
  rw [← hz, ← show Bv 0 = sdAnchoredBoxes M ε A B C (Dirac.slash v) L a b (k 0) from rfl]
  linear_combination hd

private theorem sd_anchoredBoxes_slash (M ε : ℝ) (A B C : SetDSpinMatrix)
    (L a b p q : Fin 4 → ℝ) :
    sdAnchoredBoxes M ε A B C (Dirac.slash p) L a b q =
      ∑ μ, (Minkowski.lower p μ : ℂ) * sdAnchoredBoxes M ε A B C (Dirac.gamma μ) L a b q := by
  simp only [sdAnchoredBoxes, sdGapWords, sdTriangleWord, Dirac.slash, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, mul_add, Finset.sum_add_distrib]

/-- Contracting the derivative with the external momentum is summation against its lower
components. The current matrix stays fixed during differentiation. -/
theorem sd_anchoredBoxes_deriv_slash (M ε : ℝ) (hε : 0 < ε) (A B C : SetDSpinMatrix)
    (L a b q v : Fin 4 → ℝ) :
    deriv (fun t : ℝ => sdAnchoredBoxes M ε A B C (Dirac.slash q) L a b (q + t • v)) 0 =
      ∑ μ, (Minkowski.lower q μ : ℂ) *
        deriv (fun t : ℝ => sdAnchoredBoxes M ε A B C (Dirac.gamma μ) L a b (q + t • v)) 0 := by
  simp only [sd_anchoredBoxes_slash]
  have hk : DifferentiableAt ℝ (fun t : ℝ => q + t • v) 0 := by fun_prop
  exact (HasDerivAt.fun_sum fun μ _ =>
    (sdDiffBoxes M ε hε A B C (Dirac.gamma μ) L a b hk).hasDerivAt.const_mul
      (Minkowski.lower q μ : ℂ)).deriv

end QED.ChainProof.SetDNest

end
