/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblCertStatements
import QED.TotalProof.LblAvgLimit
import QED.TotalProof.LblRemFour

/-!
# The coefficients of the twelve kernels in the invariant variables

`kernelSplit`: the statement `KernelSplit`, from `kernel_eq_four` by comparing the coefficients.
-/

public section

namespace QED.TotalProof.Lbl

variable {Q₁ Q₂ t : ℝ}

private theorem coefX_eq (h1 : Q₁ ≠ 0) (h2 : Q₂ ≠ 0) (i : Fin 12) :
    coefX Q₁ Q₂ t i = certX (Q₁ ^ 2) (Q₂ ^ 2) (-(Q₁ * Q₂ * t)) i := by
  have e : Q₁ ^ 2 + Q₂ ^ 2 - 2 * -(Q₁ * Q₂ * t) = Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 := by ring
  fin_cases i <;> simp only [coefX, certX, e, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta,
    Fin.mk_one] <;> field_simp <;> ring

private theorem coefA_eq (h1 : Q₁ ≠ 0) (h2 : Q₂ ≠ 0) (i : Fin 12) :
    coefA Q₁ Q₂ t i = certA (Q₁ ^ 2) (Q₂ ^ 2) (-(Q₁ * Q₂ * t)) i := by
  have e : Q₁ ^ 2 + Q₂ ^ 2 - 2 * -(Q₁ * Q₂ * t) = Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 := by ring
  fin_cases i <;> simp only [coefA, certA, e, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta,
    Fin.mk_one] <;> field_simp <;> ring

private theorem coefB_eq (h1 : Q₁ ≠ 0) (h2 : Q₂ ≠ 0) (i : Fin 12) :
    coefB Q₁ Q₂ t i = certB (Q₁ ^ 2) (Q₂ ^ 2) (-(Q₁ * Q₂ * t)) i := by
  have e : Q₁ ^ 2 + Q₂ ^ 2 - 2 * -(Q₁ * Q₂ * t) = Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 := by ring
  fin_cases i <;> simp only [coefB, certB, e, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta,
    Fin.mk_one] <;> field_simp <;> ring

private theorem coef0_eq (h1 : Q₁ ≠ 0) (h2 : Q₂ ≠ 0) (i : Fin 12) :
    coef0 Q₁ Q₂ t i = certO (Q₁ ^ 2) (Q₂ ^ 2) (-(Q₁ * Q₂ * t)) i := by
  have e : Q₁ ^ 2 + Q₂ ^ 2 - 2 * -(Q₁ * Q₂ * t) = Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 := by ring
  fin_cases i <;> simp only [coef0, certO, e, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta,
    Fin.mk_one] <;> field_simp <;> ring

/-- The twelve kernels in terms of the four functions. -/
theorem kernelSplit : KernelSplit := by
  intro Q₁ Q₂ t m h1 h2 ht _ hm i
  have hS : Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2 ≠ 0 := (thirdSq_pos h1 h2 ht).ne'
  rw [kernel_eq_four h1.ne' h2.ne' hm.ne' hS i, coefX_eq h1.ne' h2.ne',
    coefA_eq h1.ne' h2.ne', coefB_eq h1.ne' h2.ne', coef0_eq h1.ne' h2.ne']
  rfl

end QED.TotalProof.Lbl

end
