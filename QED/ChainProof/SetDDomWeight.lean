/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomMajorant
public import QED.ChainProof.SetDDomTerm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Schwinger weights in logarithmic form

The powers of the eight Schwinger parameters, and the product majorant, are exponentials of the
logarithmic quantities used in the uniform bound.
-/

public section

open Complex

namespace QED.ChainProof.SetDModel

/-- The parent exponents on the face. -/
@[expose] def domParent : Fin 8 → ℤ := ![1, 1, 1, 1, 1, 2, 2, 2]

variable {x : Fin 8 → ℝ} (hx : ∀ i, 0 < x i)

include hx

theorem domFace_snoc : (Fin.snoc x 0 : Fin 9 → ℝ) ∈ domFace := by
  refine ⟨fun i hi => ?_, rfl⟩
  obtain ⟨j, rfl⟩ : ∃ j : Fin 8, i = j.castSucc :=
    ⟨i.castPred hi, (Fin.castSucc_castPred i hi).symm⟩
  rw [Fin.snoc_castSucc]
  exact hx j

omit hx in
private theorem exp_inv (a b : ℝ) (hb : 0 < b) : Real.exp a * b⁻¹ = Real.exp (a - Real.log b) := by
  rw [Real.exp_sub, Real.exp_log hb, div_eq_mul_inv]

theorem domPower_norm (lam : ℂ) :
    ∏ i : Fin 8, ‖(x i : ℂ) ^ ((domParent i : ℂ) + 2 * lam - 1)‖ =
      Real.exp (domDegree lam.re (Fin.snoc x 0)) * ∏ i, (x i)⁻¹ := by
  have h (i : Fin 8) : ‖(x i : ℂ) ^ ((domParent i : ℂ) + 2 * lam - 1)‖ =
      Real.exp (((domParent i : ℝ) + 2 * lam.re) * Real.log (x i)) * (x i)⁻¹ := by
    have hre : ((domParent i : ℂ) + 2 * lam - 1).re = (domParent i : ℝ) + 2 * lam.re - 1 := by
      simp
    rw [norm_cpow_eq_rpow_re_of_pos (hx i), hre, Real.rpow_def_of_pos (hx i), exp_inv _ _ (hx i)]
    congr 1
    ring
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 2
  rw [Fin.sum_univ_eight]
  change _ = Real.log (x 0) + Real.log (x 1) + Real.log (x 2) + Real.log (x 3) + Real.log (x 4) +
    Real.log (x 5) + Real.log (x 6) + Real.log (x 7) + Real.log (x 5) + Real.log (x 6) +
    Real.log (x 7) + 2 * lam.re * (Real.log (x 0) + Real.log (x 1) + Real.log (x 2) +
      Real.log (x 3) + Real.log (x 4) + Real.log (x 5) + Real.log (x 6) + Real.log (x 7))
  simp [domParent]
  ring

omit hx in
theorem domTail_prod : Real.exp (-(1 / 32) * domSize (Fin.snoc x 0)) * ∏ i, (x i)⁻¹ =
    ∏ i, domTail (x i) := by
  simp only [domTail, div_eq_mul_inv _ (x _)]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 2
  rw [Fin.sum_univ_eight]
  change -(1 / 32) * (|Real.log (x 0)| + |Real.log (x 1)| + |Real.log (x 2)| + |Real.log (x 3)| +
    |Real.log (x 4)| + |Real.log (x 5)| + |Real.log (x 6)| + |Real.log (x 7)|) = _
  ring

end QED.ChainProof.SetDModel
