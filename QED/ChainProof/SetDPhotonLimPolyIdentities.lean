/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimPolynomials
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Exact identities for the grouped Symanzik polynomials -/

public section

open Matrix
open QED.Integration.LoopParam

namespace QED.ChainProof.SetDWard

/-- The soft Gram determinant has the stated grouped polynomial coefficients. -/
theorem sd_softU_eval (o : Bool) (z : Fin 8 → ℝ) :
    symanzikU (sdSoftAlpha o) z = sdSoftEval (sdSoftUTerms o) z := by
  cases o <;>
    norm_num [symanzikU, Matrix.det_fin_three, symanzikMatrix, Fin.sum_univ_succ,
      sdSoftAlpha, sdSoftRows, sdSoftUTerms, sdSoftEval] <;> ring

/-- Each row variance numerator has the stated grouped coefficients. -/
theorem sd_softH_eval (o : Bool) (z : Fin 8 → ℝ) (i : Fin 8) :
    sdSoftAlpha o i ⬝ᵥ (symanzikMatrix (sdSoftAlpha o) z).adjugate *ᵥ sdSoftAlpha o i =
      sdSoftEval (sdSoftHTerms o i) z := by
  cases o <;> fin_cases i <;>
    norm_num [Matrix.adjugate_fin_three, symanzikMatrix, dotProduct, mulVec,
      Fin.sum_univ_succ, sdSoftAlpha, sdSoftRows, sdSoftHTerms, sdSoftEval] <;> ring

/-- Each time shift numerator has the stated signed coefficients. -/
theorem sd_softS_eval (o : Bool) (z : Fin 8 → ℝ) (i : Fin 8) :
    sdSoftAlpha o i ⬝ᵥ (symanzikMatrix (sdSoftAlpha o) z).adjugate *ᵥ
      coefVec (sdSoftAlpha o) z sdSoftTime = sdSoftEval (sdSoftSTerms o i) z := by
  cases o <;> fin_cases i <;>
    norm_num [Matrix.adjugate_fin_three, symanzikMatrix, dotProduct, mulVec,
      Fin.sum_univ_succ, coefVec, sdSoftTime, sdSoftAlpha, sdSoftRows, sdSoftSTerms,
      sdSoftEval] <;> ring

/-- The unit-mass soft remainder numerator has the stated nonnegative coefficients. -/
theorem sd_softF_eval (o : Bool) (z : Fin 8 → ℝ) :
    symanzikU (sdSoftAlpha o) z * (z 5 + z 6 + z 7) +
      (coefVec (sdSoftAlpha o) z sdSoftTime) ⬝ᵥ
        (symanzikMatrix (sdSoftAlpha o) z).adjugate *ᵥ
          (coefVec (sdSoftAlpha o) z sdSoftTime) =
      sdSoftEval (sdSoftFTerms o) z := by
  cases o <;>
    norm_num [sd_softU_eval, Matrix.adjugate_fin_three, symanzikMatrix, dotProduct,
      mulVec, Fin.sum_univ_succ, coefVec, sdSoftTime, sdSoftAlpha, sdSoftRows,
      sdSoftUTerms, sdSoftFTerms, sdSoftEval] <;> ring

end QED.ChainProof.SetDWard

end
