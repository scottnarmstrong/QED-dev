/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopParamNumerator
import QED.ChainProof.SetDCovParam

/-!
# Polynomial equality from regular real momenta

The trace comparison excludes the vanishing loci of the family denominators.
Multiplying by their product allows algebraic continuation to all loop arguments.
-/

public section

open MvPolynomial
open QED.Integration.LoopParam (loopParamEval)

namespace QED.ChainProof.SetDModel

/-- A polynomial identity on real momenta away from finitely many nonzero
denominator polynomials extends to the full polynomial ring. -/
theorem sdModel_polynomial_eq_of_regular_eval {L N : ℕ}
    (D : Fin N → MvPolynomial (Fin L × Fin 4) ℂ)
    (hD : ∀ i, D i ≠ 0) {P Q : MvPolynomial (Fin L × Fin 4) ℂ}
    (h : ∀ k, (∀ i, loopParamEval (D i) k ≠ 0) → loopParamEval P k = loopParamEval Q k) :
    P = Q := by
  let G := ∏ i, D i
  have hG : G ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hD i
  apply mul_left_cancel₀ hG
  apply QED.ChainProof.SetDCov.loopParamEval_ext
  intro k
  simp only [loopParamEval, map_mul]
  by_cases hk : ∀ i, loopParamEval (D i) k ≠ 0
  · exact congrArg (eval (fun j => (k j.1 j.2 : ℂ)) G * ·) (h k hk)
  · push Not at hk
    obtain ⟨i, hi⟩ := hk
    rw [show eval (fun j => (k j.1 j.2 : ℂ)) G = 0 by
      exact (map_prod _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ i) hi)]
    rw [zero_mul, zero_mul]

end QED.ChainProof.SetDModel
