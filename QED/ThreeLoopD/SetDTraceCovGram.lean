/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCovNumerator
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Scalar-product to label map for set (d)

The Gram matrix, with ordered basis (p,k_1,k_2,L), is recovered from the
denominators listed in `QED/ThreeLoopD/SetDCertFamily.lean`. The table
uses twice each scalar product to keep its polynomial coefficients integral.
-/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Algebra.DiracTrace

/-- Twice the Gram matrix written in the set (d) family denominator variables. -/
@[expose] def sdTraceGramTwice {R : Type*} [Ring R] (D : Fin 9 → R) :
    Fin 4 → Fin 4 → R :=
  ![![-2, D 0 - D 3, D 2 - D 0 + D 3 - D 4, D 8 - D 5 + 2],
    ![D 0 - D 3, 2 * D 0, D 2 - D 0 - D 1, D 6 - D 5 - D 0],
    ![D 2 - D 0 + D 3 - D 4, D 2 - D 0 - D 1, 2 * D 1, D 7 - D 6 - D 2 + D 0],
    ![D 8 - D 5 + 2, D 6 - D 5 - D 0, D 7 - D 6 - D 2 + D 0, 2 * D 5 - 2]]

/-- The denominator map gives the physical Gram matrix on unit-shell momenta. -/
theorem sdTraceGramTwice_eq_dotV (k₁ k₂ L : Fin 4 → ℂ) (i j : Fin 4) :
    sdTraceGramTwice (sdTraceDen k₁ k₂ L) i j =
      2 * dotV (![sdUnitRestMomentum, k₁, k₂, L] i) (![sdUnitRestMomentum, k₁, k₂, L] j) := by
  fin_cases i <;> fin_cases j <;>
    simp [sdTraceGramTwice, sdTraceDen, dotV, Minkowski.metric, Fin.sum_univ_four,
      sdUnitRestMomentum, Pi.add_apply, Pi.sub_apply, Matrix.vecHead, Matrix.vecTail] <;> ring

end QED.ThreeLoopD.SetDTrace

end
