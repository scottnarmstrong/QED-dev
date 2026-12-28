/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.Convergence
public import QED.FourLoop.LoopA.EquationData
public import QED.FourLoop.LoopA.Equations

/-!
# The equations of the functions which do not depend on the squared mass

Eleven of the 57 functions are constant, and their equations say that the derivative is zero.
-/

public section

namespace QED.FourLoop.LoopA

open QED.FourLoop.Passage (evp)
open QED.FourLoop.Passage.Leg (eqLead eqCoef)
open QED.FourLoop.LoopA.Families QED.FourLoop.LoopB QED.FourLoop.LoopB.Passage

/-- The numbers of the constant functions. -/
@[expose] def constants : List (Fin 57) := [7, 12, 21, 25, 37, 39, 45, 46, 48, 54, 56]

private theorem zero_ok : ∀ i ∈ constants, ∀ j : Fin 57, zeroL (eqCoef eqs i j) = true := by
  decide +kernel

theorem fn_eq_of_constants {i : Fin 57} (hi : i ∈ constants) {T T' : ℝ} (hT : 0 < T)
    (hT' : 0 < T') : fn T i = fn T' i := by
  by_cases h : i = 56
  · subst h
    have h1 {t : ℝ} (ht : 0 < t) : fn t 56 = 1 / 16 := by
      rw [fn, labVal_tadpole ht, show pow 56 = 1 from rfl]
      field_simp
    rw [h1 hT, h1 hT']
  · refine fn_const i ?_ hT hT'
    revert h hi
    revert i
    decide

/-- **The equations of the constant functions.** -/
theorem fn_eqn_constants {i : Fin 57} (hi : i ∈ constants) {T : ℝ} (hT : 0 < T) :
    evp (eqLead eqs i) T * deriv (fun T => fn T i) T =
      ∑ j : Fin 57, evp (eqCoef eqs i j) T * fn T j :=
  fn_eqn_of_const eqs i (fun h h' => fn_eq_of_constants hi h h') (zero_ok i hi) hT

end QED.FourLoop.LoopA

end
