/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.JointColumns
public import QED.FourLoop.GroupV.OtherFive.JointStart

/-! # Collecting endpoint weights from the sparse matrix columns -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open Finset Polynomial QED.FourLoop.GroupV.Rows QED.FourLoop.Passage.Leg

/-- The constant coefficient of a stored entry is the first digit divided by its denominator. -/
private theorem entryConstant (g : ℕ × List ℤ) :
    (entryPolynomial g).coeff 0 = (g.2.getD 0 0 : ℚ) / g.1 := by
  rw [entryPolynomial, coeff_C_mul, coeff_map, coeff_polL, div_eq_mul_inv, mul_comm]
  rfl

/-- The constant coefficients of a weighted row can be summed by columns. -/
theorem constantWeightsOfColumns {l c : MatrixRows} {gl gc : ℕ → List (ℕ × ℕ × List ℤ)}
    {N n : ℕ} (hl : (List.range N).map gl = l) (hc : (List.range n).map gc = c)
    (h1 : entriesTest gc n l 0 = true) (h2 : entriesTest gl N c 0 = true) (w : ℕ → ℚ)
    (i : Fin n) :
    ∑ j : Fin N, w j * constEntry l j i =
      ((c.getD i []).map fun e => w e.1 * ((e.2.2.getD 0 0 : ℚ) / e.2.1)).sum := by
  have hp := sum_rows_eq_sum_column hl hc h1 h2 (fun j => C (w j)) i.isLt
  rw [← Fin.sum_univ_eq_sum_range (fun j => C (w j) * matrixEntry (l.getD j []) i) N] at hp
  change (∑ j : Fin N, C (w j) * storedMatrix N n l j i) = _ at hp
  have he := congrArg (lcoeff ℚ 0) hp
  rw [map_sum, map_list_sum, List.map_map] at he
  change _ = ((c.getD i []).map fun e => (C (w e.1) * entryPolynomial e.2).coeff 0).sum at he
  simpa only [lcoeff_apply, coeff_C_mul, coeff_zero_storedMatrix, entryConstant] using he

end QED.FourLoop.GroupV.LegsGraded.Feed478
