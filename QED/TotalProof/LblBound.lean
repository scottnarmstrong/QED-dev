/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LeptonDPauliLimit
import QED.TotalProof.LblForm
import QED.TotalProof.LblLead
import QED.TotalProof.LblRemFinal

/-!
# The light-by-light term of a heavy lepton at small mass ratio

For `0 < y ≤ 1/200` the light-by-light term `lblLepton y` of one heavy lepton with the mass ratio `y`
lies between `0.5846 y²` and `0.6466 y²`. The proof uses the exact formula `lblLepton_eq_lblMaster`,
the bound of the remainder `targetRem` and the leading constant `lblLead = 3/2 ζ(3) - 19/16`.
-/

public section

namespace QED.TotalProof

open Lbl

/-- Bounds of the light-by-light term of one heavy lepton at small mass ratio. -/
theorem lblLepton_bounds (y : ℝ) (h0 : 0 < y) (h1 : y ≤ 1 / 200) :
    0.5846 * y ^ 2 ≤ lblLepton y ∧ lblLepton y ≤ 0.6466 * y ^ 2 := by
  have r := abs_le.1 (targetRem y h0 h1)
  have c := abs_le.1 abs_lblLead_sub_le
  have hy : 0 < y ^ 2 := by positivity
  rw [lblLepton_eq_lblMaster h0 (h1.trans (by norm_num))]
  constructor <;> nlinarith [r.1, r.2, c.1, c.2]

end QED.TotalProof

end
