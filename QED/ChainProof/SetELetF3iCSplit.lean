/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterMass
public import QED.ThreeLoopE.SetEF3iCCert

/-!
# The split of the letter `C` of f3i

The term `6` of the data of f3i is the product of a numerator `cE` on the massive block of the
photon `0` with the line `3`, and of the numerator `dataP` on the massive crossed block of the
photons `1, 2` with the lines `4, 5, 6`. The kernel checks this (`c_check`) and rejects a changed
numerator (`c_control`).
-/

@[expose] public section

open QED.ThreeLoopE Engine

namespace QED.ChainProof.SetECrossMaj.F3i

open SetEF3i.LetC

/-- The numerator of the soft block. -/
def cE : CPoly := [([0, 0, 1, 3], -2), ([0, 0, 2, 4], 1), ([1, 0, 1, 2], -1)]

/-- The atoms of the data in the symbols: `1 / V`, `x₃ / V`, and `R₀₀, R₁₁, S₁, S₀, R₀₁`. -/
def cR : List (ℕ × CPoly) :=
  [(21, CPoly.var 8), (22, [([0, 0, 0, 0, 1, 0, 0, 0, 1], 1)]), (25, CPoly.var 9),
    (27, CPoly.var 10), (37, CPoly.var 11), (36, CPoly.var 12),
    (26, CPoly.smul (-1) (CPoly.var 13))]

/-- The split with the numerator `P` of the soft block. -/
noncomputable def cS (P : CPoly) : Split :=
  ⟨3, 4, massFs 7 0 1 2 true [3] mom [4, 5, 6], [[0], [1]], cR, [[P, dataP]]⟩

theorem c_check :
    (cS cE).check SetEF3i.R.data (SetEF3i.R.data.terms.getD 6 ⟨0, [], []⟩) = true := by
  decide +kernel

/-- **Control**: with one changed coefficient the check fails. -/
theorem c_control : (cS (([], 1) :: cE)).check SetEF3i.R.data
    (SetEF3i.R.data.terms.getD 6 ⟨0, [], []⟩) = false := by
  decide +kernel

end QED.ChainProof.SetECrossMaj.F3i
