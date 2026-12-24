/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetF3bT12

/-!
# The control for the term `12` of the data of f3b

With one changed coefficient the kernel check of `SetELetF3bT12` fails.
-/

public section

open QED.ThreeLoopE J2aFix OneFix Engine OneBlock OneLetter

namespace QED.ChainProof.SetECrossMaj.F3b

/-- **Control**: with one changed coefficient the check fails. -/
theorem t12_control : OneLetter.check SetEF3b.R.data (SetEF3b.R.data.terms.getD 12 ⟨0, [], []⟩) 3 4
    t12B [[1], [0, 2]] t12R
    [[(([], 1) :: t12N0), t12N1, t12N2], [t12N3, t12N1, t12N4]] [] = false := by
  decide +kernel

end QED.ChainProof.SetECrossMaj.F3b
