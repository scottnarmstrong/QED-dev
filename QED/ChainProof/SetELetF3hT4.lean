/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetF3hT2
public import QED.ChainProof.SetELetF3hMir

/-!
# The term `4` of the data of f3h

The term `4` is the mirror image of the term `2`, so `letter_4` has the same value as `letter_2`.
-/

public section

open QED.ThreeLoopE QED.ThreeLoopE.SetECert

namespace QED.ChainProof.SetECrossMaj.F3h

theorem t4_mir : mirOK SetEF3h.R.data (SetEF3h.R.data.terms.getD 2 ⟨0, [], []⟩)
    (SetEF3h.R.data.terms.getD 4 ⟨0, [], []⟩) [(10, 11), (19, 17), (20, 22)] = true := by
  decide +kernel

/-- **The term `4` of the data of f3h.** -/
theorem letter_4 : LetterEq (q := 3) (dataLetter (fun d => (d - 2) / 2) SetEF3h.R.data 4)
    [.two (fun d => 12 * (d - 2) / d) (cx expSh) (ctTwoB 3 2 (f2bV0pTarget ++ ctF2bV0pRem))] :=
  letterEq_mir _ t4_mir letter_2

end QED.ChainProof.SetECrossMaj.F3h
