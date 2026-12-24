/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetF3hT1
public import QED.ChainProof.SetELetF3hMir

/-!
# The term `3` of the data of f3h

The term `3` is the mirror image of the term `1`, so `letter_3` has the same value as `letter_1`.
-/

public section

open QED.ThreeLoopE QED.ThreeLoopE.OneFix QED.ThreeLoopE.OneBlock

namespace QED.ChainProof.SetECrossMaj.F3h

theorem t3_mir : mirOK SetEF3h.R.data (SetEF3h.R.data.terms.getD 1 ⟨0, [], []⟩)
    (SetEF3h.R.data.terms.getD 3 ⟨0, [], []⟩) [(10, 11), (19, 17), (18, 16)] = true := by
  decide +kernel

/-- **Control**: the term `4` is not the mirror image of the term `1`. -/
theorem t3_control : mirOK SetEF3h.R.data (SetEF3h.R.data.terms.getD 1 ⟨0, [], []⟩)
    (SetEF3h.R.data.terms.getD 4 ⟨0, [], []⟩) [(10, 11), (19, 17), (20, 22)] = false := by
  decide +kernel

/-- **The term `3` of the data of f3h.** -/
theorem letter_3 : LetterEq (q := 3) (dataLetter (fun d => (d - 2) / 2) SetEF3h.R.data 3)
    [.two (fun _ => 1) (cx m1Fix) (cx₂ hM), .two (fun _ => 1) (cx fFix) (cx₂ hD)] :=
  letterEq_mir _ t3_mir letter_1

end QED.ChainProof.SetECrossMaj.F3h
