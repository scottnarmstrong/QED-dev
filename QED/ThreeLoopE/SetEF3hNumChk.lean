/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3hNum
import Mathlib.Tactic.FinCases

/-! # The numerator of f3h in block variables: the checks (one at a time, about 7 GB each) -/

public section

namespace QED.ThreeLoopE.SetEF3h

theorem hChk_1 : hChk 1 = true := by decide +kernel
theorem hChk_2 : hChk 2 = true := by decide +kernel
theorem hChk_3 : hChk 3 = true := by decide +kernel
theorem hChk_4 : hChk 4 = true := by decide +kernel
theorem hChk_5 : hChk 5 = true := by decide +kernel
theorem hChk_6 : hChk 6 = true := by decide +kernel
theorem hChk_7 : hChk 7 = true := by decide +kernel
theorem hChk_8 : hChk 8 = true := by decide +kernel
theorem hChk_9 : hChk 9 = true := by decide +kernel
theorem hChk_10 : hChk 10 = true := by decide +kernel
theorem hChk_11 : hChk 11 = true := by decide +kernel
theorem hChk_12 : hChk 12 = true := by decide +kernel

/-- The checks at `d = 1, …, 12`. -/
theorem hChk_all (n : Fin 12) : hChk ((n.val + 1 : ℕ) : ℤ) = true := by
  fin_cases n
  exacts [hChk_1, hChk_2, hChk_3, hChk_4, hChk_5, hChk_6, hChk_7, hChk_8, hChk_9, hChk_10, hChk_11,
    hChk_12]

end QED.ThreeLoopE.SetEF3h
