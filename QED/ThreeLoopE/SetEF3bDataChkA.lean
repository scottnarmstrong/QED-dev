/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3bIntg
public import QED.ThreeLoopE.SetEGaussLit

/-! # The unsubtracted term of f3b: kernel checks of the Gaussian mean, parts `0` to `11` -/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3b.R

open SetEGauss

/-- The order of the letters in the Gaussian mean. -/
def us : List (ℕ × ℕ) := [8, 7, 5, 2, 6, 4, 1, 3, 0].map fun v => (v, 1)

/-- The atoms `0, …, 8`: the variable and the factor. -/
def tab : List (ℕ × ℕ × ℤ) := [(0, 3, 2), (1, 4, -2), (2, 5, 2), (3, 6, 2), (4, 7, -2), (5, 8, 2),
  (6, 0, 1), (7, 1, 1), (8, 2, 1)]

theorem mn_ok_0 : mOK us tab 4 intg_0 mn_0 = true := by decide +kernel
theorem mn_ok_1 : mOK us tab 4 intg_1 mn_1 = true := by decide +kernel
theorem mn_ok_2 : mOK us tab 4 intg_2 mn_2 = true := by decide +kernel
theorem mn_ok_3 : mOK us tab 4 intg_3 mn_3 = true := by decide +kernel
theorem mn_ok_4 : mOK us tab 4 intg_4 mn_4 = true := by decide +kernel
theorem mn_ok_5 : mOK us tab 4 intg_5 mn_5 = true := by decide +kernel
theorem mn_ok_6 : mOK us tab 4 intg_6 mn_6 = true := by decide +kernel
theorem mn_ok_7 : mOK us tab 4 intg_7 mn_7 = true := by decide +kernel
theorem mn_ok_8 : mOK us tab 4 intg_8 mn_8 = true := by decide +kernel
theorem mn_ok_9 : mOK us tab 4 intg_9 mn_9 = true := by decide +kernel
theorem mn_ok_10 : mOK us tab 4 intg_10 mn_10 = true := by decide +kernel
theorem mn_ok_11 : mOK us tab 4 intg_11 mn_11 = true := by decide +kernel

end QED.ThreeLoopE.SetEF3b.R
