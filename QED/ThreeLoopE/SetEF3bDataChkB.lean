/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3bDataChkA

/-! # The unsubtracted term of f3b: kernel checks of the Gaussian mean, parts `12` to `23` -/

public section

namespace QED.ThreeLoopE.SetEF3b.R

open SetEGauss

theorem mn_ok_12 : mOK us tab 4 intg_12 mn_12 = true := by decide +kernel
theorem mn_ok_13 : mOK us tab 4 intg_13 mn_13 = true := by decide +kernel
theorem mn_ok_14 : mOK us tab 4 intg_14 mn_14 = true := by decide +kernel
theorem mn_ok_15 : mOK us tab 4 intg_15 mn_15 = true := by decide +kernel
theorem mn_ok_16 : mOK us tab 4 intg_16 mn_16 = true := by decide +kernel
theorem mn_ok_17 : mOK us tab 4 intg_17 mn_17 = true := by decide +kernel
theorem mn_ok_18 : mOK us tab 4 intg_18 mn_18 = true := by decide +kernel
theorem mn_ok_19 : mOK us tab 4 intg_19 mn_19 = true := by decide +kernel
theorem mn_ok_20 : mOK us tab 4 intg_20 mn_20 = true := by decide +kernel
theorem mn_ok_21 : mOK us tab 4 intg_21 mn_21 = true := by decide +kernel
theorem mn_ok_22 : mOK us tab 4 intg_22 mn_22 = true := by decide +kernel
theorem mn_ok_23 : mOK us tab 4 intg_23 mn_23 = true := by decide +kernel

end QED.ThreeLoopE.SetEF3b.R
