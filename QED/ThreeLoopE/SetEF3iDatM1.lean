/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3iDatTab

/-! # The data of f3i for Theorem R: Gaussian means of the parts 8 to 15 (generated) -/

public section

namespace QED.ThreeLoopE.SetEF3i.R

open SetEGauss

theorem m_8 : mOK us tab 2 intg_8 n0_8 = true := by decide +kernel
theorem m_9 : mOK us tab 2 intg_9 n0_9 = true := by decide +kernel
theorem m_10 : mOK us tab 2 intg_10 n0_10 = true := by decide +kernel
theorem m_11 : mOK us tab 2 intg_11 n0_11 = true := by decide +kernel
theorem m_12 : mOK us tab 2 intg_12 n0_12 = true := by decide +kernel
theorem m_13 : mOK us tab 2 intg_13 n0_13 = true := by decide +kernel
theorem m_14 : mOK us tab 2 intg_14 n0_14 = true := by decide +kernel
theorem m_15 : mOK us tab 2 intg_15 n0_15 = true := by decide +kernel

end QED.ThreeLoopE.SetEF3i.R
