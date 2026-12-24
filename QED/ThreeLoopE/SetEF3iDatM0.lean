/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3iDatTab

/-! # The data of f3i for Theorem R: Gaussian means of the parts 0 to 7 (generated) -/

public section

namespace QED.ThreeLoopE.SetEF3i.R

open SetEGauss

theorem m_0 : mOK us tab 2 intg_0 n0_0 = true := by decide +kernel
theorem m_1 : mOK us tab 2 intg_1 n0_1 = true := by decide +kernel
theorem m_2 : mOK us tab 2 intg_2 n0_2 = true := by decide +kernel
theorem m_3 : mOK us tab 2 intg_3 n0_3 = true := by decide +kernel
theorem m_4 : mOK us tab 2 intg_4 n0_4 = true := by decide +kernel
theorem m_5 : mOK us tab 2 intg_5 n0_5 = true := by decide +kernel
theorem m_6 : mOK us tab 2 intg_6 n0_6 = true := by decide +kernel
theorem m_7 : mOK us tab 2 intg_7 n0_7 = true := by decide +kernel

end QED.ThreeLoopE.SetEF3i.R
