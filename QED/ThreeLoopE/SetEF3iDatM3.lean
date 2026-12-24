/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3iDatTab
public import QED.ThreeLoopE.SetEF3iDatM1

/-! # The data of f3i for Theorem R: Gaussian means of the parts 24 to 31 (generated) -/

public section

namespace QED.ThreeLoopE.SetEF3i.R

open SetEGauss

theorem m_24 : mOK us tab 2 intg_24 n0_24 = true := by decide +kernel
theorem m_25 : mOK us tab 2 intg_25 n0_25 = true := by decide +kernel
theorem m_26 : mOK us tab 2 intg_26 n0_26 = true := by decide +kernel
theorem m_27 : mOK us tab 2 intg_27 n0_27 = true := by decide +kernel
theorem m_28 : mOK us tab 2 intg_28 n0_28 = true := by decide +kernel
theorem m_29 : mOK us tab 2 intg_29 n0_29 = true := by decide +kernel
theorem m_30 : mOK us tab 2 intg_30 n0_30 = true := by decide +kernel
theorem m_31 : mOK us tab 2 intg_31 n0_31 = true := by decide +kernel

end QED.ThreeLoopE.SetEF3i.R
