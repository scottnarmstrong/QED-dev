/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3iDatTab
public import QED.ThreeLoopE.SetEF3iDatM0

/-! # The data of f3i for Theorem R: Gaussian means of the parts 16 to 23 (generated) -/

public section

namespace QED.ThreeLoopE.SetEF3i.R

open SetEGauss

theorem m_16 : mOK us tab 2 intg_16 n0_16 = true := by decide +kernel
theorem m_17 : mOK us tab 2 intg_17 n0_17 = true := by decide +kernel
theorem m_18 : mOK us tab 2 intg_18 n0_18 = true := by decide +kernel
theorem m_19 : mOK us tab 2 intg_19 n0_19 = true := by decide +kernel
theorem m_20 : mOK us tab 2 intg_20 n0_20 = true := by decide +kernel
theorem m_21 : mOK us tab 2 intg_21 n0_21 = true := by decide +kernel
theorem m_22 : mOK us tab 2 intg_22 n0_22 = true := by decide +kernel
theorem m_23 : mOK us tab 2 intg_23 n0_23 = true := by decide +kernel

end QED.ThreeLoopE.SetEF3i.R
