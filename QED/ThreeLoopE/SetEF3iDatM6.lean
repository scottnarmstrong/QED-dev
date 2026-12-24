/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3iDatTab
public import QED.ThreeLoopE.SetEF3iDatM4

/-! # The data of f3i for Theorem R: Gaussian means of the parts 48 to 55 (generated) -/

public section

namespace QED.ThreeLoopE.SetEF3i.R

open SetEGauss

theorem m_48 : mOK us tab 2 intg_48 n0_48 = true := by decide +kernel
theorem m_49 : mOK us tab 2 intg_49 n0_49 = true := by decide +kernel
theorem m_50 : mOK us tab 2 intg_50 n0_50 = true := by decide +kernel
theorem m_51 : mOK us tab 2 intg_51 n0_51 = true := by decide +kernel
theorem m_52 : mOK us tab 2 intg_52 n0_52 = true := by decide +kernel
theorem m_53 : mOK us tab 2 intg_53 n0_53 = true := by decide +kernel
theorem m_54 : mOK us tab 2 intg_54 n0_54 = true := by decide +kernel
theorem m_55 : mOK us tab 2 intg_55 n0_55 = true := by decide +kernel

end QED.ThreeLoopE.SetEF3i.R
