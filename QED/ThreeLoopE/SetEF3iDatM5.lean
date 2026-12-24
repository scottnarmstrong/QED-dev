/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3iDatTab
public import QED.ThreeLoopE.SetEF3iDatM3

/-! # The data of f3i for Theorem R: Gaussian means of the parts 40 to 47 (generated) -/

public section

namespace QED.ThreeLoopE.SetEF3i.R

open SetEGauss

theorem m_40 : mOK us tab 2 intg_40 n0_40 = true := by decide +kernel
theorem m_41 : mOK us tab 2 intg_41 n0_41 = true := by decide +kernel
theorem m_42 : mOK us tab 2 intg_42 n0_42 = true := by decide +kernel
theorem m_43 : mOK us tab 2 intg_43 n0_43 = true := by decide +kernel
theorem m_44 : mOK us tab 2 intg_44 n0_44 = true := by decide +kernel
theorem m_45 : mOK us tab 2 intg_45 n0_45 = true := by decide +kernel
theorem m_46 : mOK us tab 2 intg_46 n0_46 = true := by decide +kernel
theorem m_47 : mOK us tab 2 intg_47 n0_47 = true := by decide +kernel

end QED.ThreeLoopE.SetEF3i.R
