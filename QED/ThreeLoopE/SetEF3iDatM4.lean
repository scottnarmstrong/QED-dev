/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3iDatTab
public import QED.ThreeLoopE.SetEF3iDatM2

/-! # The data of f3i for Theorem R: Gaussian means of the parts 32 to 39 (generated) -/

public section

namespace QED.ThreeLoopE.SetEF3i.R

open SetEGauss

theorem m_32 : mOK us tab 2 intg_32 n0_32 = true := by decide +kernel
theorem m_33 : mOK us tab 2 intg_33 n0_33 = true := by decide +kernel
theorem m_34 : mOK us tab 2 intg_34 n0_34 = true := by decide +kernel
theorem m_35 : mOK us tab 2 intg_35 n0_35 = true := by decide +kernel
theorem m_36 : mOK us tab 2 intg_36 n0_36 = true := by decide +kernel
theorem m_37 : mOK us tab 2 intg_37 n0_37 = true := by decide +kernel
theorem m_38 : mOK us tab 2 intg_38 n0_38 = true := by decide +kernel
theorem m_39 : mOK us tab 2 intg_39 n0_39 = true := by decide +kernel

end QED.ThreeLoopE.SetEF3i.R
