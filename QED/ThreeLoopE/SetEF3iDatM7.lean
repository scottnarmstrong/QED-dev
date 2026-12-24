/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3iDatTab
public import QED.ThreeLoopE.SetEF3iDatM5

/-! # The data of f3i for Theorem R: Gaussian means of the parts 56 to 58 (generated) -/

public section

namespace QED.ThreeLoopE.SetEF3i.R

open SetEGauss

theorem m_56 : mOK us tab 2 intg_56 n0_56 = true := by decide +kernel
theorem m_57 : mOK us tab 2 intg_57 n0_57 = true := by decide +kernel
theorem m_58 : mOK us tab 2 intg_58 n0_58 = true := by decide +kernel

end QED.ThreeLoopE.SetEF3i.R
