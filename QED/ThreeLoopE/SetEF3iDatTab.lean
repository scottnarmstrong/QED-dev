/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussLit
public import QED.ThreeLoopE.SetEF3iRNum

/-! # The data of f3i for Theorem R: the integrand of the unsubtracted term -/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3i.R

open SetEGauss

/-- The atoms of the first term as multiples of the ten variables of `iNum`. -/
def tab : List (ℕ × ℕ × ℤ) := [(6, 0, 1), (7, 1, 1), (8, 2, 1), (0, 3, 2), (1, 4, -2), (2, 5, -2),
  (3, 6, 2), (4, 7, -2), (5, 8, 2)]

/-- The order of the letters in the Gaussian mean. -/
def us : List (ℕ × ℕ) := [(8, 0), (7, 0), (5, 0), (2, 0), (6, 0), (4, 0), (1, 0), (3, 0), (0, 0)]

/-- The order of the denominators in the expansion. -/
def evs : List (ℕ × ℕ) := [(5, 0), (8, 0), (7, 0), (4, 0), (6, 0), (3, 0), (1, 0), (2, 0), (0, 0)]

/-- The packed denominators. -/
def dens : List QED.ChainProof.SetDModel.DomPoly := eDens iLine iExt fun _ => 0

theorem deg : lDeg 6 iLabels intg = true := by decide +kernel

theorem e_0 : eOK dens iLiftSign iNuL iLabels evs intg 0 = true := by decide +kernel
theorem e_1 : eOK dens iLiftSign iNuL iLabels evs intg 1 = true := by decide +kernel
theorem e_2 : eOK dens iLiftSign iNuL iLabels evs intg 2 = true := by decide +kernel
theorem e_3 : eOK dens iLiftSign iNuL iLabels evs intg 3 = true := by decide +kernel
theorem e_4 : eOK dens iLiftSign iNuL iLabels evs intg 4 = true := by decide +kernel
theorem e_5 : eOK dens iLiftSign iNuL iLabels evs intg 5 = true := by decide +kernel

end QED.ThreeLoopE.SetEF3i.R
