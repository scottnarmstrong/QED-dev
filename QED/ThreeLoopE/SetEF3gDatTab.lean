/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussLitP
public import QED.ThreeLoopE.SetEF3gDatNum

/-! # The data of f3g for Theorem R: the integrand of the unsubtracted term -/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3g.R.Bare

open SetEGauss QED.ChainProof.SetDModel

/-- The atoms of the first term as multiples of the ten variables. -/
def tab : List (ℕ × ℕ × ℤ) := [(12, 0, -1), (13, 1, 1), (14, 2, -1), (6, 3, 2), (7, 4, -2),
  (8, 5, -2), (9, 6, 2), (10, 7, -2), (11, 8, 2)]

/-- The atoms that occur together with the differences of covariances. -/
def tabP : List (ℕ × DomPoly) := [(6, [(domVar 3, 2)]), (15, [(domVar 3, 2), (domVar 4, 2)]),
  (16, [(domVar 4, 2), (domVar 6, 2)])]

/-- The order of the letters in the Gaussian mean. -/
def us : List (ℕ × ℕ) := [(8, 0), (7, 0), (5, 0), (2, 0), (6, 0), (4, 0), (1, 0), (3, 0), (0, 0)]

/-- The order of the denominators in the expansion. -/
def evs : List (ℕ × ℕ) := [(5, 0), (8, 0), (7, 0), (4, 0), (6, 0), (3, 0), (1, 0), (2, 0), (0, 0)]

/-- The old loop momenta in the new ones. -/
def bas : Fin 3 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![-1, -1, 1]]

/-- The shift of the new loop momenta by the external momentum. -/
def shi : Fin 3 → ℤ := ![0, 0, 1]

/-- The packed denominators in the new loop momenta. -/
def dens : List DomPoly := eDensS fgLine fgExt bas shi

theorem deg : lDeg 6 fgLabels intg = true := by decide +kernel

theorem e_0 : eOK dens fgLiftSign fgNuL fgLabels evs intg 0 = true := by decide +kernel
theorem e_1 : eOK dens fgLiftSign fgNuL fgLabels evs intg 1 = true := by decide +kernel
theorem e_2 : eOK dens fgLiftSign fgNuL fgLabels evs intg 2 = true := by decide +kernel
theorem e_3 : eOK dens fgLiftSign fgNuL fgLabels evs intg 3 = true := by decide +kernel
theorem e_4 : eOK dens fgLiftSign fgNuL fgLabels evs intg 4 = true := by decide +kernel
theorem e_5 : eOK dens fgLiftSign fgNuL fgLabels evs intg 5 = true := by decide +kernel

end QED.ThreeLoopE.SetEF3g.R.Bare
