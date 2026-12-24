/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussGrade
public import QED.ThreeLoopE.SetEF3dDefs

/-!
# Directions for the kernel checks of the numerator of f3d

The columns of each matrix are the new loop momenta; the last column is the direction along which
the degree is measured.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3d

/-- Last direction `k₂ - k₃`. -/
def dDir23 : Fin 3 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 1], ![0, 0, -1]]

/-- Last direction `k₁ - k₃`. -/
def dDir13 : Fin 3 → Fin 3 → ℤ := ![![1, 0, 1], ![0, 1, 0], ![0, 0, -1]]

/-- Last direction `k₁ - k₂`. -/
def dDir12 : Fin 3 → Fin 3 → ℤ := ![![1, 0, 1], ![0, 0, -1], ![0, 1, 0]]

end QED.ThreeLoopE.SetEF3d
