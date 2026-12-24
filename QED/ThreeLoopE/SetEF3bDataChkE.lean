/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3bDataVal
public import QED.ThreeLoopE.SetEF3bDataChkA
public import QED.ThreeLoopE.SetEGaussPerm

/-!
# The unsubtracted term of f3b: kernel checks of the expansion

`ex_ok_j` is the expansion of the labels with the power `j` of `d`, in the loop momenta
`k₁, k₂, p - k₂ - k₃`. `n0_eq` is the order of the numerator `n0`.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3b.R

open SetEGauss

/-- The order of the denominators in the expansion. -/
def evs : List (ℕ × ℕ) := (List.range 9).map fun v => (v, 0)

/-- The parts of the integrand with the parts of the numerator. -/
noncomputable def prt : List (QED.ChainProof.SetDModel.DomPoly × NumL) := [
  (intg_0, mn_0), (intg_1, mn_1), (intg_2, mn_2), (intg_3, mn_3), (intg_4, mn_4), (intg_5, mn_5),
  (intg_6, mn_6), (intg_7, mn_7), (intg_8, mn_8), (intg_9, mn_9), (intg_10, mn_10),
  (intg_11, mn_11), (intg_12, mn_12), (intg_13, mn_13), (intg_14, mn_14), (intg_15, mn_15),
  (intg_16, mn_16), (intg_17, mn_17), (intg_18, mn_18), (intg_19, mn_19), (intg_20, mn_20),
  (intg_21, mn_21), (intg_22, mn_22), (intg_23, mn_23)]

/-- The packed exponents of a row. -/
noncomputable def key (m : List ℤ × List (ℕ × ℕ)) : ℕ := ((lMon tab m.2).getD (0, 0)).1

theorem deg_ok : lDeg 6 bLabels intg = true := by decide +kernel

theorem n0_eq : n0 = sortK key 5 (prt.map Prod.snd) := by decide +kernel

theorem ex_ok_0 : eOK (eDensS bLine bExt bA bw) bLiftSign bNuL bLabels evs intg 0 = true := by
  decide +kernel
theorem ex_ok_1 : eOK (eDensS bLine bExt bA bw) bLiftSign bNuL bLabels evs intg 1 = true := by
  decide +kernel
theorem ex_ok_2 : eOK (eDensS bLine bExt bA bw) bLiftSign bNuL bLabels evs intg 2 = true := by
  decide +kernel
theorem ex_ok_3 : eOK (eDensS bLine bExt bA bw) bLiftSign bNuL bLabels evs intg 3 = true := by
  decide +kernel
theorem ex_ok_4 : eOK (eDensS bLine bExt bA bw) bLiftSign bNuL bLabels evs intg 4 = true := by
  decide +kernel
theorem ex_ok_5 : eOK (eDensS bLine bExt bA bw) bLiftSign bNuL bLabels evs intg 5 = true := by
  decide +kernel

end QED.ThreeLoopE.SetEF3b.R
