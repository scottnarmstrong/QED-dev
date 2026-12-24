/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3iRTree
public meta import QED.ThreeLoopE.SetEThmRElabTree

/-!
# The cones of f3i, checked in the kernel

`cone_ok`: on each of the 7,907 cones the terms have common minimal monomials, the exponent pieces
have one sign, and the groups of terms are made of classes.
-/

public section

namespace QED.ThreeLoopE.SetEF3i.R

open ThmR ThmR.El ThmR.Fast

theorem sideCn : sideC data rays grps exs = true := by decide +kernel

theorem lenR : 240 = rays.length := by decide +kernel

theorem lenPol : 26 = data.P.length := by decide +kernel

run_cmd do
  addRfl `maskT_eq (← `(maskT = Tab.of (rays.map fun r => pkN r.ms)))
  addRfl `grpT_eq (← `(grpT = Tab.of grpL))

theorem grpL_eq : (grps.map fun G => msk rays fun r => G.all (data.grpOK [r])) = grpL := by
  decide +kernel

theorem exT_eq : exT' = exT rays exs := by decide +kernel

/-- The fast check of a list of cones implies the check. -/
theorem cones_part {l : List (List ℕ × ℕ)}
    (h : l.all (coneP 240 26 maskT grpT exT') = true) :
    (l.map (mkCone grps)).all (data.coneOK rays) = true := by
  rw [List.all_map, List.all_eq_true]
  exact fun c hc => coneOK_of_coneP sideCn lenR lenPol maskT_eq
    (grpT_eq.trans (congrArg Tab.of grpL_eq.symm)) exT_eq (List.all_eq_true.1 h c hc)

theorem c0 : conesP_0.all (coneP 240 26 maskT grpT exT') = true := by decide +kernel

theorem c1 : conesP_1.all (coneP 240 26 maskT grpT exT') = true := by decide +kernel

theorem c2 : conesP_2.all (coneP 240 26 maskT grpT exT') = true := by decide +kernel

theorem c3 : conesP_3.all (coneP 240 26 maskT grpT exT') = true := by decide +kernel

theorem c4 : conesP_4.all (coneP 240 26 maskT grpT exT') = true := by decide +kernel

theorem c5 : conesP_5.all (coneP 240 26 maskT grpT exT') = true := by decide +kernel

theorem c6 : conesP_6.all (coneP 240 26 maskT grpT exT') = true := by decide +kernel

theorem c7 : conesP_7.all (coneP 240 26 maskT grpT exT') = true := by decide +kernel

theorem c8 : conesP_8.all (coneP 240 26 maskT grpT exT') = true := by decide +kernel

theorem c9 : conesP_9.all (coneP 240 26 maskT grpT exT') = true := by decide +kernel

theorem c10 : conesP_10.all (coneP 240 26 maskT grpT exT') = true := by decide +kernel

theorem c11 : conesP_11.all (coneP 240 26 maskT grpT exT') = true := by decide +kernel

theorem c12 : conesP_12.all (coneP 240 26 maskT grpT exT') = true := by decide +kernel

theorem c13 : conesP_13.all (coneP 240 26 maskT grpT exT') = true := by decide +kernel

theorem c14 : conesP_14.all (coneP 240 26 maskT grpT exT') = true := by decide +kernel

theorem c15 : conesP_15.all (coneP 240 26 maskT grpT exT') = true := by decide +kernel

/-- **All cones pass.** -/
theorem cone_ok : cones.all (data.coneOK rays) = true :=
  cones_part <| by
    change (conesP.all (coneP 240 26 maskT grpT exT')) = true
    simp only [List.all_append, List.all_nil, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
      Bool.and_self]

end QED.ThreeLoopE.SetEF3i.R
