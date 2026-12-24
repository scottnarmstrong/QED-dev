/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3iRTree
public meta import QED.ThreeLoopE.SetEThmRElabTree

/-!
# The tree of f3i, checked in the kernel

`tree_ok`: the tree covers the space with the simplices of the cones. Each part is one check.
-/

public section

namespace QED.ThreeLoopE.SetEF3i.R

open ThmR ThmR.El ThmR.Fast

theorem vs_eq : rays.map Ray.v = rvs := by decide +kernel

theorem sideT : sideF 7 rvs (idP 7 0) = true := by decide +kernel

run_cmd do
  addRfl `vecT_eq (← `(vecT = Tab.of (rvs.map (pk (2 ^ 256)))))
  addRfl `coneT_eq (← `(coneT = Tab.of (cs.map orS)))

/-- The fast check of a part implies the check. -/
theorem part_ok {T : Tree} {path : List (List ℤ)}
    (hp : (path.all fun h => small h && lowF (pk 4294967296 h)) = true)
    (h : treeF 7 vecT coneT (idP 7 0) T (path.map (pk 4294967296)) = true) :
    treeOK 7 rvs cs path T = true :=
  treeOK_of_treeF sideT vecT_eq coneT_eq hp h

theorem t_0 : treeOK 7 rvs cs pa_0 tr_0 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_1 : treeOK 7 rvs cs pa_1 tr_1 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_2 : treeOK 7 rvs cs pa_2 tr_2 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_3 : treeOK 7 rvs cs pa_3 tr_3 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_4 : treeOK 7 rvs cs pa_4 tr_4 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_5 : treeOK 7 rvs cs pa_5 tr_5 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_6 : treeOK 7 rvs cs pa_6 tr_6 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_7 : treeOK 7 rvs cs pa_7 tr_7 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_8 : treeOK 7 rvs cs pa_8 tr_8 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_9 : treeOK 7 rvs cs pa_9 tr_9 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_10 : treeOK 7 rvs cs pa_10 tr_10 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_11 : treeOK 7 rvs cs pa_11 tr_11 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_12 : treeOK 7 rvs cs pa_12 tr_12 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_13 : treeOK 7 rvs cs pa_13 tr_13 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_14 : treeOK 7 rvs cs pa_14 tr_14 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_15 : treeOK 7 rvs cs pa_15 tr_15 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_16 : treeOK 7 rvs cs pa_16 tr_16 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_17 : treeOK 7 rvs cs pa_17 tr_17 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_18 : treeOK 7 rvs cs pa_18 tr_18 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_19 : treeOK 7 rvs cs pa_19 tr_19 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_20 : treeOK 7 rvs cs pa_20 tr_20 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_21 : treeOK 7 rvs cs pa_21 tr_21 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_22 : treeOK 7 rvs cs pa_22 tr_22 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_23 : treeOK 7 rvs cs pa_23 tr_23 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_24 : treeOK 7 rvs cs pa_24 tr_24 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_25 : treeOK 7 rvs cs pa_25 tr_25 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_26 : treeOK 7 rvs cs pa_26 tr_26 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_27 : treeOK 7 rvs cs pa_27 tr_27 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_28 : treeOK 7 rvs cs pa_28 tr_28 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_29 : treeOK 7 rvs cs pa_29 tr_29 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_30 : treeOK 7 rvs cs pa_30 tr_30 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_31 : treeOK 7 rvs cs pa_31 tr_31 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_32 : treeOK 7 rvs cs pa_32 tr_32 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_33 : treeOK 7 rvs cs pa_33 tr_33 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_34 : treeOK 7 rvs cs pa_34 tr_34 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_35 : treeOK 7 rvs cs pa_35 tr_35 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_36 : treeOK 7 rvs cs pa_36 tr_36 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_37 : treeOK 7 rvs cs pa_37 tr_37 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_38 : treeOK 7 rvs cs pa_38 tr_38 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_39 : treeOK 7 rvs cs pa_39 tr_39 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_40 : treeOK 7 rvs cs pa_40 tr_40 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_41 : treeOK 7 rvs cs pa_41 tr_41 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_42 : treeOK 7 rvs cs pa_42 tr_42 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_43 : treeOK 7 rvs cs pa_43 tr_43 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_44 : treeOK 7 rvs cs pa_44 tr_44 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_45 : treeOK 7 rvs cs pa_45 tr_45 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_46 : treeOK 7 rvs cs pa_46 tr_46 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_47 : treeOK 7 rvs cs pa_47 tr_47 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

theorem t_48 : treeOK 7 rvs cs pa_48 tr_48 = true :=
  part_ok (by decide +kernel) (by decide +kernel)

run_cmd joinTree 7

end QED.ThreeLoopE.SetEF3i.R
