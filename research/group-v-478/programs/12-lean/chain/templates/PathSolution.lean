/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.PathTables
public import QED.FourLoop.GroupV.PathLimits
public import QED.FourLoop.GroupV.@@NS@@.PathFunctions

/-!
# The functions of the path of @@NAME@@ solve their equations
-/

open Finset Filter Topology QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.SetThree.Num (toFour toFour_nhds toFour_irr_real)
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

@[expose] public section

namespace QED.FourLoop.GroupV.@@NS@@

/-- **The functions of the path solve the equations**, by the tables of the path. The two rows and
the joint use this. -/
theorem solution_pathFunctions {e : Fin @@NF@@ → Polynomial ℤ} {m : Fin @@NF@@ → Fin @@NF@@ → Polynomial ℤ}
    (hpath : Path.PathTables toFour (n := @@NF@@) (N := @@rows@@)
        (by norm_num) pathTableRow (fun i => hostDenominator (pathFunction i)) e m)
    {bad : Finset ℝ} (hbad : ∀ i, ∀ t : ℝ, 0 < t → t ∉ bad → (e i).aeval t ≠ 0) :
    Solution (fun i (t : ℝ) => (e i).aeval t) (fun i j (t : ℝ) => (m i j).aeval t) fun t i =>
        fnT (pathFunction i) t := by
  have h1 := hpath.solution toFour_nhds toFour_irr_real (fun i => hostDenominator_pos _)
    (fun i => by rw [pathTableRow_castLE]; exact seed_of_mem_hostCombination (pathFunction_lt i))
    (fun i z₀ hz => by
      by_cases h : (i : ℕ) < @@all@@
      · rw [pathTableRow, ite_eq_left h]
        exact ext_of_extTest (extTest_hostCombination _ (functionList_getD_lt i h)) le_rfl
            toFour_irr_real hz
      · rw [pathTableRow, ite_eq_right h]
        exact (QED.DimReg.Ext.zero (m := 0)).congr (.of_forall fun x => by simp [Path.sideVal]))
    (fun i h => by
      obtain ⟨t, h2, h3⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finset bad
      exact hbad i t h2 h3 (by rw [h, map_zero]))
  simp only [pathTableRow_castLE] at h1
  exact solution_fnT (num := pathFunction) (fn := fun i => hostCombination (pathFunction i))
      (dn := fun i => hostDenominator (pathFunction i)) h1
    fun i _ ht => re_sideVal_hostCombination (pathFunction_lt i) ht

end QED.FourLoop.GroupV.@@NS@@
