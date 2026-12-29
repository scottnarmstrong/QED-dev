/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.@@NS@@.FunctionLabels
public import QED.FourLoop.GroupV.HostTarget

/-!
# The functions of @@NAME@@ along the path, and the final integrals

@@NF@@ of the @@all@@ functions satisfy the differential equation along the path. The value of @@NAME@@ is a
combination of @@final@@ of the functions on the mass shell.
-/

open Finset

@[expose] public section

namespace QED.FourLoop.GroupV.@@NS@@

@@lists@@

/-- The final integrals: number in `fnTab`, number in the path (0 if it is not there), denominator
and coefficients of the orders 0 to 4 in `d - 4`. -/
@@table@@

/-- The function of the path with the number `i`, as a number of `fnTab`. -/
def pathFunction (i : Fin @@NF@@) : ℕ := pathFunctionList.getD i 0

/-- The entry `i` of the table of the final integrals. -/
def finalEntry (i : ℕ) : ℕ × ℕ × ℕ × List ℤ := finalTable.getD i (0, 0, 1, [])

/-- The final integral `i` (from 0 to @@final_last@@) as a number of `fnTab`. -/
def finalFunction (i : ℕ) : ℕ := (finalEntry i).1

/-- The final integral `i` as a function of the path, if its coefficient at `d = 4` is not zero. -/
def finalPathIndex (i : ℕ) : Fin @@NF@@ := Fin.ofNat @@NF@@ (finalEntry i).2.1

/-- The coefficient of the order `k` in `d - 4` of the final integral `i`. -/
def finalCoefficient (i : ℕ) (k : ℤ) : ℚ :=
  if 0 ≤ k then ((finalEntry i).2.2.2.getD k.toNat 0 : ℚ) / (finalEntry i).2.2.1 else 0

/-- The coefficient of the final integral `i` in dimension 4, times @@scale@@. -/
def finalLeadingCoefficient (i : ℕ) : ℚ := finalCoefficient i 0

/-- **The @@rows@@ rows of the tables of the path**: the @@NF@@ functions with an equation, the other @@others@@,
and @@relations@@. -/
def pathTableRow (i : Fin @@rows@@) : QED.Algebra.RowCert.Side :=
  if (i : ℕ) < @@all@@ then hostCombination ((pathFunctionList ++ otherFunctionList).getD i 0) else []

/-- The first @@NF@@ rows are the functions with an equation. -/
theorem pathTableRow_castLE : ∀ i : Fin @@NF@@, pathTableRow (Fin.castLE (by norm_num) i) =
    hostCombination (pathFunction i) := by
  have h : ∀ i : Fin @@NF@@, (pathFunctionList ++ otherFunctionList).getD i 0 = pathFunction i :=
      by decide +kernel
  intro i
  rw [pathTableRow, ite_eq_left (show ((Fin.castLE _ i : Fin @@rows@@) :
      ℕ) < @@all@@ from i.2.trans (by norm_num))]
  exact congrArg hostCombination (h i)

/-- All members of the two lists are numbers of functions. -/
theorem functionList_getD_lt : ∀ i < @@all@@, (pathFunctionList ++ otherFunctionList).getD i 0 < @@all@@ :=
    by decide +kernel

/-- No function is twice in the list. -/
theorem functionList_nodup : (pathFunctionList ++ otherFunctionList).Nodup := by decide +kernel

/-- The functions of the path are numbers of `fnTab`. -/
theorem pathFunction_lt : ∀ i, pathFunction i < @@all@@ := by decide +kernel

/-- The final integrals are numbers of `fnTab`. -/
theorem finalFunction_lt : ∀ i ∈ range @@final@@, finalFunction i < @@all@@ := by decide +kernel

/-- A final integral has the coefficient zero at `d = 4`, or it is a function of the path. -/
theorem leading_eq_zero_or_pathFunction_eq : ∀ i ∈ range @@final@@, (finalEntry i).2.2.2.getD 0 0 =
    0 ∨ pathFunction (finalPathIndex i) = finalFunction i := by
  decide +kernel

/-- A final integral whose coefficient at `d = 4` is not zero is the function `finalPathIndex i` of
the path. -/
theorem pathFunction_finalPathIndex {i : ℕ} (hi : i ∈ range @@final@@)
    (h : finalLeadingCoefficient i ≠ 0) : pathFunction (finalPathIndex i) = finalFunction i := by
  refine (leading_eq_zero_or_pathFunction_eq i hi).resolve_left fun h1 => h ?_
  rw [finalLeadingCoefficient, finalCoefficient, ite_eq_left le_rfl, Int.toNat_zero, h1,
      Int.cast_zero, zero_div]

/-- The coefficients have no pole at `d = 4`. -/
theorem finalCoefficient_of_neg (i : ℕ) {k : ℕ} (hk : k < @@lowest@@) : finalCoefficient i ((k : ℤ) - @@lowest@@) =
    0 :=
  ite_eq_right (by omega)

/-- The labels in all functions belong to `hostLabels`. -/
theorem hostTerms_subset_hostLabels {j : ℕ} (hj : j < @@all@@) : ∀ u ∈ hostTerms j, u.1 ∈ hostLabels :=
    by
  intro u hu
  have h := List.all_eq_true.1 (isSeedLabel_hostCombination j hj) (u.1, [(u.2.1, 0, u.2.2)])
    (List.mem_map.2 ⟨u, hu, rfl⟩)
  simp only [isSeedLabel, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range,
    Nat.blt_eq, Nat.ble_eq] at h
  exact mem_hostLabels.2 ⟨h.1, fun a ha h1 => (h.2 a ha).2.resolve_left (not_lt.2 h1)⟩

end QED.FourLoop.GroupV.@@NS@@
