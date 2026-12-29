/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingRows.TargetIdentity
public import QED.FourLoop.GroupV.TableReduction
public import QED.FourLoop.GroupV.HostTarget

/-!
# From the tests of the joined tables to the reduction of the target

`Usual.CheckedLists` and `Wide.CheckedLists` collect what the kernel tests about a list of files of
relations and the tables of their closing rows. Such lists give a table with all properties that the
reduction of a target needs (`Usual.CheckedLists.exists_tab`, `Wide.CheckedLists.exists_wideTab`).

`exists_tables_of_tests`: three such tables, whose remaining rows pass `RemainingTests` against a
stored target, give the target as a combination of the tables plus the final integrals, in the form
of `isReduced_of_tables`.
-/

open Finset
open QED.FourLoop.GroupV.TargetRows
open QED.FourLoop.GroupV.Relations (JoinFile JoinTable LabOk)

@[expose] public section

namespace QED.FourLoop.GroupV.RemainingRows

/-- **Tested lists of files and tables** in the usual format: all files of relations with the tables
of their closing rows are one certificate, in which only the records of the tables from the numbers
`totals` on remain. -/
structure Usual.CheckedLists (files : List JoinFile) (tables : List JoinTable) (totals : List ℕ) :
    Prop where
  joined : (∃ φ : Fin files.length → ℕ → Fin tables.length × ℕ,
    Relations.Joined (fun i => (files.get i).file) (fun x => (tables.get x).data.file) φ
      (Relations.columnRest fun x : Fin tables.length => totals.getD x 0)) ∧
    ∀ i : Fin files.length, (files.get i).file.Good
  tableProofs : Relations.JoinTableProofs tables
  stops : (tables.all fun t => Nat.ble t.stop Relations.NC) = true

/-- **Tested lists of files and tables** in the wide format. -/
structure Wide.CheckedLists (files : List JoinFile) (tables : List JoinTable) (totals : List ℕ) :
    Prop where
  joined : (∃ φ : Fin files.length → ℕ → Fin tables.length × ℕ,
    Relations.Wide.Joined (fun i => (files.get i).file) (fun x => (tables.get x).data.file) φ
      (Relations.columnRest fun x : Fin tables.length => totals.getD x 0)) ∧
    ∀ i : Fin files.length, Relations.Wide.File.Good (files.get i).file
  tableProofs : Relations.Wide.JoinTableProofs tables
  stops : (tables.all fun t => Nat.ble t.stop Relations.NC) = true

variable {files : List JoinFile} {tables : List JoinTable} {totals : List ℕ}

/-- **A table for the reduction from tested lists**: its numbers are those of the remaining rows. -/
theorem Usual.CheckedLists.exists_tab (h : Usual.CheckedLists files tables totals) :
    ∃ A : Tab, A.Good hostLabels ∧ A.Den = tableDenominator ∧
      A.g = remainingNumbers Relations.zd 16 tables totals := by
  obtain ⟨⟨φ, h1⟩, h2⟩ := h.joined
  refine ⟨⟨_, _, φ, _, tableDenominator, remainingNumbers Relations.zd 16 tables totals⟩,
    ⟨h1, h2, ?_, fun x hx L hL => ?_, fun y _ _ k hk => ?_⟩, rfl, rfl⟩
  · exact Int.natCast_ne_zero.2 tableDenominator_pos.ne'
  · exact mem_hostLabels.2 (Usual.labOk_of_mem_remaining
      (tot := fun x : Fin tables.length => totals.getD x 0) h.tableProofs x hx L hL)
  · rw [remainingNumbers_getD _ _ _ _ hk, neg_neg]
    rfl

/-- **A table in the wide format from tested lists**: its numbers are those of the remaining
rows. -/
theorem Wide.CheckedLists.exists_wideTab (h : Wide.CheckedLists files tables totals) :
    ∃ A : WideTab, A.Good hostLabels ∧ A.Den = wideDenominator ∧
      A.g = remainingNumbers Relations.Wide.zd 17 tables totals := by
  obtain ⟨⟨φ, h1⟩, h2⟩ := h.joined
  refine ⟨⟨_, _, φ, _, wideDenominator, remainingNumbers Relations.Wide.zd 17 tables totals⟩,
    ⟨h1, h2, ?_, fun x hx L hL => ?_, fun y _ _ k hk => ?_⟩, rfl, rfl⟩
  · exact Int.natCast_ne_zero.2 wideDenominator_pos.ne'
  · exact mem_hostLabels.2 (Wide.labOk_of_mem_remaining
      (tot := fun x : Fin tables.length => totals.getD x 0) h.tableProofs x hx L hL)
  · rw [remainingNumbers_getD _ _ _ _ hk, neg_neg]
    rfl

/-- The order `k - 12` of a table in the wide format is its number in the place `k`. -/
theorem ordC_eq_getD (Den : ℤ) (g : List ℤ) {k : ℕ} (hk : k < 17) :
    Relations.Wide.ordC Den g ((k : ℤ) - 12) = (g.getD k 0 : ℚ) / Den := by
  have h1 : -12 ≤ (k : ℤ) - 12 ∧ (k : ℤ) - 12 ≤ 4 := by omega
  have h2 : ((k : ℤ) - 12 + 12).toNat = k := by omega
  rw [Relations.Wide.ordC, Relations.Wide.intOrdC, ite_eq_left h1, h2]

/-- The order `j - 11` of a table in the usual format is its number in the place `j`. -/
theorem tableOrder_eq_getD (Den : ℤ) (g : List ℤ) (j : ℕ) :
    tableOrder Den g (((j + 1 : ℕ) : ℤ) - 12) = (g.getD j 0 : ℚ) / Den := by
  have h1 : ((j + 1 : ℕ) : ℤ) - 12 ≠ -12 := by omega
  have h2 : (((j + 1 : ℕ) : ℤ) - 12 + 11).toNat = j := by omega
  rw [tableOrder, ite_eq_right h1, h2]

/-- The order `j - 11` of a polynomial begins with the place `11`. -/
theorem polynomialOrder_eq_getD (P : List ℤ) (j : ℕ) :
    polynomialOrder P (((j + 1 : ℕ) : ℤ) - 12) = if 11 ≤ j then (P.getD (j - 11) 0 : ℚ) else 0 := by
  rw [polynomialOrder]
  by_cases h : 11 ≤ j
  · have h2 : (((j + 1 : ℕ) : ℤ) - 12).toNat = j - 11 := by omega
    rw [ite_eq_left (by omega), ite_eq_left h, h2]
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-- **The reduction of a stored target by three tested lists of tables.** If the remaining rows pass
the tests against the target `D` and the final integrals `F`, there are tables `A`, `B` and `C` with
the properties `Good`, and in each order the target is the sum of the numbers of `A`, of `s` times
the numbers of `B` and `C`, and of the contribution `f` of the final integrals. -/
theorem exists_tables_of_tests {D : Data} {F : List Item} {fA fB fC : List JoinFile}
    {A B C : List JoinTable} {tA tB tC : List ℕ}
    (hA : Usual.CheckedLists fA A tA) (hB : Wide.CheckedLists fB B tB)
    (hC : Wide.CheckedLists fC C tC) {s : ℚ} (h : RemainingTests D F s A B C tA tB tC)
    {f : ℕ → ℕ → ℚ} (hF : ∀ y, ∀ k < 17, itemSum y k F = -f y k) :
    ∃ (a : Tab) (b c : WideTab), a.Good hostLabels ∧ (b.Good hostLabels ∧ c.Good hostLabels) ∧
      ∀ y, LabOk y → Relations.zeroLab y = false → ∀ k : ℕ, k < 17 →
        polynomialOrder (D.coefficientsOf y) ((k : ℤ) - 12) =
          1 * tableOrder a.Den (a.g y) ((k : ℤ) - 12) +
          s * (Relations.Wide.ordC b.Den (b.g y) ((k : ℤ) - 12) +
            Relations.Wide.ordC c.Den (c.g y) ((k : ℤ) - 12)) + f y k := by
  obtain ⟨a, ha, a1, a2⟩ := hA.exists_tab
  obtain ⟨b, hb, b1, b2⟩ := hB.exists_wideTab
  obtain ⟨c, hc, c1, c2⟩ := hC.exists_wideTab
  refine ⟨a, b, c, ha, ⟨hb, hc⟩, fun y hy hz k hk => ?_⟩
  obtain ⟨h1, h2⟩ := target_eq_tables_add_final h hA.tableProofs hB.tableProofs hC.tableProofs
    hA.stops hB.stops hC.stops hF hy hz
  rw [a1, a2, b1, b2, c1, c2, ordC_eq_getD _ _ hk, ordC_eq_getD _ _ hk,
    remainingNumbers_getD _ _ _ _ hk, remainingNumbers_getD _ _ _ _ hk]
  cases k with
  | zero =>
    have h3 : polynomialOrder (D.coefficientsOf y) (((0 : ℕ) : ℤ) - 12) = 0 := by
      simp [polynomialOrder]
    have h4 : tableOrder tableDenominator (remainingNumbers Relations.zd 16 A tA y)
        (((0 : ℕ) : ℤ) - 12) = 0 := by
      simp [tableOrder]
    rw [h3, h4]
    push_cast at h1 ⊢
    linear_combination h1
  | succ j =>
    rw [polynomialOrder_eq_getD, tableOrder_eq_getD, remainingNumbers_getD _ _ _ _ (by omega)]
    have h3 := h2 j (by omega)
    push_cast at h3 ⊢
    linear_combination h3

end QED.FourLoop.GroupV.RemainingRows
