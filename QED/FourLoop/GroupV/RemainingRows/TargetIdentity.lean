/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingRows.SortedItems
public import QED.FourLoop.GroupV.RemainingRows.TablePieces

/-!
# The target as a sum of the tables and of the final integrals

Three lists of joined tables reduce the target: `A` in the usual format, `B` and `C` in the wide
format. `RemainingTests` collects what the kernel tests about their remaining rows: the rows of `A`
agree with the stored target up to exceptions, the rows of `B` and `C` are exceptions, and all
exceptions cancel with the final integrals. Then the target is the sum of the numbers of `A`, of `s`
times the numbers of `B` and `C`, and of the final integrals, at each label outside the vanishing
sectors and in each order (`target_eq_tables_add_final`). The factor `s` is free, because the
relations of a table may be used with any factor.

The numbers of a table at a label are `remainingNumbers`, minus the sums over its remaining rows.
-/

open Finset
open QED.FourLoop.GroupV.TargetRows
open QED.FourLoop.GroupV.Relations (JoinTable columnRest unp dat LabOk)

@[expose] public section

namespace QED.FourLoop.GroupV.RemainingRows

/-- The sum over the remaining rows of joined tables with the label `y` in the order `k`. The table
`x` has the remaining records from `tots.getD x 0` on, and `zd` reads the numerators. -/
noncomputable def remainingSum (zd : ℕ → ℕ → ℤ) (Ts : List JoinTable) (tots : List ℕ) (y k : ℕ) :
    ℤ :=
  ∑ x ∈ columnRest fun x : Fin Ts.length => tots.getD x 0, ∑ r ∈ range 32,
    (if (((Ts.get x.1).data.file.labs x.2)[r]?).map (unp (Ts.get x.1).data.file.fam) = some y then
      zd ((dat (Ts.get x.1).data.file.T x.2).v.sel r) k else 0)

/-- The numbers of joined tables at the label `y` in the first `n` orders: minus the sums over the
remaining rows. -/
noncomputable def remainingNumbers (zd : ℕ → ℕ → ℤ) (n : ℕ) (Ts : List JoinTable) (tots : List ℕ)
    (y : ℕ) : List ℤ :=
  (List.range n).map fun k => -remainingSum zd Ts tots y k

/-- The number in the order `k`. -/
theorem remainingNumbers_getD (zd : ℕ → ℕ → ℤ) {n : ℕ} (Ts : List JoinTable) (tots : List ℕ)
    (y : ℕ) {k : ℕ} (hk : k < n) :
    (remainingNumbers zd n Ts tots y).getD k 0 = -remainingSum zd Ts tots y k := by
  rw [remainingNumbers, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

/-- The exceptions of the three tables as items: the entries `ea` and the rows `et` of the target
from the comparison of `A`, and the entries `eb` and `ec` of `B` and `C` with the factor `s`. -/
def exceptionItems (s : ℚ) (ea : List Entry) (et : List ℕ) (eb ec : List Entry) : List Item :=
  (tableItems (1 / tableDenominator) ea ++ targetItems (-1 / tableDenominator) et) ++
    (wideItems (s / wideDenominator) eb ++ wideItems (s / wideDenominator) ec)

/-- **What the kernel tests** about the remaining rows of the tables `A`, `B` and `C`, for a stored
target `D`, the final integrals `F` as items and a factor `s` for `B` and `C`: the comparison of `A`
with all rows of the target, the exceptions of `B` and `C`, and that all exceptions together with
`F` vanish. -/
structure RemainingTests (D : Data) (F : List Item) (s : ℚ) (A B C : List JoinTable)
    (tA tB tC : List ℕ) where
  q : ℕ
  hq : q = 32 * (allChunks D).length
  ea : List Entry
  et : List ℕ
  eb : List Entry
  ec : List Entry
  comparedA : Usual.Tables D A tA 0 q ea et
  comparedB : Wide.Tables B tB eb
  comparedC : Wide.Tables C tC ec
  vanish : sumsVanish (sortItems (exceptionItems s ea et eb ec ++ F)) 0 (fun _ => 0) = true

variable {A B C : List JoinTable} {tA tB tC : List ℕ} {D : Data} {F : List Item} {s : ℚ}

/-- If no coefficient is read, the sum over the rows is zero. -/
theorem rowSum_zero (y : ℕ) (l : List ℕ) : rowSum (fun _ => 0) y l = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih => rw [rowSum_cons, ih]; simp

/-- The remaining rows of tables in the wide format are the exceptions. -/
theorem remainingSum_wide (h : Relations.Wide.JoinTableProofs B)
    (hs : (B.all fun t => Nat.ble t.stop Relations.NC) = true) {eb : List Entry}
    (hc : Wide.Tables B tB eb)
    {y : ℕ} (hz : Relations.zeroLab y = false) {k : ℕ} (hk : k < 17) :
    remainingSum Relations.Wide.zd B tB y k = entrySum (fun v => Relations.Wide.zd v k) y eb := by
  rw [remainingSum, Wide.sum_remaining_eq h hs y k,
    hc.eq y hz (by simp) k hk, rowSum_zero, rowSum_zero]
  ring

/-- **The target is the sum of the tables and of the final integrals**, for each label outside the
vanishing sectors: in the order `-12`, where the target is zero and the usual format has no field,
and in the orders `j - 11`. The number `f y k` is the contribution of the final integrals to the
label `y` in the order `k - 12`. -/
theorem target_eq_tables_add_final (h : RemainingTests D F s A B C tA tB tC)
    (hA : Relations.JoinTableProofs A) (hB : Relations.Wide.JoinTableProofs B)
    (hC : Relations.Wide.JoinTableProofs C)
    (sA : (A.all fun t => Nat.ble t.stop Relations.NC) = true)
    (sB : (B.all fun t => Nat.ble t.stop Relations.NC) = true)
    (sC : (C.all fun t => Nat.ble t.stop Relations.NC) = true) {f : ℕ → ℕ → ℚ}
    (hF : ∀ y, ∀ k < 17, itemSum y k F = -f y k) {y : ℕ} (hy : LabOk y)
    (hz : Relations.zeroLab y = false) :
    (0 : ℚ) = s * (-((remainingSum Relations.Wide.zd B tB y 0 : ℤ) : ℚ) / wideDenominator +
        -((remainingSum Relations.Wide.zd C tC y 0 : ℤ) : ℚ) / wideDenominator) + f y 0 ∧
    ∀ j < 16, (if 11 ≤ j then ((D.coefficientsOf y).getD (j - 11) 0 : ℚ) else 0) =
      -((remainingSum Relations.zd A tA y j : ℤ) : ℚ) / tableDenominator +
        s * (-((remainingSum Relations.Wide.zd B tB y (j + 1) : ℤ) : ℚ) / wideDenominator +
          -((remainingSum Relations.Wide.zd C tC y (j + 1) : ℤ) : ℚ) / wideDenominator) +
        f y (j + 1) := by
  have hKA : (tableDenominator : ℚ) ≠ 0 := by exact_mod_cast tableDenominator_pos.ne'
  have main : ∀ k < 17, _ := fun k hk => by
    have h0 := itemSum_eq_zero_of_sumsVanish hz hk _ _ _ h.vanish
    rw [ite_self, zero_add, itemSum_sortItems, exceptionItems, itemSum_append, itemSum_append,
      itemSum_append, itemSum_append, itemSum_wideItems, itemSum_wideItems, hF y k hk,
      ← remainingSum_wide hB sB h.comparedB hz hk,
      ← remainingSum_wide hC sC h.comparedC hz hk] at h0
    exact h0
  constructor
  · have h0 := main 0 (by norm_num)
    rw [itemSum_tableItems_zero, itemSum_targetItems_zero] at h0
    linear_combination h0
  · intro j hj
    have h0 := main (j + 1) (by omega)
    rw [itemSum_tableItems, itemSum_targetItems] at h0
    have h1 : remainingSum Relations.zd A tA y j = _ :=
      (Usual.sum_remaining_eq hA sA y j).trans
        (h.comparedA.sum_eq_target D h.hq hy.1 hz (show j < 11 + 5 by omega))
    have h2 : entrySum (fun v => Relations.zd v j) y h.ea -
        rowSum (scaledCoefficient 11 tableDenominator j) y h.et =
        remainingSum Relations.zd A tA y j -
          scaledListCoefficient 11 tableDenominator j (D.coefficientsOf y) := by
      rw [h1]; ring
    have h3 : ((entrySum (fun v => Relations.zd v j) y h.ea : ℤ) : ℚ) -
        (rowSum (scaledCoefficient 11 tableDenominator j) y h.et : ℤ) =
        ((remainingSum Relations.zd A tA y j : ℤ) : ℚ) -
          (scaledListCoefficient 11 tableDenominator j (D.coefficientsOf y) : ℤ) := by
      exact_mod_cast h2
    have h4 : ((scaledListCoefficient 11 tableDenominator j (D.coefficientsOf y) : ℤ) : ℚ) /
        tableDenominator =
        -(if 11 ≤ j then ((D.coefficientsOf y).getD (j - 11) 0 : ℚ) else 0) := by
      rw [scaledListCoefficient]
      split_ifs
      · push_cast; field_simp
      · simp
    have h5 : ((entrySum (fun v => Relations.zd v j) y h.ea : ℤ) : ℚ) / tableDenominator -
        (rowSum (scaledCoefficient 11 tableDenominator j) y h.et : ℤ) / tableDenominator =
        ((remainingSum Relations.zd A tA y j : ℤ) : ℚ) / tableDenominator -
          (scaledListCoefficient 11 tableDenominator j (D.coefficientsOf y) : ℤ) /
            tableDenominator := by
      rw [← sub_div, h3, sub_div]
    rw [h4] at h5
    linear_combination h0 - h5

end QED.FourLoop.GroupV.RemainingRows
