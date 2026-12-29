/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingRows.PackedFields
public import QED.FourLoop.GroupV.Relations.WideJoinedLists
public import QED.FourLoop.GroupV.Relations.WideUnpacking

/-!
# The two formats of the tables, and the test that nothing remains

`matchesTableRow` compares a multiplier of a table in the usual format with a row of the target.

An *item* is a label with its values in the seventeen orders `-12` to `4` in `d - 4`. Exceptions of
the tables and of the target, and the final integrals, become items (`tableItems`, `wideItems`,
`targetItems`). The test `sumsVanish` goes through a list of items in which equal labels are
neighbours: each group has the sum zero, or its label belongs to a vanishing sector. Then the sum
over the items is zero at each other label (`itemSum_eq_zero_of_sumsVanish`).
-/

open Finset
open QED.FourLoop.GroupV.TargetRows

@[expose] public section

namespace QED.FourLoop.GroupV.RemainingRows

/-! ### The formats -/

/-- The common denominator of the multipliers in a table of the usual format. -/
def tableDenominator : ℕ := Nat.div Relations.KD64 (Nat.pow 2 64)

/-- The common denominator of the multipliers in a table of the wide format. -/
def wideDenominator : ℕ := Nat.div Relations.Wide.KD64 (Nat.pow 2 64)

/-- The number `2 ^ o` in each of `n` fields of `w` bits. -/
def repeatedBias (w o n : ℕ) : ℕ :=
  Nat.mul (Nat.pow 2 o)
    (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul w n)) 1) (Nat.sub (Nat.pow 2 w) 1))

/-- The number that the library adds to each field of the usual format, `2 ^ 670`. -/
def tableBias : ℕ := repeatedBias Relations.coefficientBits 670 Relations.orderCount

/-- The number that the library adds to each field of the wide format, `2 ^ 1710`. -/
def wideBias : ℕ := repeatedBias Relations.Wide.coefficientBits 1710 Relations.Wide.orderCount

/-- The library adds the same number. -/
theorem bias_eq_tableBias : Relations.BI = tableBias := by decide +kernel

/-- The library adds the same number in the wide format. -/
theorem bias_eq_wideBias : Relations.Wide.BI = wideBias := by decide +kernel

/-- The numerators of a multiplier are its fields. -/
theorem zd_eq_packedField (v k : ℕ) :
    Relations.zd v k = packedField Relations.coefficientBits 670 tableBias v k := by
  rw [Relations.zd, bias_eq_tableBias, packedField, Relations.coefficientBits]

/-- The numerators of a multiplier in the wide format are its fields. -/
theorem wide_zd_eq_packedField (v k : ℕ) :
    Relations.Wide.zd v k = packedField Relations.Wide.coefficientBits 1710 wideBias v k := by
  rw [Relations.Wide.zd, bias_eq_wideBias, packedField, Relations.Wide.coefficientBits]

/-- The packed constant part in the comparison of a table with the target. -/
def tableConstant : ℕ :=
  Nat.add tableBias (Nat.mul (Nat.mul tableDenominator (Nat.pow 2 23))
    (Nat.mul (Nat.pow 2 (Nat.mul Relations.coefficientBits 11))
      (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul Relations.coefficientBits 5)) 1)
        (Nat.sub (Nat.pow 2 Relations.coefficientBits) 1))))

/-- The constants of the usual format fulfil the conditions of the comparison. -/
theorem isComparisonConstant_table :
    IsComparisonConstant Relations.coefficientBits 670 Relations.orderCount 11 tableBias
      tableDenominator tableConstant :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The comparison of a multiplier in the usual format with a row of the target. -/
def matchesTableRow (v t : ℕ) : Bool :=
  matchesRow Relations.coefficientBits Relations.orderCount 11 tableBias tableDenominator
    tableConstant v t

/-- **What this comparison says**: in each order the numerator belongs to the row. -/
theorem zd_eq_of_matchesTableRow (v t : ℕ) (h : matchesTableRow v t = true) :
    ∀ k < 16, Relations.zd v k = scaledCoefficient 11 tableDenominator k t := fun k hk => by
  rw [zd_eq_packedField]; exact packedField_eq_of_matchesRow isComparisonConstant_table h k hk

/-- The common denominator is positive. -/
theorem tableDenominator_pos : 0 < tableDenominator := by decide +kernel

/-- The common denominator of the wide format is positive. -/
theorem wideDenominator_pos : 0 < wideDenominator := by decide +kernel

/-! ### What remains -/

/-- A label with its values in the orders `-12`, `-11`, …. -/
abbrev Item := ℕ × (ℕ → ℚ)

/-- The sum of the items with the label `y` in the order `k - 12`. -/
def itemSum (y k : ℕ) (l : List Item) : ℚ := (l.map fun p => if p.1 = y then p.2 k else 0).sum

/-- The sum of no items. -/
theorem itemSum_nil (y k) : itemSum y k [] = 0 := rfl

/-- The sum with one more item. -/
theorem itemSum_cons (y k p l) :
    itemSum y k (p :: l) = (if p.1 = y then p.2 k else 0) + itemSum y k l := by simp [itemSum]

/-- The sum of the items of two lists. -/
theorem itemSum_append (y k l l') :
    itemSum y k (l ++ l') = itemSum y k l + itemSum y k l' := by simp [itemSum]

/-- Two lists of items with increasing labels as one such list. -/
def mergeItems (l : List Item) : List Item → List Item :=
  List.rec (motive := fun _ => List Item → List Item) (fun l' => l')
    (fun p l ih l' => List.rec (motive := fun _ => List Item) (p :: l)
      (fun p' l'' ih' => bif Nat.ble p.1 p'.1 then p :: ih (p' :: l'') else p' :: ih') l') l

/-- The sum of the items of both lists. -/
theorem itemSum_mergeItems (y k : ℕ) :
    ∀ l l' : List Item, itemSum y k (mergeItems l l') = itemSum y k l + itemSum y k l'
  | [], l' => by rw [itemSum_nil, zero_add]; rfl
  | p :: l, l' => by
    induction l' with
    | nil => rw [itemSum_nil, add_zero]; rfl
    | cons p' l'' ih' =>
      have h : mergeItems (p :: l) (p' :: l'') = bif Nat.ble p.1 p'.1 then
        p :: mergeItems l (p' :: l'') else p' :: mergeItems (p :: l) l'' := rfl
      rw [h]
      cases Nat.ble p.1 p'.1 with
      | true =>
        rw [Bool.cond_true, itemSum_cons, itemSum_mergeItems y k l (p' :: l''),
          itemSum_cons y k p l, add_assoc]
      | false => rw [Bool.cond_false, itemSum_cons, ih', itemSum_cons y k p' l'']; ring

/-- A group of items with the label `y` and the sum `a` is zero, or its label belongs to a vanishing
sector. -/
def isZeroGroup (y : ℕ) (a : ℕ → ℚ) : Bool :=
  (List.range 17).all (fun k => decide (a k = 0)) || isZeroLabel y

/-- **The final test**: the items with the same label have the sum zero, or their label belongs to a
vanishing sector; `y` and `a` are the label and the sum of the present group. -/
def sumsVanish (l : List Item) : ℕ → (ℕ → ℚ) → Bool :=
  List.rec (motive := fun _ => ℕ → (ℕ → ℚ) → Bool) (fun y a => isZeroGroup y a)
    (fun p _ ih y a => bif Nat.beq p.1 y then ih y (fun k => p.2 k + a k)
      else (isZeroGroup y a && ih p.1 p.2)) l

/-- A group that passes the test does not count outside the vanishing sectors. -/
theorem eq_zero_of_isZeroGroup {y y₀ : ℕ} {a : ℕ → ℚ} (h : isZeroGroup y a = true)
    (hy : Relations.zeroLab y₀ = false) {k : ℕ} (hk : k < 17) :
    (if y = y₀ then a k else 0) = 0 := by
  split_ifs with h1
  · rw [isZeroGroup, Bool.or_eq_true] at h
    rcases h with h | h
    · exact of_decide_eq_true (List.all_eq_true.1 h k (List.mem_range.2 hk))
    · rw [← h1, zeroLab_of_isZeroLabel h] at hy
      exact absurd hy (by simp)
  · rfl

/-- **What the final test says**: at each label outside the vanishing sectors, the items have the
sum zero in each order. -/
theorem itemSum_eq_zero_of_sumsVanish {y₀ : ℕ} (hy : Relations.zeroLab y₀ = false) {k : ℕ}
    (hk : k < 17) :
    ∀ (l : List Item) (y : ℕ) (a : ℕ → ℚ),
      sumsVanish l y a = true → (if y = y₀ then a k else 0) + itemSum y₀ k l = 0
  | [], y, a, h => by rw [itemSum_nil, add_zero]; exact eq_zero_of_isZeroGroup h hy hk
  | p :: l, y, a, h => by
    have h : (bif Nat.beq p.1 y then sumsVanish l y (fun k => p.2 k + a k)
      else (isZeroGroup y a && sumsVanish l p.1 p.2)) = true := h
    rw [itemSum_cons]
    cases h1 : Nat.beq p.1 y with
    | true =>
      rw [h1] at h
      have h2 := itemSum_eq_zero_of_sumsVanish hy hk l _ _ h
      rw [Nat.eq_of_beq_eq_true h1]
      split_ifs at h2 ⊢ <;> linarith
    | false =>
      rw [h1, Bool.cond_false, Bool.and_eq_true] at h
      rw [eq_zero_of_isZeroGroup h.1 hy hk, zero_add]
      exact itemSum_eq_zero_of_sumsVanish hy hk l _ _ h.2

/-! ### Entries as items -/

/-- Entries of a table of the usual format as items, times `m`. This format begins with the order
`-11`. -/
def tableItems (m : ℚ) (l : List Entry) : List Item :=
  l.map fun p =>
    (p.1, fun k => Nat.rec 0
      (fun j _ => m * packedField Relations.coefficientBits 670 tableBias p.2 j) k)

/-- Entries of a table of the wide format as items, times `m`. -/
def wideItems (m : ℚ) (l : List Entry) : List Item :=
  l.map fun p => (p.1, fun k =>
    m * packedField Relations.Wide.coefficientBits 1710 wideBias p.2 k)

/-- Rows of the target as items, times `m`, with the denominator of the usual format. -/
def targetItems (m : ℚ) (l : List ℕ) : List Item :=
  l.map fun t => (label t, fun k => Nat.rec 0 (fun j _ =>
    bif Nat.beq t 0 then 0 else m * scaledCoefficient 11 tableDenominator j t) k)

/-- The sum of these items is the sum over the entries. -/
theorem itemSum_tableItems (m : ℚ) (l : List Entry) (y j : ℕ) :
    itemSum y (j + 1) (tableItems m l) = m * entrySum (fun v => Relations.zd v j) y l := by
  induction l with
  | nil => simp [tableItems, itemSum, entrySum]
  | cons p l ih =>
    have e : tableItems m (p :: l) =
      (p.1, fun k => Nat.rec 0
        (fun j _ => m * (packedField Relations.coefficientBits 670 tableBias p.2 j : ℚ)) k) ::
        tableItems m l := rfl
    rw [e, itemSum_cons, ih, entrySum_cons, zd_eq_packedField]
    push_cast
    split_ifs <;> ring

/-- In the order `-12` a table of the usual format has nothing. -/
theorem itemSum_tableItems_zero (m : ℚ) (l : List Entry) (y : ℕ) :
    itemSum y 0 (tableItems m l) = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have e : tableItems m (p :: l) =
      (p.1, fun k => Nat.rec 0
        (fun j _ => m * (packedField Relations.coefficientBits 670 tableBias p.2 j : ℚ)) k) ::
        tableItems m l := rfl
    rw [e, itemSum_cons, ih, add_zero]; exact ite_self _

/-- The sum of these items is the sum over the entries of the wide format. -/
theorem itemSum_wideItems (m : ℚ) (l : List Entry) (y k : ℕ) :
    itemSum y k (wideItems m l) = m * entrySum (fun v => Relations.Wide.zd v k) y l := by
  induction l with
  | nil => simp [wideItems, itemSum, entrySum]
  | cons p l ih =>
    have e : wideItems m (p :: l) =
      (p.1, fun k => m * (packedField Relations.Wide.coefficientBits 1710 wideBias p.2 k : ℚ)) ::
        wideItems m l := rfl
    rw [e, itemSum_cons, ih, entrySum_cons, wide_zd_eq_packedField]
    push_cast
    split_ifs <;> ring

/-- The sum of these items is the sum over the rows. -/
theorem itemSum_targetItems (m : ℚ) (l : List ℕ) (y j : ℕ) :
    itemSum y (j + 1) (targetItems m l) =
      m * rowSum (scaledCoefficient 11 tableDenominator j) y l := by
  induction l with
  | nil => simp [targetItems, itemSum, rowSum]
  | cons t l ih =>
    have e : targetItems m (t :: l) =
      (label t, fun k => Nat.rec 0 (fun j _ => bif Nat.beq t 0 then 0 else
        m * (scaledCoefficient 11 tableDenominator j t : ℚ)) k) :: targetItems m l := rfl
    rw [e, itemSum_cons, ih, rowSum_cons]
    cases h : Nat.beq t 0 with
    | true => rw [ite_eq_left (Nat.eq_of_beq_eq_true h)]; simp
    | false =>
      rw [ite_eq_right (Nat.ne_of_beq_eq_false h)]
      push_cast
      simp only [Bool.cond_false]
      split_ifs <;> ring

/-- In the order `-12` the target has nothing. -/
theorem itemSum_targetItems_zero (m : ℚ) (l : List ℕ) (y : ℕ) :
    itemSum y 0 (targetItems m l) = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have e : targetItems m (t :: l) =
      (label t, fun k => Nat.rec 0 (fun j _ => bif Nat.beq t 0 then 0 else
        m * (scaledCoefficient 11 tableDenominator j t : ℚ)) k) :: targetItems m l := rfl
    rw [e, itemSum_cons, ih, add_zero]; exact ite_self _

end QED.FourLoop.GroupV.RemainingRows
