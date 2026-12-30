/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingRows.SortedItems
public import QED.FourLoop.GroupV.Relations.NextUnpacking

/-!
# Comparison and final test for tables with the orders -19 to 4

`matchesRowNext` compares a multiplier of a table in the format `Relations.Next` with a row of the
target. The common denominator `K` of the multipliers belongs to the table, and `nextConstant K` is
the packed constant part of the comparison; `IsDenominatorNext` is what the kernel tests about `K`.

As in `FinalTest.lean`, exceptions become items, here with the orders `-19` to `4`. If a list of
items passes the test `sumsVanishNext`, the sum over the items is zero at each label outside the
vanishing sectors.
-/

open Finset
open QED.FourLoop.GroupV.TargetRows

@[expose] public section

namespace QED.FourLoop.GroupV.RemainingRows

/-! ### The comparison with a row of the target -/

/-- The number that the library adds to each field of a multiplier. -/
def nextBias : ℕ :=
  repeatedBias Relations.Next.coefficientBits (Relations.Next.coefficientBits - 18)
    Relations.Next.orderCount

/-- The library adds the same number. -/
private theorem bias_eq_nextBias : Relations.Next.BI = nextBias := by decide +kernel

/-- The numerators of a multiplier are its fields. -/
theorem next_zd_eq_packedField (v k : ℕ) :
    Relations.Next.zd v k = packedField Relations.Next.coefficientBits
      (Relations.Next.coefficientBits - 18) nextBias v k := by
  rw [Relations.Next.zd, bias_eq_nextBias, packedField, Relations.Next.coefficientBits]

/-- The packed constant part in the comparison of a table with the common denominator `K`. -/
def nextConstant (K : ℕ) : ℕ :=
  Nat.add nextBias (Nat.mul (Nat.mul K (Nat.pow 2 23))
    (Nat.mul (Nat.pow 2 (Nat.mul Relations.Next.coefficientBits 19))
      (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul Relations.Next.coefficientBits 5)) 1)
        (Nat.sub (Nat.pow 2 Relations.Next.coefficientBits) 1))))

/-- The common denominator `K` fulfils the conditions of the comparison. -/
abbrev IsDenominatorNext (K : ℕ) : Prop :=
  IsComparisonConstant Relations.Next.coefficientBits (Relations.Next.coefficientBits - 18)
    Relations.Next.orderCount 19 nextBias K (nextConstant K)

/-- The constants of a comparison, from the packed bias `B` and the packed ones `L` of the last five
fields. -/
private theorem isComparisonConstant_of_eq {w o n lo B K L : ℕ} (size : n = lo + 5)
    (room : 2 * 2 ^ o < 2 ^ w)
    (large : Nat.ble (Nat.mul K (Nat.pow 2 23)) (Nat.pow 2 o) = true)
    (hB : B = ∑ k ∈ range n, 2 ^ o * 2 ^ (w * k))
    (hL : L = ∑ k ∈ range n, if lo ≤ k then 2 ^ (w * k) else 0) :
    IsComparisonConstant w o n lo B K (B + K * 2 ^ 23 * L) where
  size := size
  small := lt_of_le_of_lt
    (by rw [two_mul]; exact Nat.add_le_add_left (Nat.le_of_ble_eq_true large) _) room
  large := Nat.le_of_ble_eq_true large
  constant_eq := by
    rw [hB, hL, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> ring

/-- A common denominator that leaves room for the numerators of the target fulfils the conditions of
the comparison. -/
theorem isDenominatorNext_of_ble {K : ℕ} (h : Nat.ble (Nat.mul K (Nat.pow 2 23))
    (Nat.pow 2 (Relations.Next.coefficientBits - 18)) = true) : IsDenominatorNext K :=
  isComparisonConstant_of_eq (o := Relations.Next.coefficientBits - 18) rfl (by decide +kernel) h
    (by decide +kernel) (by decide +kernel)

/-- The comparison of a multiplier with a row of the target. -/
def matchesRowNext (K v t : ℕ) : Bool :=
  matchesRow Relations.Next.coefficientBits Relations.Next.orderCount 19 nextBias K (nextConstant K)
    v t

/-- **What this comparison says**: in each order the numerator belongs to the row. -/
theorem zd_eq_of_matchesRowNext {K : ℕ} (hK : IsDenominatorNext K) (v t : ℕ)
    (h : matchesRowNext K v t = true) :
    ∀ k < 24, Relations.Next.zd v k = scaledCoefficient 19 K k t := fun k hk => by
  rw [next_zd_eq_packedField]; exact packedField_eq_of_matchesRow hK h k hk

/-! ### The final test -/

/-- A group of items with the label `y` and the sum `a` is zero in the 24 orders, or its label
belongs to a vanishing sector. -/
def isZeroGroupNext (y : ℕ) (a : ℕ → ℚ) : Bool :=
  (List.range 24).all (fun k => decide (a k = 0)) || isZeroLabel y

/-- **The final test**: the items with the same label have the sum zero, or their label belongs to a
vanishing sector; `y` and `a` are the label and the sum of the present group. -/
def sumsVanishNext (l : List Item) : ℕ → (ℕ → ℚ) → Bool :=
  List.rec (motive := fun _ => ℕ → (ℕ → ℚ) → Bool) (fun y a => isZeroGroupNext y a)
    (fun p _ ih y a => bif Nat.beq p.1 y then ih y (fun k => p.2 k + a k)
      else (isZeroGroupNext y a && ih p.1 p.2)) l

/-- A group that passes the test does not count outside the vanishing sectors. -/
private theorem eq_zero_of_isZeroGroupNext {y y₀ : ℕ} {a : ℕ → ℚ} (h : isZeroGroupNext y a = true)
    (hy : Relations.zeroLab y₀ = false) {k : ℕ} (hk : k < 24) :
    (if y = y₀ then a k else 0) = 0 := by
  split_ifs with h1
  · rw [isZeroGroupNext, Bool.or_eq_true] at h
    rcases h with h | h
    · exact of_decide_eq_true (List.all_eq_true.1 h k (List.mem_range.2 hk))
    · rw [← h1, zeroLab_of_isZeroLabel h] at hy
      exact absurd hy (by simp)
  · rfl

/-- **What the final test says**: at each label outside the vanishing sectors, the items have the
sum zero in each order. -/
theorem itemSum_eq_zero_of_sumsVanishNext {y₀ : ℕ} (hy : Relations.zeroLab y₀ = false) {k : ℕ}
    (hk : k < 24) :
    ∀ (l : List Item) (y : ℕ) (a : ℕ → ℚ),
      sumsVanishNext l y a = true → (if y = y₀ then a k else 0) + itemSum y₀ k l = 0
  | [], y, a, h => by rw [itemSum_nil, add_zero]; exact eq_zero_of_isZeroGroupNext h hy hk
  | p :: l, y, a, h => by
    have h : (bif Nat.beq p.1 y then sumsVanishNext l y (fun k => p.2 k + a k)
      else (isZeroGroupNext y a && sumsVanishNext l p.1 p.2)) = true := h
    rw [itemSum_cons]
    cases h1 : Nat.beq p.1 y with
    | true =>
      rw [h1] at h
      have h2 := itemSum_eq_zero_of_sumsVanishNext hy hk l _ _ h
      rw [Nat.eq_of_beq_eq_true h1]
      split_ifs at h2 ⊢ <;> linarith
    | false =>
      rw [h1, Bool.cond_false, Bool.and_eq_true] at h
      rw [eq_zero_of_isZeroGroupNext h.1 hy hk, zero_add]
      exact itemSum_eq_zero_of_sumsVanishNext hy hk l _ _ h.2

/-! ### Entries and rows as items -/

/-- Entries of a table as items, times `m`. -/
def nextItems (m : ℚ) (l : List Entry) : List Item :=
  l.map fun p => (p.1, fun k => m * packedField Relations.Next.coefficientBits
    (Relations.Next.coefficientBits - 18) nextBias p.2 k)

/-- Rows of the target as items, times `-(m K)`, in the orders from `-19` on; the sign is the one of
`scaledCoefficient`. -/
def targetItemsNext (K : ℕ) (m : ℚ) (l : List ℕ) : List Item :=
  l.map fun t => (label t, fun k => bif Nat.beq t 0 then 0 else m * scaledCoefficient 19 K k t)

/-- The sum of these items is the sum over the entries. -/
theorem itemSum_nextItems (m : ℚ) (l : List Entry) (y k : ℕ) :
    itemSum y k (nextItems m l) = m * entrySum (fun v => Relations.Next.zd v k) y l := by
  induction l with
  | nil => simp [nextItems, itemSum, entrySum]
  | cons p l ih =>
    have e : nextItems m (p :: l) =
      (p.1, fun k => m * (packedField Relations.Next.coefficientBits
        (Relations.Next.coefficientBits - 18) nextBias p.2 k : ℚ)) :: nextItems m l := rfl
    rw [e, itemSum_cons, ih, entrySum_cons, next_zd_eq_packedField]
    push_cast
    split_ifs <;> ring

/-- The sum of these items is the sum over the rows. -/
theorem itemSum_targetItemsNext (K : ℕ) (m : ℚ) (l : List ℕ) (y k : ℕ) :
    itemSum y k (targetItemsNext K m l) = m * rowSum (scaledCoefficient 19 K k) y l := by
  induction l with
  | nil => simp [targetItemsNext, itemSum, rowSum]
  | cons t l ih =>
    have e : targetItemsNext K m (t :: l) =
      (label t, fun k => bif Nat.beq t 0 then 0 else m * (scaledCoefficient 19 K k t : ℚ)) ::
        targetItemsNext K m l := rfl
    rw [e, itemSum_cons, ih, rowSum_cons]
    cases h : Nat.beq t 0 with
    | true => rw [ite_eq_left (Nat.eq_of_beq_eq_true h)]; simp
    | false =>
      rw [ite_eq_right (Nat.ne_of_beq_eq_false h)]
      push_cast
      simp only [Bool.cond_false]
      split_ifs <;> ring

end QED.FourLoop.GroupV.RemainingRows
