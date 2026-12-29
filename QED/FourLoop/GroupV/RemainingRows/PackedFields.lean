/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingRows.Comparison
public import QED.FourLoop.GroupV.Relations.MoveBitPacking

/-!
# Packed multipliers compared with the coefficients of the target

A multiplier of a table is a number with `n` fields of `w` bits above its lowest 64 bits. Each field
is the numerator of one order in `d - 4`, with `2 ^ o` added; the common denominator is `K`. The
test `matchesRow` compares a multiplier in one step with the five coefficients of the orders 0 to 4
of a row of the target, which belong to the last five fields. `packedField_eq_of_matchesRow` reads
the result field by field.

`labelledEntries` are the entries of one record of a table: the labels in the form of the hosts,
with their multipliers.
-/

open Finset
open QED.FourLoop.GroupV.TargetRows

@[expose] public section

namespace QED.FourLoop.GroupV.RemainingRows

/-- The lowest `n` fields of `w` bits do not change if the higher bits are removed. -/
theorem digit_mod_two_pow {w n k : ℕ} (hk : k < n) (Y : ℕ) :
    Y % 2 ^ (w * n) / 2 ^ (w * k) % 2 ^ w = Y / 2 ^ (w * k) % 2 ^ w := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < w
  · have h : i + w * k < w * n := by
      have h1 : w * (k + 1) ≤ w * n := Nat.mul_le_mul_left w hk
      rw [mul_add, mul_one] at h1
      omega
    simp [hi, h]
  · simp [hi]

/-- The numerator in the field `k` of a multiplier: `B` is the number `2 ^ o` in each field. -/
def packedField (w o B v k : ℕ) : ℤ := (((v / 2 ^ 64 + B) / 2 ^ (w * k) % 2 ^ w : ℕ) : ℤ) - 2 ^ o

/-- The stored number of the coefficient `j` of a row of the target. -/
def coefficientField (t j : ℕ) : ℕ :=
  Nat.mod (Nat.div t (Nat.pow 2 (Nat.add 72 (Nat.mul 24 j)))) (Nat.pow 2 24)

/-- The first five coefficients of a row in fields of `w` bits, from the field `lo` on. -/
def shiftedCoefficients (w lo t : ℕ) : ℕ :=
  Nat.mul (Nat.add (coefficientField t 0) (Nat.mul (Nat.pow 2 w)
    (Nat.add (coefficientField t 1) (Nat.mul (Nat.pow 2 w)
      (Nat.add (coefficientField t 2) (Nat.mul (Nat.pow 2 w)
        (Nat.add (coefficientField t 3) (Nat.mul (Nat.pow 2 w) (coefficientField t 4)))))))))
    (Nat.pow 2 (Nat.mul w lo))

/-- **The comparison** of a multiplier and a row of the target; `C` is the packed constant part. -/
def matchesRow (w n lo B K C v t : ℕ) : Bool :=
  Nat.beq (Nat.add (Nat.mod (Nat.add (Nat.div v (Nat.pow 2 64)) B) (Nat.pow 2 (Nat.mul w n)))
      (Nat.mul K (shiftedCoefficients w lo t))) C

/-- The value of the field `k` that belongs to a row of the target: minus `K` times the
coefficient. -/
def scaledCoefficient (lo K k t : ℕ) : ℤ :=
  if lo ≤ k then -((K : ℤ) * coefficient t (k - lo)) else 0

/-- The five coefficients as a sum over their fields. -/
theorem shiftedCoefficients_eq_sum (w lo t : ℕ) :
    shiftedCoefficients w lo t = ∑ j ∈ range 5, coefficientField t j * 2 ^ (w * (lo + j)) := by
  simp only [shiftedCoefficients, sum_range_succ, sum_range_zero, Nat.add_eq, Nat.mul_eq,
      Nat.pow_eq]
  ring

/-- The stored number is the coefficient plus `2 ^ 23`. -/
theorem coefficient_eq_coefficientField (t j : ℕ) :
    coefficient t j = (coefficientField t j : ℤ) - 2 ^ 23 := by
  have h : t / 2 ^ (72 + 24 * j) % 2 ^ 24 = coefficientField t j := rfl
  rw [coefficient, Int.subNatNat_eq_coe, h]
  push_cast
  rfl

/-- The stored number of a coefficient has 24 bits. -/
theorem coefficientField_lt (t j : ℕ) : coefficientField t j < 2 ^ 24 :=
  Nat.mod_lt _ (show 0 < 2 ^ 24 by norm_num)

/-- What the constants of a comparison have to fulfil: the coefficients belong to the last five
fields, no field overflows, and `C` is the packed constant part. -/
structure IsComparisonConstant (w o n lo B K C : ℕ) : Prop where
  size : n = lo + 5
  small : 2 ^ o + K * 2 ^ 23 < 2 ^ w
  large : K * 2 ^ 23 ≤ 2 ^ o
  constant_eq : C = ∑ k ∈ range n, (2 ^ o + if lo ≤ k then K * 2 ^ 23 else 0) * 2 ^ (w * k)

/-- **What a passed comparison says**: each field of the multiplier belongs to the row. -/
theorem packedField_eq_of_matchesRow {w o n lo B K C : ℕ} (hc : IsComparisonConstant w o n lo B K C)
    {v t : ℕ} (h : matchesRow w n lo B K C v t = true) :
    ∀ k < n, packedField w o B v k = scaledCoefficient lo K k t := by
  intro k hk
  have h1 : (v / 2 ^ 64 + B) % 2 ^ (w * n) + K * shiftedCoefficients w lo t = C :=
      Nat.eq_of_beq_eq_true h
  let d (k : ℕ) : ℕ := 2 ^ o + (if lo ≤ k then K * 2 ^ 23 else 0) -
    (if lo ≤ k then K * coefficientField t (k - lo) else 0)
  have hle (k : ℕ) : (if lo ≤ k then K * coefficientField t (k - lo) else 0) ≤
      2 ^ o + if lo ≤ k then K * 2 ^ 23 else 0 := by
    split_ifs
    · have h2 : K * coefficientField t (k - lo) ≤ K * 2 ^ 24 :=
        Nat.mul_le_mul_left K (coefficientField_lt _ _).le
      have h3 := hc.large
      omega
    · exact Nat.zero_le _
  have h2 : K * shiftedCoefficients w lo t =
      ∑ k ∈ range n, (if lo ≤ k then K * coefficientField t (k - lo) else 0) * 2 ^ (w * k) := by
    rw [shiftedCoefficients_eq_sum, hc.size, sum_range_add, mul_sum]
    rw [sum_eq_zero (s := range lo) fun i hi => by
      rw [ite_eq_right (not_le.2 (mem_range.1 hi)), zero_mul], zero_add]
    exact sum_congr rfl fun j _ => by
      rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left, mul_assoc]
  have h3 : (v / 2 ^ 64 + B) % 2 ^ (w * n) = ∑ k ∈ range n, d k * 2 ^ (w * k) := by
    have h4 : ∑ k ∈ range n, d k * 2 ^ (w * k) + K * shiftedCoefficients w lo t = C := by
      rw [h2, hc.constant_eq, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by rw [← add_mul, Nat.sub_add_cancel (hle k)]
    omega
  have h5 (k : ℕ) : d k < 2 ^ w := by
    refine (Nat.sub_le _ _).trans_lt (lt_of_le_of_lt ?_ hc.small)
    split_ifs <;> omega
  have h6 : (v / 2 ^ 64 + B) / 2 ^ (w * k) % 2 ^ w = d k := by
    rw [← digit_mod_two_pow hk, h3]
    exact (Relations.MoveRowProof.digit_pack w n d (fun i _ => h5 i) k).trans (ite_eq_left hk)
  rw [packedField, h6, Nat.cast_sub (hle k), scaledCoefficient]
  split_ifs
  · rw [coefficient_eq_coefficientField]; push_cast; ring
  · simp

/-! ### The entries of a record -/

/-- The powers in the first `n` places of a label of a table, as places of a label of the hosts. -/
def hostPowers (L n : ℕ) : ℕ :=
  Nat.rec 0 (fun a s => Nat.add s (Nat.mul
    (Nat.sub (Nat.mod (Nat.div L (Nat.pow 2 (Nat.mul 8 a))) 256) 2) (Nat.pow 16 a))) n

/-- The label of the hosts for the label `L` of a table; `fam` is the list of the hosts of the
table. -/
def hostLabel (fam : List ℕ) (L : ℕ) : ℕ :=
  Nat.add (Nat.mul (fam.getD (Nat.div L (Nat.pow 2 112)) 0) (Nat.pow 16 14)) (hostPowers L 14)

/-- The powers as a sum over the places. -/
theorem hostPowers_eq_sum (L : ℕ) :
    ∀ n, hostPowers L n = ∑ a ∈ range n, (L / 2 ^ (8 * a) % 256 - 2) * 16 ^ a
  | 0 => rfl
  | n + 1 => by rw [sum_range_succ, ← hostPowers_eq_sum L n]; rfl

/-- This is the label `Relations.unp`, in a form that the kernel evaluates fast. -/
theorem hostLabel_eq_unp (fam : List ℕ) (L : ℕ) : hostLabel fam L = Relations.unp fam L := by
  rw [Relations.unp, ← hostPowers_eq_sum]
  have e : ∀ a b : ℕ, Nat.div a b = a / b := fun _ _ => rfl
  simp only [hostLabel, Nat.add_eq, Nat.mul_eq, Nat.pow_eq, e]

/-- The entries for the labels `ls`; `sel r` is the multiplier in the place `r`, and the places
begin with the given number. -/
def labelledEntries (fam : List ℕ) (sel : ℕ → ℕ) (ls : List ℕ) : ℕ → List Entry :=
  List.rec (motive := fun _ => ℕ → List Entry) (fun _ => [])
    (fun L _ ih r => (hostLabel fam L, sel r) :: ih (Nat.succ r)) ls

/-- The sum over the entries of a record as a sum over the places. -/
theorem entrySum_labelledEntries (fam : List ℕ) (sel : ℕ → ℕ) (z : ℕ → ℤ) (y : ℕ) :
    ∀ (n : ℕ) (ls : List ℕ) (s : ℕ),
    entrySum z y (labelledEntries fam sel (ls.take n) s) =
      ∑ r ∈ range n, if (ls[r]?).map (Relations.unp fam) = some y then z (sel (r + s)) else 0
  | 0, ls, s => by simp [labelledEntries, entrySum]
  | n + 1, [], s => by simp [labelledEntries, entrySum]
  | n + 1, L :: ls, s => by
    have h : labelledEntries fam sel ((L :: ls).take (n + 1)) s =
        (hostLabel fam L, sel s) :: labelledEntries fam sel (ls.take n) (s + 1) := rfl
    have h1 : (∑ r ∈ range n,
          if (ls[r]?).map (Relations.unp fam) = some y then z (sel (r + (s + 1))) else 0) =
        ∑ r ∈ range n, if ((L :: ls)[r + 1]?).map (Relations.unp fam) = some y then
          z (sel (r + 1 + s)) else 0 :=
      sum_congr rfl fun r _ => by rw [List.getElem?_cons_succ, show r + (s + 1) = r + 1 + s by ring]
    have h2 : (if (hostLabel fam L, sel s).1 = y then z (hostLabel fam L, sel s).2 else 0) =
        if ((L :: ls)[0]?).map (Relations.unp fam) = some y then z (sel (0 + s)) else 0 := by
      rw [List.getElem?_cons_zero, Option.map_some, zero_add, hostLabel_eq_unp]
      simp only [Option.some.injEq]
    rw [h, entrySum_cons, entrySum_labelledEntries fam sel z y n ls (s + 1), sum_range_succ', h1,
        h2, add_comm]

end QED.FourLoop.GroupV.RemainingRows
