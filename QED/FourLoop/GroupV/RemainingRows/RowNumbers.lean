/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingRows.NextTargetIdentity
public import QED.FourLoop.GroupV.Relations.NextMultiplierCoefficients
public import QED.FourLoop.GroupV.RemainingRows.ClosingLabels

/-!
# The rows of a closing record as numbers of rows of the target

A row of a stored target is one number: the label, a mark and the coefficients of the orders from 0
on, with 24 bits for each. `rowNumber` writes a row with integer coefficients in this form, from its
label and its stored numerators. `rowNumber_parts` says that the label and the coefficients can be
read again. So a row of a table can be compared with a row of the target by one comparison of two
numbers.
-/

open Finset
open QED.FourLoop.GroupV.TargetRows
open QED.FourLoop.GroupV.Relations (JoinTable labsU uRow closeU ones dat lev)
open QED.FourLoop.GroupV.Relations.Next (coefficientBits orderCount rowMask rowStart multipliers zd)
open QED.FourLoop.GroupV.Relations.MoveRowProof (pack digit digit_pack ones_pack)

@[expose] public section

namespace QED.FourLoop.GroupV.RemainingRows

/-! ### The number of a row -/

/-- The remainder modulo `2 ^ (w - 24) - 1` brings the numerators of a row from `w` bits for each
to 24 bits for each. -/
theorem mod_two_pow_sub_one {w : ℕ} (hw : 200 ≤ w) {f : ℕ → ℕ} (hf : ∀ j, f j < 2 ^ 23) {m : ℕ}
    (hm : m ≤ 5) : (∑ j ∈ range m, f j * 2 ^ (w * j)) % (2 ^ (w - 24) - 1) =
      ∑ j ∈ range m, f j * 2 ^ (24 * j) := by
  have h1 : (2 : ℕ) ^ 176 ≤ 2 ^ (w - 24) := Nat.pow_le_pow_right two_pos (by omega)
  have h2 : 2 ^ w ≡ 2 ^ 24 [MOD 2 ^ (w - 24) - 1] := by
    have e : 2 ^ w = 2 ^ 24 + (2 ^ (w - 24) - 1) * 2 ^ 24 := by
      rw [Nat.sub_mul, ← pow_add, Nat.sub_add_cancel (by omega), one_mul, Nat.add_sub_cancel']
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [e, Nat.ModEq, Nat.add_mul_mod_self_left]
  have h3 : ∀ m, ∑ j ∈ range m, f j * 2 ^ (w * j) ≡ ∑ j ∈ range m, f j * 2 ^ (24 * j)
      [MOD 2 ^ (w - 24) - 1] := by
    intro m
    induction m with
    | zero => exact Nat.ModEq.refl _
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ, pow_mul, pow_mul]
      exact ih.add ((h2.pow m).mul_left _)
  have h4 : ∑ j ∈ range m, f j * 2 ^ (24 * j) < 2 ^ (24 * 5) :=
    (Relations.MoveRowProof.pack_lt 24 m f fun i _ => (hf i).trans (by norm_num)).trans_le
      (Nat.pow_le_pow_right two_pos (by omega))
  have h5 := h3 m
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (h4.trans (by omega))] at h5

/-- The constant part of the coefficients in the number of a row: the bias `2 ^ 23` of all five
coefficients, and the bias `2 ^ (b - 1)` of the stored numerators, which begin with the order
`k - 19`. -/
def rowConstant (b k : ℕ) : ℕ :=
  Nat.add (Nat.mul (ones 24 5) (Nat.pow 2 23))
    (Nat.mul (Nat.mul (ones 24 (Nat.sub 24 k)) (Nat.pow 2 (Nat.sub b 1)))
      (Nat.pow 2 (Nat.mul 24 (Nat.sub k 19))))

/-- The number of a row of the target from its label `y` and the numerators `s`, for the constants
`C = rowConstant b k` and `z = 24 (k - 19)`. The coefficients are minus the numerators. -/
def rowNumber (C z y s : ℕ) : ℕ :=
  Nat.add y (Nat.mul (Nat.sub C (Nat.mul s (Nat.pow 2 z))) (Nat.pow 2 72))

/-- The five coefficients of `rowNumber`, with their bias. -/
private theorem rowConstant_eq {b k : ℕ} (hb : 1 ≤ b) (hb' : b ≤ 23) (hk : 19 ≤ k) (hk' : k ≤ 24)
    {f : ℕ → ℕ} (hf : ∀ j, f j < 2 ^ b) :
    rowConstant b k = pack 24 5 (fun i => if k - 19 ≤ i then
        2 ^ 23 + 2 ^ (b - 1) - f (i - (k - 19)) else 2 ^ 23) +
      (∑ j ∈ range (24 - k), f j * 2 ^ (24 * j)) * 2 ^ (24 * (k - 19)) := by
  have h1 : (2 : ℕ) ^ (b - 1) ≤ 2 ^ 22 := Nat.pow_le_pow_right two_pos (by omega)
  have h2 : (2 : ℕ) ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb]
  have hf' (j : ℕ) : f j < 2 * 2 ^ (b - 1) := h2 ▸ hf j
  change ones 24 5 * 2 ^ 23 + ones 24 (24 - k) * 2 ^ (b - 1) * 2 ^ (24 * (k - 19)) = _
  generalize (2 : ℕ) ^ (b - 1) = B at h1 hf' ⊢
  have h3 := hf' 0
  have h4 := hf' 1
  have h5 := hf' 2
  have h6 := hf' 3
  have h7 := hf' 4
  rw [ones_pack 24 5 (by norm_num), ones_pack 24 (24 - k) (by norm_num)]
  interval_cases k <;> simp [pack, sum_range_succ] <;> omega

/-- **The parts of the number of a row**: the label, and the coefficients with their bias. -/
theorem rowNumber_parts {b k : ℕ} (hb : 1 ≤ b) (hb' : b ≤ 23) (hk : 19 ≤ k) (hk' : k ≤ 24)
    {f : ℕ → ℕ} (hf : ∀ j, f j < 2 ^ b) {y : ℕ} (hy : y < 2 ^ 64) {R : ℕ}
    (hR : R = rowNumber (rowConstant b k) (24 * (k - 19)) y
      (∑ j ∈ range (24 - k), f j * 2 ^ (24 * j))) :
    label R = y ∧ R ≠ 0 ∧ ∀ i < 5, (coefficient R i : ℤ) =
      if k - 19 ≤ i then 2 ^ (b - 1) - (f (i - (k - 19)) : ℤ) else 0 := by
  have h1 : (2 : ℕ) ^ (b - 1) ≤ 2 ^ 22 := Nat.pow_le_pow_right two_pos (by omega)
  have h2 : (2 : ℕ) ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb]
  let e (i : ℕ) : ℕ := if k - 19 ≤ i then 2 ^ 23 + 2 ^ (b - 1) - f (i - (k - 19)) else 2 ^ 23
  have he (i : ℕ) : 0 < e i ∧ e i < 2 ^ 24 := by
    have := hf (i - (k - 19))
    dsimp only [e]
    split_ifs <;> omega
  have hR : R = y + pack 24 5 e * 2 ^ 72 := by
    rw [hR]
    change y + (rowConstant b k - _ * 2 ^ (24 * (k - 19))) * 2 ^ 72 = _
    rw [rowConstant_eq hb hb' hk hk' hf, Nat.add_sub_cancel]
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · rw [label, hR, show pack 24 5 e * 2 ^ 72 = pack 24 5 e * 2 ^ 8 * 2 ^ 64 by ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  · have h3 : 0 < pack 24 5 e := by
      have h4 := digit_pack 24 5 e (fun i _ => (he i).2) 0
      rw [ite_eq_left (by norm_num)] at h4
      refine Nat.pos_of_ne_zero fun h5 => ?_
      rw [h5, digit, Nat.zero_div, Nat.zero_mod] at h4
      exact (he 0).1.ne h4
    rw [hR]
    exact (Nat.add_pos_right _ (Nat.mul_pos h3 (Nat.two_pow_pos 72))).ne'
  · have h3 : R / 2 ^ 72 = pack 24 5 e := by
      rw [hR, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 72),
        Nat.div_eq_of_lt (hy.trans (by norm_num)), Nat.zero_add]
    have h4 : R / 2 ^ (72 + 24 * i) % 2 ^ 24 = e i := by
      rw [pow_add, ← Nat.div_div_eq_div_mul, h3]
      exact (digit_pack 24 5 e (fun i _ => (he i).2) i).trans (ite_eq_left hi)
    have := hf (i - (k - 19))
    rw [coefficient, Int.subNatNat_eq_coe, h4]
    dsimp only [e]
    split_ifs
    · rw [Nat.cast_sub (by omega)]; push_cast; ring
    · simp

end QED.FourLoop.GroupV.RemainingRows
