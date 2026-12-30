/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.GradeSlope

/-! # Checking the weighted difference at a common endpoint -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open Finset

/-- The absolute cross-multiplied difference between two endpoint digits. -/
def jumpNumerator (a b : ℕ → ℤ) (da db : ℕ) (j : ℕ) : ℕ :=
  (a j * (db : ℤ) - b j * (da : ℤ)).natAbs

/-- The integer cost of the jump before division by the three scales. -/
def jumpBill (a b : ℕ → ℤ) (da db : ℕ) (env : ℕ → ℕ) (n : ℕ) : ℕ :=
  bill (jumpNumerator a b da db) env n

/-- An integer jump bill bounds the change of the pairing at the common endpoint. -/
theorem jump_le {n da db cap : ℕ} {a b : ℕ → ℤ} {env : ℕ → ℕ} {G : Fin n → ℝ}
    (ha : 0 < da) (hb : 0 < db) (hc : 0 < cap)
    (hG : ∀ j, |G j| ≤ (env j : ℝ) / cap) :
    |(∑ j : Fin n, (a j : ℝ) / da * G j) - ∑ j : Fin n, (b j : ℝ) / db * G j| ≤
      (jumpBill a b da db env n : ℝ) / (cap * da * db) := by
  have hda : (0 : ℝ) < da := by exact_mod_cast ha
  have hdb : (0 : ℝ) < db := by exact_mod_cast hb
  have hdc : (0 : ℝ) < cap := by exact_mod_cast hc
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold jumpBill
  rw [bill_eq, Nat.cast_sum, Finset.sum_div]
  simp only [Nat.cast_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← sub_mul, abs_mul]
  calc
    |(a j : ℝ) / da - (b j : ℝ) / db| * |G j|
        ≤ |(a j : ℝ) / da - (b j : ℝ) / db| * ((env j : ℝ) / cap) :=
      mul_le_mul_of_nonneg_left (hG j) (abs_nonneg _)
    _ = ((jumpNumerator a b da db j : ℝ) * env j) / (cap * da * db) := by
      have h : (a j : ℝ) / da - (b j : ℝ) / db =
          ((a j : ℝ) * db - (b j : ℝ) * da) / (da * db) := by
        field_simp
      rw [h, abs_div, abs_of_pos (mul_pos hda hdb)]
      rw [jumpNumerator, Nat.cast_natAbs, Int.cast_abs]
      push_cast
      field_simp

end QED.FourLoop.GroupV.LegsGraded.Feed478
