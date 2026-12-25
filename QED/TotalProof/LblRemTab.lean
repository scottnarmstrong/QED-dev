/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemDir
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Table of integrals of monomials over the triangle

Generated. `tri_a_b_c` is the integral of `√x^a √y^b √z^c`; an exponent `-1` is written `n1`.
-/

public section

namespace QED.TotalProof.Lbl

/-- The form in which the table is proved: exponents `l - 1, m - 1, n - 1`. -/
theorem hasTri_of_gHalf (l m n : ℕ) {a b c : ℤ} {v : ℝ} (ha : a = (l : ℤ) - 1)
    (hb : b = (m : ℤ) - 1) (hc : c = (n : ℤ) - 1)
    (hv : gHalf l * gHalf m * gHalf n = v * gHalf (l + m + n + 2))
    (h0 : gHalf (l + m + n + 2) ≠ 0) :
    HasTri (triMono a b c) v := by
  rw [ha, hb, hc]
  refine (hasTri_triMono l m n).congr (fun _ _ => rfl) ?_
  rw [hv, mul_div_cancel_right₀ _ h0]

private theorem sq_pi : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le

theorem tri_n1_0_3 : HasTri (triMono (-1) 0 3) (Real.pi / 8) :=
  hasTri_of_gHalf 0 1 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (3/4 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_n1_1_2 : HasTri (triMono (-1) 1 2) (Real.pi / 12) :=
  hasTri_of_gHalf 0 2 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (1/2 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_n1_1_4 : HasTri (triMono (-1) 1 4) (Real.pi / 24) :=
  hasTri_of_gHalf 0 2 5 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (1 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_n1_2_1 : HasTri (triMono (-1) 2 1) (Real.pi / 12) :=
  hasTri_of_gHalf 0 3 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (1/2 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_n1_3_0 : HasTri (triMono (-1) 3 0) (Real.pi / 8) :=
  hasTri_of_gHalf 0 4 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (3/4 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_n1_3_4 : HasTri (triMono (-1) 3 4) (Real.pi / 80) :=
  hasTri_of_gHalf 0 4 5 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (3/2 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_n1_4_1 : HasTri (triMono (-1) 4 1) (Real.pi / 24) :=
  hasTri_of_gHalf 0 5 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (1 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_n1_4_3 : HasTri (triMono (-1) 4 3) (Real.pi / 80) :=
  hasTri_of_gHalf 0 5 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (3/2 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_0_n1_3 : HasTri (triMono 0 (-1) 3) (Real.pi / 8) :=
  hasTri_of_gHalf 1 0 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (3/4 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_0_1_1 : HasTri (triMono 0 1 1) (Real.pi / 24) :=
  hasTri_of_gHalf 1 2 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (1/4 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_0_2_2 : HasTri (triMono 0 2 2) (1 / 24) :=
  hasTri_of_gHalf 1 3 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]) (by norm_num [gHalf])

theorem tri_0_3_n1 : HasTri (triMono 0 3 (-1)) (Real.pi / 8) :=
  hasTri_of_gHalf 1 4 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (3/4 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_0_3_3 : HasTri (triMono 0 3 3) (3 * Real.pi / 640) :=
  hasTri_of_gHalf 1 4 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (9/16 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_0_4_4 : HasTri (triMono 0 4 4) (1 / 180) :=
  hasTri_of_gHalf 1 5 5 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]) (by norm_num [gHalf])

theorem tri_1_n1_2 : HasTri (triMono 1 (-1) 2) (Real.pi / 12) :=
  hasTri_of_gHalf 2 0 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (1/2 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_1_n1_4 : HasTri (triMono 1 (-1) 4) (Real.pi / 24) :=
  hasTri_of_gHalf 2 0 5 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (1 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_1_0_1 : HasTri (triMono 1 0 1) (Real.pi / 24) :=
  hasTri_of_gHalf 2 1 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (1/4 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_1_1_0 : HasTri (triMono 1 1 0) (Real.pi / 24) :=
  hasTri_of_gHalf 2 2 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (1/4 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_1_1_2 : HasTri (triMono 1 1 2) (Real.pi / 96) :=
  hasTri_of_gHalf 2 2 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (1/4 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_1_1_4 : HasTri (triMono 1 1 4) (Real.pi / 240) :=
  hasTri_of_gHalf 2 2 5 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (1/2 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_1_2_n1 : HasTri (triMono 1 2 (-1)) (Real.pi / 12) :=
  hasTri_of_gHalf 2 3 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (1/2 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_1_2_1 : HasTri (triMono 1 2 1) (Real.pi / 96) :=
  hasTri_of_gHalf 2 3 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (1/4 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_1_2_3 : HasTri (triMono 1 2 3) (Real.pi / 320) :=
  hasTri_of_gHalf 2 3 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (3/8 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_1_3_2 : HasTri (triMono 1 3 2) (Real.pi / 320) :=
  hasTri_of_gHalf 2 4 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (3/8 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_1_4_n1 : HasTri (triMono 1 4 (-1)) (Real.pi / 24) :=
  hasTri_of_gHalf 2 5 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (1 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_1_4_1 : HasTri (triMono 1 4 1) (Real.pi / 240) :=
  hasTri_of_gHalf 2 5 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (1/2 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_2_n1_1 : HasTri (triMono 2 (-1) 1) (Real.pi / 12) :=
  hasTri_of_gHalf 3 0 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (1/2 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_2_0_2 : HasTri (triMono 2 0 2) (1 / 24) :=
  hasTri_of_gHalf 3 1 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]) (by norm_num [gHalf])

theorem tri_2_1_n1 : HasTri (triMono 2 1 (-1)) (Real.pi / 12) :=
  hasTri_of_gHalf 3 2 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (1/2 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_2_1_1 : HasTri (triMono 2 1 1) (Real.pi / 96) :=
  hasTri_of_gHalf 3 2 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (1/4 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_2_1_3 : HasTri (triMono 2 1 3) (Real.pi / 320) :=
  hasTri_of_gHalf 3 2 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (3/8 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_2_2_0 : HasTri (triMono 2 2 0) (1 / 24) :=
  hasTri_of_gHalf 3 3 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]) (by norm_num [gHalf])

theorem tri_2_2_4 : HasTri (triMono 2 2 4) (1 / 360) :=
  hasTri_of_gHalf 3 3 5 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]) (by norm_num [gHalf])

theorem tri_2_3_1 : HasTri (triMono 2 3 1) (Real.pi / 320) :=
  hasTri_of_gHalf 3 4 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (3/8 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_2_4_2 : HasTri (triMono 2 4 2) (1 / 360) :=
  hasTri_of_gHalf 3 5 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]) (by norm_num [gHalf])

theorem tri_2_4_4 : HasTri (triMono 2 4 4) (1 / 1260) :=
  hasTri_of_gHalf 3 5 5 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]) (by norm_num [gHalf])

theorem tri_3_n1_0 : HasTri (triMono 3 (-1) 0) (Real.pi / 8) :=
  hasTri_of_gHalf 4 0 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (3/4 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_3_n1_4 : HasTri (triMono 3 (-1) 4) (Real.pi / 80) :=
  hasTri_of_gHalf 4 0 5 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (3/2 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_3_0_n1 : HasTri (triMono 3 0 (-1)) (Real.pi / 8) :=
  hasTri_of_gHalf 4 1 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (3/4 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_3_0_3 : HasTri (triMono 3 0 3) (3 * Real.pi / 640) :=
  hasTri_of_gHalf 4 1 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (9/16 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_3_1_2 : HasTri (triMono 3 1 2) (Real.pi / 320) :=
  hasTri_of_gHalf 4 2 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (3/8 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_3_2_1 : HasTri (triMono 3 2 1) (Real.pi / 320) :=
  hasTri_of_gHalf 4 3 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (3/8 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_3_3_0 : HasTri (triMono 3 3 0) (3 * Real.pi / 640) :=
  hasTri_of_gHalf 4 4 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (9/16 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_3_4_n1 : HasTri (triMono 3 4 (-1)) (Real.pi / 80) :=
  hasTri_of_gHalf 4 5 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (3/2 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_4_n1_1 : HasTri (triMono 4 (-1) 1) (Real.pi / 24) :=
  hasTri_of_gHalf 5 0 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (1 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_4_n1_3 : HasTri (triMono 4 (-1) 3) (Real.pi / 80) :=
  hasTri_of_gHalf 5 0 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (3/2 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_4_0_4 : HasTri (triMono 4 0 4) (1 / 180) :=
  hasTri_of_gHalf 5 1 5 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]) (by norm_num [gHalf])

theorem tri_4_1_n1 : HasTri (triMono 4 1 (-1)) (Real.pi / 24) :=
  hasTri_of_gHalf 5 2 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (1 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_4_1_1 : HasTri (triMono 4 1 1) (Real.pi / 240) :=
  hasTri_of_gHalf 5 2 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (1/2 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_4_2_2 : HasTri (triMono 4 2 2) (1 / 360) :=
  hasTri_of_gHalf 5 3 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]) (by norm_num [gHalf])

theorem tri_4_2_4 : HasTri (triMono 4 2 4) (1 / 1260) :=
  hasTri_of_gHalf 5 3 5 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]) (by norm_num [gHalf])

theorem tri_4_3_n1 : HasTri (triMono 4 3 (-1)) (Real.pi / 80) :=
  hasTri_of_gHalf 5 4 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]; linear_combination (3/2 : ℝ) * sq_pi) (by norm_num [gHalf])

theorem tri_4_4_0 : HasTri (triMono 4 4 0) (1 / 180) :=
  hasTri_of_gHalf 5 5 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]) (by norm_num [gHalf])

theorem tri_4_4_2 : HasTri (triMono 4 4 2) (1 / 1260) :=
  hasTri_of_gHalf 5 5 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gHalf]) (by norm_num [gHalf])

end QED.TotalProof.Lbl

end
