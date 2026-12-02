/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2Prim
public import QED.ThreeLoopD.SetDMastersI5C2Tz

/-!
# The large-radius limit of the second radial primitive
-/

public section

open Set Real Filter Topology QED.Polylog QED.Polylog.HPL QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD


private noncomputable def i5D2 (x : ℝ) : ℝ :=
  let ell := 2 * log (1 - x) - log x
  i5Phi2 x - (19 / 24 * ell ^ 4 - ell ^ 3 / 3 - π ^ 2 / 3 * ell ^ 2 -
    6 * ell ^ 2 + (2 * zeta3 + 24) * ell)

private noncomputable def i5C2Q0 (a : Fin 63 → ℝ) : ℝ :=
    ((((((-1 / 6 * (a 0) ^ 3 * π ^ 2 - 26 * (a 0) ^ 3 + 1 / 6 * (a 0) * π ^ 2 + 26 * (a 0)) * (a
      1)) + (((-38 / 3 * (a 0) ^ 11) * (a 2) ^ 4) + ((-76 / 3 * (a 0) ^ 10 - 152 / 3 * (a 0) ^ 9 -
      8 / 3 * (a 0) ^ 8) * (a 2) ^ 3))) + ((((-19 * (a 0) ^ 9 - 76 * (a 0) ^ 8 - 80 * (a 0) ^ 7 - 8
      * (a 0) ^ 6 + 4 / 3 * (a 0) ^ 5 * π ^ 2 + 24 * (a 0) ^ 5) * (a 2) ^ 2) + ((-19 / 3 * (a 0) ^
      8 - 38 * (a 0) ^ 7 - 78 * (a 0) ^ 6 - 176 / 3 * (a 0) ^ 5 + 4 / 3 * (a 0) ^ 4 * π ^ 2 + 16 *
      (a 0) ^ 4 + 23 / 6 * (a 0) ^ 3 * π ^ 2 + 2 * (a 0) ^ 3 * zeta3 - 18 * (a 0) ^ 3 - 5 / 3 * (a
      0) ^ 2 * π ^ 2 + 74 * (a 0) ^ 2 + 1 / 2 * (a 0) * π ^ 2 + 2 * (a 0) * zeta3 + 40 * (a 0)) *
      (a 2))) + (((16 * (a 0) ^ 3 - 16 * (a 0)) * (a 3)) + ((10 * (a 0) ^ 3 - 10 * (a 0)) * (a
      4))))) + ((((1 / 6 * (a 0) ^ 3 * π ^ 2 + 16 * (a 0) ^ 3 + 22 * (a 0) ^ 2 + 1 / 6 * (a 0) * π
      ^ 2 + 26 * (a 0)) * (a 5)) + (((40 * (a 0) ^ 3 - 78 * (a 0) ^ 2 - 2 / 3 * (a 0) * π ^ 2 + 36
      * (a 0)) * (a 6)) + ((10 * (a 0) ^ 3 - 10 * (a 0)) * (a 7)))) + ((((2 / 3 * (a 0) ^ 3 * π ^ 2
      - 60 * (a 0) ^ 3 - 4 / 3 * (a 0) ^ 2 * π ^ 2 + 12 * (a 0) ^ 2 + 2 / 3 * (a 0) * π ^ 2 + 48 *
      (a 0)) * (a 8)) + ((-4 * (a 0) ^ 3 + 4 * (a 0)) * (a 9))) + (((-4 * (a 0) ^ 3 + 4 * (a 0)) *
      (a 12)) + ((12 * (a 0) ^ 3 - 12 * (a 0)) * (a 13)))))) + (((((-18 * (a 0) ^ 3 - 4 * (a 0) ^ 2
      - 18 * (a 0)) * (a 14)) + (((4 * (a 0) ^ 3 + 16 * (a 0) ^ 2) * (a 15)) + ((21 * (a 0) ^ 3 -
      52 * (a 0) ^ 2 + 21 * (a 0)) * (a 16)))) + ((((-8 * (a 0) ^ 3 + 4 / 3 * (a 0) ^ 2 * π ^ 2 -
      16 * (a 0) ^ 2 - 8 * (a 0)) * (a 17)) + ((4 * (a 0) ^ 3) * (a 18))) + (((52 * (a 0) ^ 3 - 52
      * (a 0) ^ 2 + 52 * (a 0)) * (a 19)) + ((-4 * (a 0) ^ 3 + 4 * (a 0)) * (a 20))))) + ((((12 *
      (a 0) ^ 3 - 12 * (a 0)) * (a 21)) + (((40 * (a 0) ^ 3 - 76 * (a 0) ^ 2 + 36 * (a 0)) * (a
      22)) + ((24 * (a 0) ^ 3 - 48 * (a 0) ^ 2 + 24 * (a 0)) * (a 23)))) + ((((12 * (a 0) ^ 3 - 12
      * (a 0)) * (a 24)) + ((-28 * (a 0) ^ 3 + 28 * (a 0)) * (a 25))) + (((4 * (a 0) ^ 3 + 4 * (a
      0)) * (a 27)) + ((-4 * (a 0) ^ 3 + 4 * (a 0)) * (a 29))))))) + ((((((4 * (a 0) ^ 3 + 4 * (a
      0)) * (a 30)) + (((-12 * (a 0) ^ 3 - 12 * (a 0)) * (a 31)) + ((-20 * (a 0) ^ 3 + 36 * (a 0) ^
      2 - 20 * (a 0)) * (a 32)))) + ((((4 * (a 0) ^ 3 - 16 * (a 0) ^ 2 + 20 * (a 0)) * (a 33)) +
      ((-4 * (a 0) ^ 3 + 4 * (a 0) ^ 2 - 4 * (a 0)) * (a 34))) + (((6 * (a 0) ^ 3 + 30 * (a 0) ^ 2
      + 6 * (a 0)) * (a 35)) + ((4 * (a 0) ^ 3 - 16 * (a 0) ^ 2 + 20 * (a 0)) * (a 36))))) + ((((-6
      * (a 0) ^ 3 - 16 * (a 0) ^ 2 - 6 * (a 0)) * (a 37)) + (((4 * (a 0) ^ 3 + 4 * (a 0)) * (a 38))
      + ((-12 * (a 0) ^ 3 - 12 * (a 0)) * (a 39)))) + ((((-8 * (a 0) ^ 3 + 4 * (a 0) ^ 2) * (a 40))
      + ((4 * (a 0) ^ 3 - 8 * (a 0) ^ 2 + 4 * (a 0)) * (a 41))) + (((-12 * (a 0) ^ 3 - 12 * (a 0))
      * (a 42)) + ((44 * (a 0) ^ 3 - 32 * (a 0) ^ 2 + 44 * (a 0)) * (a 43)))))) + (((((-36 * (a 0)
      ^ 3 + 72 * (a 0) ^ 2 - 36 * (a 0)) * (a 44)) + (((16 * (a 0) ^ 3 - 32 * (a 0) ^ 2 + 16 * (a
      0)) * (a 45)) + ((10 * (a 0) ^ 3 - 20 * (a 0) ^ 2 + 10 * (a 0)) * (a 46)))) + ((((16 * (a 0)
      ^ 3 - 32 * (a 0) ^ 2 + 16 * (a 0)) * (a 48)) + ((24 * (a 0) ^ 3 - 48 * (a 0) ^ 2 + 24 * (a
      0)) * (a 49))) + (((24 * (a 0) ^ 3 - 48 * (a 0) ^ 2 + 24 * (a 0)) * (a 50)) + ((16 * (a 0) ^
      3 - 32 * (a 0) ^ 2 + 16 * (a 0)) * (a 51))))) + (((((-16 * (a 0) ^ 2) * (a 53)) + ((-40 * (a
      0) ^ 2) * (a 54))) + (((12 * (a 0) ^ 2) * (a 55)) + ((-48 * (a 0) ^ 2) * (a 56)))) + ((((-40
      * (a 0) ^ 2) * (a 57)) + ((36 * (a 0) ^ 2) * (a 58))) + (((8 * (a 0) ^ 2) * (a 60)) + ((-19 /
      24 * (a 0) ^ 7 - 19 / 3 * (a 0) ^ 6 - 58 / 3 * (a 0) ^ 5 - 82 / 3 * (a 0) ^ 4 + 1 / 3 * (a 0)
      ^ 3 * π ^ 2 - 32 / 3 * (a 0) ^ 3 + 55 / 24 * (a 0) ^ 2 * π ^ 2 + (a 0) ^ 2 * zeta3 + 427 / 12
      * (a 0) ^ 2 + 7 / 6 * (a 0) * π ^ 2 + 2 * (a 0) * zeta3 - 63 * (a 0) + 31 / 24 * π ^ 2 + 3 *
      zeta3 + 31 / 4)))))))

private noncomputable def i5C2Q1 (a : Fin 63 → ℝ) : ℝ :=
    (((((4 * (a 0) ^ 3 + 4 * (a 0) ^ 2) * (a 1)) + (((-76 / 3 * (a 0) ^ 8) * (a 2) ^ 3) + ((-38 *
      (a 0) ^ 7 - 76 * (a 0) ^ 6 - 4 * (a 0) ^ 5) * (a 2) ^ 2))) + ((((-19 * (a 0) ^ 6 - 76 * (a 0)
      ^ 5 - 80 * (a 0) ^ 4 - 52 * (a 0) ^ 3 + 2 / 3 * (a 0) ^ 2 * π ^ 2 + 64 * (a 0) ^ 2 + 2 / 3 *
      (a 0) * π ^ 2 + 4 * (a 0)) * (a 2)) + ((-2 * (a 0) ^ 3 + 2 * (a 0)) * (a 3))) + (((2 * (a 0)
      ^ 3 - 8 * (a 0) ^ 2 - 10 * (a 0)) * (a 4)) + ((3 * (a 0) ^ 3 + 16 * (a 0) ^ 2 + 5 * (a 0)) *
      (a 5))))) + ((((8 * (a 0) ^ 3 - 2 / 3 * (a 0) ^ 2 * π ^ 2 - 8 * (a 0) ^ 2 + 28 * (a 0)) * (a
      6)) + (((2 * (a 0) ^ 3 + 8 * (a 0) ^ 2 - 10 * (a 0)) * (a 7)) + ((-32 * (a 0) ^ 3 + 36 * (a
      0) ^ 2 - 4 * (a 0)) * (a 8)))) + ((((4 * (a 0) ^ 3 - 4 * (a 0)) * (a 11)) + ((2 * (a 0) ^ 3 +
      2 * (a 0)) * (a 14))) + (((2 * (a 0) ^ 3 - 14 * (a 0)) * (a 15)) + ((5 * (a 0) ^ 3 - 14 * (a
      0) ^ 2 + 13 * (a 0)) * (a 16)))))) + (((((-4 * (a 0) ^ 3 - 30 * (a 0) ^ 2 - 8 * (a 0)) * (a
      17)) + (((2 * (a 0) ^ 3 - 14 * (a 0)) * (a 18)) + ((8 * (a 0) ^ 3 - 8 * (a 0) ^ 2 + 28 * (a
      0)) * (a 19)))) + ((((10 * (a 0) ^ 3 - 28 * (a 0) ^ 2 + 18 * (a 0)) * (a 22)) + ((-8 * (a 0)
      ^ 2 + 8 * (a 0)) * (a 23))) + (((-16 * (a 0) ^ 3 + 32 * (a 0) ^ 2 - 16 * (a 0)) * (a 25)) +
      ((8 * (a 0) ^ 2) * (a 29))))) + (((((24 * (a 0) ^ 2) * (a 33)) + ((-12 * (a 0) ^ 2) * (a
      34))) + (((48 * (a 0) ^ 2) * (a 35)) + ((24 * (a 0) ^ 2) * (a 36)))) + ((((-36 * (a 0) ^ 2) *
      (a 37)) + ((-8 * (a 0) ^ 2) * (a 40))) + (((-8 * (a 0) ^ 2) * (a 41)) + ((-19 / 6 * (a 0) ^ 5
      - 19 * (a 0) ^ 4 - 39 * (a 0) ^ 3 - 1385 / 24 * (a 0) ^ 2 + 1 / 6 * (a 0) * π ^ 2 - 35 / 4 *
      (a 0) + 1 / 3 * π ^ 2 + 269 / 8))))))

private noncomputable def i5C2Q2 (a : Fin 63 → ℝ) : ℝ :=
    ((((-3 / 2 * (a 0) ^ 3 - 4 * (a 0) ^ 2 - 5 / 2 * (a 0)) * (a 1)) + (((-19 * (a 0) ^ 5) * (a 2)
      ^ 2) + ((-19 * (a 0) ^ 4 - 41 * (a 0) ^ 3 + 9 * (a 0) ^ 2 - 8 * (a 0)) * (a 2)))) + ((((-2 *
      (a 0) ^ 3 + 2 * (a 0)) * (a 4)) + ((-1 / 2 * (a 0) ^ 3 - 2 * (a 0) ^ 2 - 5 / 2 * (a 0)) * (a
      5))) + (((-(a 0) ^ 3 + 7 * (a 0) ^ 2 + 9 * (a 0)) * (a 6)) + ((-2 * (a 0) ^ 3 + 2 * (a 0)) *
      (a 7))))) + ((((-2 * (a 0) ^ 3 + 12 * (a 0) ^ 2 - 10 * (a 0)) * (a 8)) + (((-4 * (a 0) ^ 2) *
      (a 15)) + ((2 * (a 0) ^ 2) * (a 16)))) + ((((-22 * (a 0) ^ 2) * (a 17)) + ((-4 * (a 0) ^ 2) *
      (a 18))) + (((8 * (a 0) ^ 2) * (a 19)) + ((-19 / 4 * (a 0) ^ 3 - 183 / 8 * (a 0) ^ 2 - 53 / 4
      * (a 0) - 135 / 8)))))

private noncomputable def i5C2Q3 (a : Fin 63 → ℝ) : ℝ :=
    ((5 / 6 * (a 0) ^ 3 - 4 * (a 0) ^ 2 - 19 / 6 * (a 0)) * (a 2)) + (((4 * (a 0) ^ 2) * (a 6)) +
      ((5 / 12 * (a 0) ^ 2 - 1 / 6 * (a 0) - 3 / 4)))

private noncomputable def i5C2QArgs (x : ℝ) : Fin 63 → ℝ :=
  ![x, i13Rho [negOne] x, i13Rho [one] x, i13Rho [negOne, negOne] x, i13Rho [negOne, one] x, i13Rho
    [zero, negOne] x, i13Rho [zero, one] x, i13Rho [one, negOne] x, i13Rho [one, one] x, i13Rho
    [negOne, negOne, one] x, i13Rho [negOne, zero, negOne] x, i13Rho [negOne, zero, one] x, i13Rho
    [negOne, one, negOne] x, i13Rho [negOne, one, one] x, i13Rho [zero, negOne, negOne] x, i13Rho
    [zero, negOne, one] x, i13Rho [zero, zero, negOne] x, i13Rho [zero, zero, one] x, i13Rho [zero,
    one, negOne] x, i13Rho [zero, one, one] x, i13Rho [one, negOne, negOne] x, i13Rho [one, negOne,
    one] x, i13Rho [one, zero, negOne] x, i13Rho [one, zero, one] x, i13Rho [one, one, negOne] x,
    i13Rho [one, one, one] x, i13Rho [negOne, zero, zero, one] x, i13Rho [zero, negOne, negOne,
    one] x, i13Rho [zero, negOne, zero, negOne] x, i13Rho [zero, negOne, zero, one] x, i13Rho
    [zero, negOne, one, negOne] x, i13Rho [zero, negOne, one, one] x, i13Rho [zero, zero, negOne,
    negOne] x, i13Rho [zero, zero, negOne, one] x, i13Rho [zero, zero, zero, negOne] x, i13Rho
    [zero, zero, zero, one] x, i13Rho [zero, zero, one, negOne] x, i13Rho [zero, zero, one, one] x,
    i13Rho [zero, one, negOne, negOne] x, i13Rho [zero, one, negOne, one] x, i13Rho [zero, one,
    zero, negOne] x, i13Rho [zero, one, zero, one] x, i13Rho [zero, one, one, negOne] x, i13Rho
    [zero, one, one, one] x, i13Rho [one, zero, negOne, negOne] x, i13Rho [one, zero, negOne, one]
    x, i13Rho [one, zero, zero, negOne] x, i13Rho [one, zero, zero, one] x, i13Rho [one, zero, one,
    negOne] x, i13Rho [one, zero, one, one] x, i13Rho [one, one, zero, negOne] x, i13Rho [one, one,
    zero, one] x, i13Rho [zero, negOne, zero, zero, one] x, i13Rho [zero, zero, negOne, zero, one]
    x, i13Rho [zero, zero, zero, negOne, one] x, i13Rho [zero, zero, zero, zero, negOne] x, i13Rho
    [zero, zero, zero, zero, one] x, i13Rho [zero, zero, zero, one, negOne] x, i13Rho [zero, zero,
    zero, one, one] x, i13Rho [zero, zero, one, zero, negOne] x, i13Rho [zero, zero, one, zero,
    one] x, i13Rho [zero, one, zero, zero, negOne] x, i13Rho [zero, one, zero, zero, one] x]


private theorem i5C2QArgs_bdd {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) :
    ‖i5C2QArgs x‖ ≤ 2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  fin_cases i
  · show ‖x‖ ≤ 2
    rw [Real.norm_eq_abs, abs_of_pos hx.1]
    linarith [hx.2]
  · show ‖i13Rho [negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [negOne, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [negOne, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [one, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [one, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [negOne, negOne, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [negOne, zero, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [negOne, zero, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [negOne, one, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [negOne, one, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, negOne, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, negOne, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, zero, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, zero, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, one, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, one, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [one, negOne, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [one, negOne, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [one, zero, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [one, zero, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [one, one, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [one, one, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [negOne, zero, zero, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, negOne, negOne, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, negOne, zero, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, negOne, zero, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, negOne, one, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, negOne, one, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, zero, negOne, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, zero, negOne, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, zero, zero, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, zero, zero, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, zero, one, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, zero, one, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, one, negOne, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, one, negOne, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, one, zero, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, one, zero, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, one, one, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, one, one, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [one, zero, negOne, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [one, zero, negOne, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [one, zero, zero, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [one, zero, zero, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [one, zero, one, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [one, zero, one, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [one, one, zero, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [one, one, zero, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, negOne, zero, zero, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, zero, negOne, zero, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, zero, zero, negOne, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, zero, zero, zero, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, zero, zero, zero, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, zero, zero, one, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, zero, zero, one, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, zero, one, zero, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, zero, one, zero, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, one, zero, zero, negOne] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx
  · show ‖i13Rho [zero, one, zero, zero, one] x‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact abs_i13Rho_le (by decide) (by decide) hx

private theorem i5C2Q0_bdd : ∃ M, ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
    |i5C2Q0 (i5C2QArgs x)| ≤ M := by
  obtain ⟨M, hM⟩ := i13_bdd_of_continuous (F := i5C2Q0) (by unfold i5C2Q0; fun_prop)
  exact ⟨M, fun _ hx => hM _ (i5C2QArgs_bdd hx)⟩

private theorem i5C2Q1_bdd : ∃ M, ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
    |i5C2Q1 (i5C2QArgs x)| ≤ M := by
  obtain ⟨M, hM⟩ := i13_bdd_of_continuous (F := i5C2Q1) (by unfold i5C2Q1; fun_prop)
  exact ⟨M, fun _ hx => hM _ (i5C2QArgs_bdd hx)⟩

private theorem i5C2Q2_bdd : ∃ M, ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
    |i5C2Q2 (i5C2QArgs x)| ≤ M := by
  obtain ⟨M, hM⟩ := i13_bdd_of_continuous (F := i5C2Q2) (by unfold i5C2Q2; fun_prop)
  exact ⟨M, fun _ hx => hM _ (i5C2QArgs_bdd hx)⟩

private theorem i5C2Q3_bdd : ∃ M, ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
    |i5C2Q3 (i5C2QArgs x)| ≤ M := by
  obtain ⟨M, hM⟩ := i13_bdd_of_continuous (F := i5C2Q3) (by unfold i5C2Q3; fun_prop)
  exact ⟨M, fun _ hx => hM _ (i5C2QArgs_bdd hx)⟩
private theorem i5C2_rho_m0m {x : ℝ} (hx : x ≠ 0) :
    hpl [negOne, zero, negOne] x = (0) * x + (1/2) * x ^ 2 + i13Rho [negOne, zero, negOne] x * x ^
      3 := by
  have h1 : coef [negOne, zero, negOne] 1 = 0 := by norm_num [coef, twistSum, Letter.toReal]
  have h2 : coef [negOne, zero, negOne] 2 = 1/2 := by norm_num [coef, twistSum, Letter.toReal]
  unfold i13Rho
  rw [h1, h2]
  field_simp
  ring

private theorem i5C2_rho_m001 {x : ℝ} (hx : x ≠ 0) :
    hpl [negOne, zero, zero, one] x = (0) * x + (1/2) * x ^ 2 + i13Rho [negOne, zero, zero, one] x
      * x ^ 3 := by
  have h1 : coef [negOne, zero, zero, one] 1 = 0 := by norm_num [coef, twistSum, Letter.toReal]
  have h2 : coef [negOne, zero, zero, one] 2 = 1/2 := by norm_num [coef, twistSum, Letter.toReal]
  unfold i13Rho
  rw [h1, h2]
  field_simp
  ring

private theorem i5C2_rho_0m0m {x : ℝ} (hx : x ≠ 0) :
    hpl [zero, negOne, zero, negOne] x = (0) * x + (1/4) * x ^ 2 + i13Rho [zero, negOne, zero,
      negOne] x * x ^ 3 := by
  have h1 : coef [zero, negOne, zero, negOne] 1 = 0 := by norm_num [coef, twistSum, Letter.toReal]
  have h2 : coef [zero, negOne, zero, negOne] 2 = 1/4 := by norm_num [coef, twistSum, Letter.toReal]
  unfold i13Rho
  rw [h1, h2]
  field_simp
  ring

private theorem i5C2_rho_1001 {x : ℝ} (hx : x ≠ 0) :
    hpl [one, zero, zero, one] x = (0) * x + (1/2) * x ^ 2 + i13Rho [one, zero, zero, one] x * x ^
      3 := by
  have h1 : coef [one, zero, zero, one] 1 = 0 := by norm_num [coef, twistSum, Letter.toReal]
  have h2 : coef [one, zero, zero, one] 2 = 1/2 := by norm_num [coef, twistSum, Letter.toReal]
  unfold i13Rho
  rw [h1, h2]
  field_simp
  ring

private theorem i5C2_rho_0m001 {x : ℝ} (hx : x ≠ 0) :
    hpl [zero, negOne, zero, zero, one] x = (0) * x + (1/4) * x ^ 2 + i13Rho [zero, negOne, zero,
      zero, one] x * x ^ 3 := by
  have h1 : coef [zero, negOne, zero, zero, one] 1 = 0 := by
    norm_num [coef, twistSum, Letter.toReal]
  have h2 : coef [zero, negOne, zero, zero, one] 2 = 1 / 4 := by
    norm_num [coef, twistSum, Letter.toReal]
  unfold i13Rho
  rw [h1, h2]
  field_simp
  ring

private theorem i5C2_rho_0100m {x : ℝ} (hx : x ≠ 0) :
    hpl [zero, one, zero, zero, negOne] x = (0) * x + (1/4) * x ^ 2 + i13Rho [zero, one, zero,
      zero, negOne] x * x ^ 3 := by
  have h1 : coef [zero, one, zero, zero, negOne] 1 = 0 := by
    norm_num [coef, twistSum, Letter.toReal]
  have h2 : coef [zero, one, zero, zero, negOne] 2 = 1 / 4 := by
    norm_num [coef, twistSum, Letter.toReal]
  unfold i13Rho
  rw [h1, h2]
  field_simp
  ring

private theorem i5C2_rho_01001 {x : ℝ} (hx : x ≠ 0) :
    hpl [zero, one, zero, zero, one] x = (0) * x + (1/4) * x ^ 2 + i13Rho [zero, one, zero, zero,
      one] x * x ^ 3 := by
  have h1 : coef [zero, one, zero, zero, one] 1 = 0 := by norm_num [coef, twistSum, Letter.toReal]
  have h2 : coef [zero, one, zero, zero, one] 2 = 1/4 := by norm_num [coef, twistSum, Letter.toReal]
  unfold i13Rho
  rw [h1, h2]
  field_simp
  ring


private theorem i5D2_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i5D2 x = 143 + π ^ 2 / 6 + 2 * zeta3 +
      x * (i5C2Q0 (i5C2QArgs x) + log x * i5C2Q1 (i5C2QArgs x) +
        log x ^ 2 * i5C2Q2 (i5C2QArgs x) + log x ^ 3 * i5C2Q3 (i5C2QArgs x)) := by
  have h0 : x ≠ 0 := hx.1.ne'
  apply mul_left_cancel₀ h0
  unfold i5D2 i5Phi2
  rw [mul_sub, mul_add, mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ h0]
  unfold i5Phi2N0 i5Phi2N1 i5Phi2N2
  simp only [i5c2tz_0m100 hx, i5c2tz_00m00 hx, i5c2tz_00m10 hx, i5c2tz_00010 hx,
    i5c2tz_001m0 hx, i5c2tz_00100 hx, i5c2tz_00110 hx, i5c2tz_01m00 hx,
    i5c2tz_010m0 hx, i5c2tz_01000 hx, i5c2tz_01010 hx, i5c2tz_01100 hx, i5c2tz_m100
    hx, i5c2tz_0mm0 hx, i5c2tz_0m00 hx, i5c2tz_0m10 hx, i5c2tz_00m0 hx, i5c2tz_0010 hx, i5c2tz_01m0
    hx, i5c2tz_0100 hx, i5c2tz_0110 hx, i5c2tz_1m00 hx, i5c2tz_10m0 hx, i5c2tz_1000 hx, i5c2tz_1010
    hx, i5c2tz_1100 hx, i5c2tz_1110 hx, i5c2tz_mm0 hx, i5c2tz_m00 hx, i5c2tz_m10 hx, i5c2tz_0m0 hx,
    i5c2tz_010 hx, i5c2tz_1m0 hx, i5c2tz_100 hx, i5c2tz_110 hx, i5c2tz_m0 hx, i5c2tz_10 hx]
  simp only [hpl_zero, i13hw_00, i13hw_000, i13hw_0000, i13_log_one_sub_eq hx]
  simp only [i13hpl_rho_m h0, i13hpl_rho_1 h0, i5c2rho_mm h0, i13hpl_rho_m1 h0, i13hpl_rho_0m h0,
    i13hpl_rho_01 h0, i5c2rho_1m h0, i5c2rho_11 h0, i5c2rho_mm1 h0, i5C2_rho_m0m h0, i5c2rho_m01
    h0, i5c2rho_m1m h0, i5c2rho_m11 h0, i13hpl_rho_0mm h0, i13hpl_rho_0m1 h0, i13hpl_rho_00m h0,
    i13hpl_rho_001 h0, i13hpl_rho_01m h0, i13hpl_rho_011 h0, i5c2rho_1mm h0, i5c2rho_1m1 h0,
    i5c2rho_10m h0, i5c2rho_101 h0, i5c2rho_11m h0, i5c2rho_111 h0, i5C2_rho_m001 h0,
    i13hpl_rho_0mm1 h0, i5C2_rho_0m0m h0, i13hpl_rho_0m01 h0, i13hpl_rho_0m1m h0, i13hpl_rho_0m11
    h0, i13hpl_rho_00mm h0, i13hpl_rho_00m1 h0, i13hpl_rho_000m h0, i13hpl_rho_0001 h0,
    i13hpl_rho_001m h0, i13hpl_rho_0011 h0, i13hpl_rho_01mm h0, i13hpl_rho_01m1 h0, i5c2rho_010m
    h0, i5c2rho_0101 h0, i13hpl_rho_011m h0, i13hpl_rho_0111 h0, i5c2rho_10mm h0, i5c2rho_10m1 h0,
    i5c2rho_100m h0, i5C2_rho_1001 h0, i5c2rho_101m h0, i5c2rho_1011 h0, i5c2rho_110m h0,
    i5c2rho_1101 h0, i5C2_rho_0m001 h0, i13hpl_rho_00m01 h0, i13hpl_rho_000m1 h0, i13hpl_rho_0000m
    h0, i13hpl_rho_00001 h0, i13hpl_rho_0001m h0, i13hpl_rho_00011 h0, i13hpl_rho_0010m h0,
    i5c2rho_00101 h0, i5C2_rho_0100m h0, i5C2_rho_01001 h0]

  unfold i5C2Q0 i5C2Q1 i5C2Q2 i5C2Q3
  have hQ0 : i5C2QArgs x 0 = x := rfl
  have hQ1 : i5C2QArgs x 1 = i13Rho [negOne] x := rfl
  have hQ2 : i5C2QArgs x 2 = i13Rho [one] x := rfl
  have hQ3 : i5C2QArgs x 3 = i13Rho [negOne, negOne] x := rfl
  have hQ4 : i5C2QArgs x 4 = i13Rho [negOne, one] x := rfl
  have hQ5 : i5C2QArgs x 5 = i13Rho [zero, negOne] x := rfl
  have hQ6 : i5C2QArgs x 6 = i13Rho [zero, one] x := rfl
  have hQ7 : i5C2QArgs x 7 = i13Rho [one, negOne] x := rfl
  have hQ8 : i5C2QArgs x 8 = i13Rho [one, one] x := rfl
  have hQ9 : i5C2QArgs x 9 = i13Rho [negOne, negOne, one] x := rfl
  have hQ11 : i5C2QArgs x 11 = i13Rho [negOne, zero, one] x := rfl
  have hQ12 : i5C2QArgs x 12 = i13Rho [negOne, one, negOne] x := rfl
  have hQ13 : i5C2QArgs x 13 = i13Rho [negOne, one, one] x := rfl
  have hQ14 : i5C2QArgs x 14 = i13Rho [zero, negOne, negOne] x := rfl
  have hQ15 : i5C2QArgs x 15 = i13Rho [zero, negOne, one] x := rfl
  have hQ16 : i5C2QArgs x 16 = i13Rho [zero, zero, negOne] x := rfl
  have hQ17 : i5C2QArgs x 17 = i13Rho [zero, zero, one] x := rfl
  have hQ18 : i5C2QArgs x 18 = i13Rho [zero, one, negOne] x := rfl
  have hQ19 : i5C2QArgs x 19 = i13Rho [zero, one, one] x := rfl
  have hQ20 : i5C2QArgs x 20 = i13Rho [one, negOne, negOne] x := rfl
  have hQ21 : i5C2QArgs x 21 = i13Rho [one, negOne, one] x := rfl
  have hQ22 : i5C2QArgs x 22 = i13Rho [one, zero, negOne] x := rfl
  have hQ23 : i5C2QArgs x 23 = i13Rho [one, zero, one] x := rfl
  have hQ24 : i5C2QArgs x 24 = i13Rho [one, one, negOne] x := rfl
  have hQ25 : i5C2QArgs x 25 = i13Rho [one, one, one] x := rfl
  have hQ27 : i5C2QArgs x 27 = i13Rho [zero, negOne, negOne, one] x := rfl
  have hQ29 : i5C2QArgs x 29 = i13Rho [zero, negOne, zero, one] x := rfl
  have hQ30 : i5C2QArgs x 30 = i13Rho [zero, negOne, one, negOne] x := rfl
  have hQ31 : i5C2QArgs x 31 = i13Rho [zero, negOne, one, one] x := rfl
  have hQ32 : i5C2QArgs x 32 = i13Rho [zero, zero, negOne, negOne] x := rfl
  have hQ33 : i5C2QArgs x 33 = i13Rho [zero, zero, negOne, one] x := rfl
  have hQ34 : i5C2QArgs x 34 = i13Rho [zero, zero, zero, negOne] x := rfl
  have hQ35 : i5C2QArgs x 35 = i13Rho [zero, zero, zero, one] x := rfl
  have hQ36 : i5C2QArgs x 36 = i13Rho [zero, zero, one, negOne] x := rfl
  have hQ37 : i5C2QArgs x 37 = i13Rho [zero, zero, one, one] x := rfl
  have hQ38 : i5C2QArgs x 38 = i13Rho [zero, one, negOne, negOne] x := rfl
  have hQ39 : i5C2QArgs x 39 = i13Rho [zero, one, negOne, one] x := rfl
  have hQ40 : i5C2QArgs x 40 = i13Rho [zero, one, zero, negOne] x := rfl
  have hQ41 : i5C2QArgs x 41 = i13Rho [zero, one, zero, one] x := rfl
  have hQ42 : i5C2QArgs x 42 = i13Rho [zero, one, one, negOne] x := rfl
  have hQ43 : i5C2QArgs x 43 = i13Rho [zero, one, one, one] x := rfl
  have hQ44 : i5C2QArgs x 44 = i13Rho [one, zero, negOne, negOne] x := rfl
  have hQ45 : i5C2QArgs x 45 = i13Rho [one, zero, negOne, one] x := rfl
  have hQ46 : i5C2QArgs x 46 = i13Rho [one, zero, zero, negOne] x := rfl
  have hQ48 : i5C2QArgs x 48 = i13Rho [one, zero, one, negOne] x := rfl
  have hQ49 : i5C2QArgs x 49 = i13Rho [one, zero, one, one] x := rfl
  have hQ50 : i5C2QArgs x 50 = i13Rho [one, one, zero, negOne] x := rfl
  have hQ51 : i5C2QArgs x 51 = i13Rho [one, one, zero, one] x := rfl
  have hQ53 : i5C2QArgs x 53 = i13Rho [zero, zero, negOne, zero, one] x := rfl
  have hQ54 : i5C2QArgs x 54 = i13Rho [zero, zero, zero, negOne, one] x := rfl
  have hQ55 : i5C2QArgs x 55 = i13Rho [zero, zero, zero, zero, negOne] x := rfl
  have hQ56 : i5C2QArgs x 56 = i13Rho [zero, zero, zero, zero, one] x := rfl
  have hQ57 : i5C2QArgs x 57 = i13Rho [zero, zero, zero, one, negOne] x := rfl
  have hQ58 : i5C2QArgs x 58 = i13Rho [zero, zero, zero, one, one] x := rfl
  have hQ60 : i5C2QArgs x 60 = i13Rho [zero, zero, one, zero, one] x := rfl
  simp only [hQ0, hQ1, hQ2, hQ3, hQ4, hQ5, hQ6, hQ7, hQ8, hQ9, hQ11, hQ12, hQ13, hQ14, hQ15, hQ16,
    hQ17, hQ18, hQ19, hQ20, hQ21, hQ22, hQ23, hQ24, hQ25, hQ27, hQ29, hQ30, hQ31, hQ32, hQ33, hQ34,
    hQ35, hQ36, hQ37, hQ38, hQ39, hQ40, hQ41, hQ42, hQ43, hQ44, hQ45, hQ46, hQ48, hQ49, hQ50, hQ51,
    hQ53, hQ54, hQ55, hQ56, hQ57, hQ58, hQ60]
  ring

private theorem i5C2_tendsto_D2 :
    Tendsto i5D2 (𝓝[>] 0) (𝓝 (143 + π ^ 2 / 6 + 2 * zeta3)) := by
  have h := ((((i13_tendsto_mul_log_pow_mul (j := 0) i5C2Q0_bdd).add
    (i13_tendsto_mul_log_pow_mul (j := 1) i5C2Q1_bdd)).add
    (i13_tendsto_mul_log_pow_mul (j := 2) i5C2Q2_bdd)).add
    (i13_tendsto_mul_log_pow_mul (j := 3) i5C2Q3_bdd)).const_add (143 + π ^ 2 / 6 + 2 * zeta3)
  simp only [add_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
  rw [i5D2_eq hx]
  ring

/-- The subtracted primitive tends to a finite limit as the radial variable tends to infinity. -/
theorem tendsto_i5Phi2Xi_sub_prim2 :
    Tendsto (fun t => i5Phi2 (i13Xi t) - i5Prim2 t) atTop
      (𝓝 (143 + π ^ 2 / 6 + 2 * zeta3)) := by
  refine (i5C2_tendsto_D2.comp tendsto_i13Xi_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply, i5D2, i5Prim2, i8_log_eq ht]

end QED.ThreeLoopD
