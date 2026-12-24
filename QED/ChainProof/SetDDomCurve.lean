/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomChain
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The reduced quadratic form of the set (d) family

After the integration of the closed loop, the Schwinger parameters enter through its total
parameter `σ`, the coefficients `B₅, B₇, B₈`, the five coordinates `domQuad` of a two-loop
quadratic form and the exponent `domConst`. Their derivatives along the coordinate axes are the
multipliers and slopes of `QED/ChainProof/SetDDomOperator.lean`.
-/

public section

open MvPolynomial

namespace QED.ChainProof.SetDModel

/-- The total parameter of the closed loop. -/
@[expose] def domSigma (z : Fin 9 → ℝ) : ℝ := z 5 + z 6 + z 7 + z 8

/-- The real coordinates of the two-loop quadratic form. -/
@[expose] noncomputable def domQuad (z : Fin 9 → ℝ) : Fin 5 → ℝ :=
  ![z 0 + z 3 + z 6 + z 7 + z 2 + z 4 - (z 6 + z 7) * (z 6 + z 7) / domSigma z,
    z 1 + z 2 + z 4 + z 7 - z 7 * z 7 / domSigma z,
    2 * (z 2 + z 4 + z 7) - 2 * ((z 6 + z 7) * z 7 / domSigma z),
    -2 * (z 3 + z 4) - 2 * (z 8 * (z 6 + z 7) / domSigma z),
    -2 * z 4 - 2 * (z 8 * z 7 / domSigma z)]

/-- The exponent left by the external momentum in the closed loop. -/
@[expose] noncomputable def domConst (z : Fin 9 → ℝ) : ℝ :=
  z 5 + z 6 + z 7 - z 8 + z 8 * z 8 / domSigma z

/-- The coefficients `u, B₅, B₇, B₈`. -/
@[expose] noncomputable def domCoord (z : Fin 9 → ℝ) : Fin 4 → ℝ :=
  ![1 / domSigma z, z 5 / domSigma z, z 7 / domSigma z, z 8 / domSigma z]

/-- The coordinate direction `i`. -/
private def dir (i j : Fin 9) : ℝ := if j = i then 1 else 0

/-- The derivative of `σ`. -/
@[expose] def domSigmaSlope (i : Fin 9) : ℝ := if 5 ≤ i then 1 else 0

/-- The velocity of the quadratic form along the line `i`, in the coefficients `c`. -/
@[expose] noncomputable def domVelocity (i : Fin 9) (b₅ b₇ b₈ : ℝ) : Fin 5 → ℝ :=
  ![![1, 0, 1, 1, 1, (b₅ + b₈ - 1) ^ 2, (b₅ + b₈) ^ 2, (b₅ + b₈) ^ 2, (b₅ + b₈ - 1) ^ 2] i,
    ![0, 1, 1, 0, 1, b₇ ^ 2, b₇ ^ 2, (1 - b₇) ^ 2, b₇ ^ 2] i,
    ![0, 0, 2, 0, 2, -2 * (b₅ + b₈ - 1) * b₇, -2 * (b₅ + b₈) * b₇, 2 * (b₅ + b₈) * (1 - b₇),
      -2 * (b₅ + b₈ - 1) * b₇] i,
    ![0, 0, 0, -2, -2, -2 * (b₅ + b₈ - 1) * b₈, -2 * (b₅ + b₈) * b₈, -2 * (b₅ + b₈) * b₈,
      2 * (b₅ + b₈ - 1) * (1 - b₈)] i,
    ![0, 0, 0, 0, -2, 2 * b₇ * b₈, 2 * b₇ * b₈, -2 * (1 - b₇) * b₈, -2 * b₇ * (1 - b₈)] i]

/-- The velocity of the exponent `domConst`. -/
@[expose] noncomputable def domConstSlope (i : Fin 9) (b₈ : ℝ) : ℝ :=
  ![0, 0, 0, 0, 0, 1 - b₈ ^ 2, 1 - b₈ ^ 2, 1 - b₈ ^ 2, -(1 - b₈) ^ 2] i

/-- The slopes of `u, B₅, B₇, B₈`, with the sign of the negative derivative. -/
@[expose] noncomputable def domCoordSlope (i : Fin 9) (u b₅ b₇ b₈ : ℝ) : Fin 4 → ℝ :=
  ![domSigmaSlope i * u ^ 2, u * (domSigmaSlope i * b₅ - if i = 5 then 1 else 0),
    u * (domSigmaSlope i * b₇ - if i = 7 then 1 else 0),
    u * (domSigmaSlope i * b₈ - if i = 8 then 1 else 0)]

private theorem deriv_coord (z : Fin 9 → ℝ) (i j : Fin 9) :
    HasDerivAt (fun t => Function.update z i t j) (dir i j) (z i) := by
  by_cases h : j = i
  · subst h
    have h : (fun t => Function.update z j t j) = id := funext fun t => Function.update_self ..
    rw [h, dir, ite_eq_left rfl]
    exact hasDerivAt_id (z j)
  · simpa [dir, h] using hasDerivAt_const (z i) (z j)

theorem domSigma_hasDerivAt (z : Fin 9 → ℝ) (i : Fin 9) :
    HasDerivAt (fun t => domSigma (Function.update z i t)) (domSigmaSlope i) (z i) := by
  have h := (((deriv_coord z i 5).add (deriv_coord z i 6)).add (deriv_coord z i 7)).add
    (deriv_coord z i 8)
  refine h.congr_deriv ?_
  fin_cases i <;> simp [dir, domSigmaSlope]

private theorem deriv_ratio {a b : ℝ → ℝ} {a' b' : ℝ} (z : Fin 9 → ℝ) (i : Fin 9)
    (hσ : domSigma z ≠ 0) (ha : HasDerivAt a a' (z i)) (hb : HasDerivAt b b' (z i)) :
    HasDerivAt (fun t => a t * b t / domSigma (Function.update z i t))
      (a' * (b (z i) / domSigma z) + b' * (a (z i) / domSigma z) -
        (a (z i) / domSigma z) * (b (z i) / domSigma z) * domSigmaSlope i) (z i) := by
  have h0 : domSigma (Function.update z i (z i)) = domSigma z := by rw [Function.update_eq_self]
  have h := (ha.mul hb).div (domSigma_hasDerivAt z i) (by rw [h0]; exact hσ)
  refine h.congr_deriv ?_
  rw [h0]
  simp only [Pi.mul_apply]
  field_simp

private theorem sum_ratio (z : Fin 9 → ℝ) (hσ : domSigma z ≠ 0) :
    (z 6 + z 7) / domSigma z = 1 - z 5 / domSigma z - z 8 / domSigma z := by
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, ← add_div, ← add_div, div_eq_one_iff_eq hσ, domSigma]
  ring

/-- The quadratic form has the stated velocity along each axis. -/
theorem domQuad_hasDerivAt (z : Fin 9 → ℝ) (hσ : domSigma z ≠ 0) (i : Fin 9) (h : Fin 5) :
    HasDerivAt (fun t => domQuad (Function.update z i t) h)
      (domVelocity i (domCoord z 1) (domCoord z 2) (domCoord z 3) h) (z i) := by
  have d := deriv_coord z i
  have he (j : Fin 9) : Function.update z i (z i) j = z j := by rw [Function.update_eq_self]
  have hr := sum_ratio z hσ
  have e67 := (d 6).add (d 7)
  have r66 := deriv_ratio z i hσ e67 e67
  have r77 := deriv_ratio z i hσ (d 7) (d 7)
  have r67 := deriv_ratio z i hσ e67 (d 7)
  have r86 := deriv_ratio z i hσ (d 8) e67
  have r87 := deriv_ratio z i hσ (d 8) (d 7)
  simp only [Pi.add_apply, he, hr] at r66 r77 r67 r86 r87
  fin_cases h
  · refine ((((((d 0).add (d 3)).add (d 6)).add (d 7)).add (d 2)).add (d 4)).sub r66
      |>.congr_deriv ?_
    fin_cases i <;> simp [dir, domSigmaSlope, domVelocity, domCoord] <;> ring
  · refine (((d 1).add (d 2)).add (d 4)).add (d 7) |>.sub r77 |>.congr_deriv ?_
    fin_cases i <;> simp [dir, domSigmaSlope, domVelocity, domCoord] <;> ring
  · refine (((d 2).add (d 4)).add (d 7)).const_mul 2 |>.sub (r67.const_mul 2) |>.congr_deriv ?_
    fin_cases i <;> simp [dir, domSigmaSlope, domVelocity, domCoord] <;> ring
  · refine ((d 3).add (d 4)).const_mul (-2) |>.sub (r86.const_mul 2) |>.congr_deriv ?_
    fin_cases i <;> simp [dir, domSigmaSlope, domVelocity, domCoord] <;> ring
  · refine (d 4).const_mul (-2) |>.sub (r87.const_mul 2) |>.congr_deriv ?_
    fin_cases i <;> simp [dir, domSigmaSlope, domVelocity, domCoord] <;> ring

theorem domConst_hasDerivAt (z : Fin 9 → ℝ) (hσ : domSigma z ≠ 0) (i : Fin 9) :
    HasDerivAt (fun t => domConst (Function.update z i t))
      (domConstSlope i (domCoord z 3)) (z i) := by
  have d := deriv_coord z i
  have he (j : Fin 9) : Function.update z i (z i) j = z j := by rw [Function.update_eq_self]
  have r := deriv_ratio z i hσ (d 8) (d 8)
  simp only [he] at r
  refine (((d 5).add (d 6)).add (d 7)).sub (d 8) |>.add r |>.congr_deriv ?_
  fin_cases i <;> simp [dir, domSigmaSlope, domConstSlope, domCoord] <;> ring

theorem domCoord_hasDerivAt (z : Fin 9 → ℝ) (hσ : domSigma z ≠ 0) (i : Fin 9) (h : Fin 4) :
    HasDerivAt (fun t => domCoord (Function.update z i t) h)
      (-domCoordSlope i (domCoord z 0) (domCoord z 1) (domCoord z 2) (domCoord z 3) h) (z i) := by
  have he : domSigma (Function.update z i (z i)) = domSigma z := by rw [Function.update_eq_self]
  have hs := domSigma_hasDerivAt z i
  have key {a : ℝ → ℝ} {a' : ℝ} (ha : HasDerivAt a a' (z i)) :
      HasDerivAt (fun t => a t / domSigma (Function.update z i t))
        (-(1 / domSigma z * (domSigmaSlope i * (a (z i) / domSigma z) - a'))) (z i) := by
    refine (ha.div hs (by rw [he]; exact hσ)).congr_deriv ?_
    rw [he]
    field_simp
    ring
  have hj (j : Fin 9) := key (deriv_coord z i j)
  simp only [Function.update_eq_self] at hj
  fin_cases h
  · refine (key (hasDerivAt_const (z i) (1 : ℝ))).congr_deriv ?_
    simp [domCoordSlope, domCoord]
    ring
  · refine (hj 5).congr_deriv ?_
    simp [domCoordSlope, domCoord, dir, eq_comm]
  · refine (hj 7).congr_deriv ?_
    simp [domCoordSlope, domCoord, dir, eq_comm]
  · refine (hj 8).congr_deriv ?_
    simp [domCoordSlope, domCoord, dir, eq_comm]

end QED.ChainProof.SetDModel
