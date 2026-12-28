/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussNumerator

/-!
# Numerators and the parameters of the lines

The quadratic form is a sum of squares `∑ i, x i (u i)²` over the lines. The numbers that a
numerator inserts are bounded by powers of the parameters `x i`:

* `loopPair_self_le_of_comb`: if the loop part of `w` is the combination `∑ i, c i • u i` of the
  lines, then `loopPair w w ≤ ∑ i, c i ^ 2 / x i`;
* `sqrt_loopPair_self_le_of_comb`: its square root is at most `∑ i, |c i| x i ^ (-1 / 2)`;
* `abs_centerVal_le_of_ext`: the value of `w` at the centre is at most a sum over the lines that
  carry the external momentum.
-/

@[expose] public section

open Matrix

namespace QED.DimReg

variable {L N : ℕ} {u : Fin N → Fin (L + 1) → ℝ} {x : Fin N → ℝ} {w : Fin (L + 1) → ℝ}

theorem isSymm_sum_vecMulVec (u : Fin N → Fin (L + 1) → ℝ) (x : Fin N → ℝ) :
    (∑ i, x i • vecMulVec (u i) (u i)).IsSymm := by
  ext a b
  simp only [transpose_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (u i b)]

/-- The form of the loop block as a sum of squares. -/
theorem dotProduct_loopBlock_sum (u : Fin N → Fin (L + 1) → ℝ) (x : Fin N → ℝ) (z : Fin L → ℝ) :
    z ⬝ᵥ loopBlock (∑ i, x i • vecMulVec (u i) (u i)) *ᵥ z =
      ∑ i, x i * (loopVec (u i) ⬝ᵥ z) ^ 2 := by
  have h1 : loopBlock (∑ i, x i • vecMulVec (u i) (u i)) =
      ∑ i, x i • vecMulVec (loopVec (u i)) (loopVec (u i)) := by
    ext a b
    simp [loopBlock, loopVec, Matrix.sum_apply, vecMulVec_apply]
  rw [h1, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, op_smul_eq_smul,
    dotProduct_smul, smul_eq_mul, dotProduct_comm z]
  ring

/-- **The pairing of a combination of lines with itself.** -/
theorem loopPair_self_le_of_comb (hx : ∀ i, 0 < x i)
    (h : (loopBlock (∑ i, x i • vecMulVec (u i) (u i))).det ≠ 0) {c : Fin N → ℝ}
    (hc : loopVec w = ∑ i, c i • loopVec (u i)) :
    loopPair (∑ i, x i • vecMulVec (u i) (u i)) w w ≤ ∑ i, c i ^ 2 / x i := by
  set Q := ∑ i, x i • vecMulVec (u i) (u i) with hQ
  let z := (loopBlock Q)⁻¹ *ᵥ loopVec w
  have h1 : loopPair Q w w = ∑ i, c i * (loopVec (u i) ⬝ᵥ z) := by
    change loopVec w ⬝ᵥ z = _
    rw [hc, sum_dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_dotProduct, smul_eq_mul]
  have h2 : loopPair Q w w = ∑ i, x i * (loopVec (u i) ⬝ᵥ z) ^ 2 := by
    rw [← dotProduct_loopBlock_sum, ← hQ, mulVec_mulVec, mul_nonsing_inv _ h.isUnit, one_mulVec,
      dotProduct_comm]
    rfl
  have h3 : 2 * loopPair Q w w ≤ ∑ i, c i ^ 2 / x i + loopPair Q w w := by
    nth_rewrite 1 [h1]
    rw [h2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h4 : c i ^ 2 / x i + x i * (loopVec (u i) ⬝ᵥ z) ^ 2 - 2 * (c i * (loopVec (u i) ⬝ᵥ z)) =
        (c i - x i * (loopVec (u i) ⬝ᵥ z)) ^ 2 / x i := by
      have := (hx i).ne'
      field_simp
      ring
    have h5 := div_nonneg (sq_nonneg (c i - x i * (loopVec (u i) ⬝ᵥ z))) (hx i).le
    linarith
  linarith

/-- **The square root of the pairing** as a sum of powers of single parameters. -/
theorem sqrt_loopPair_self_le_of_comb (hx : ∀ i, 0 < x i)
    (h : (loopBlock (∑ i, x i • vecMulVec (u i) (u i))).det ≠ 0) {c : Fin N → ℝ}
    (hc : loopVec w = ∑ i, c i • loopVec (u i)) :
    √(loopPair (∑ i, x i • vecMulVec (u i) (u i)) w w) ≤
      ∑ i, |c i| * x i ^ (-(1 / 2) : ℝ) := by
  have h0 (i : Fin N) (_ : i ∈ Finset.univ) : 0 ≤ |c i| * x i ^ (-(1 / 2) : ℝ) :=
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hx i).le _)
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg h0, (loopPair_self_le_of_comb hx h hc).trans ?_⟩
  have h1 : ∑ i, (|c i| * x i ^ (-(1 / 2) : ℝ)) ^ 2 ≤
      (∑ i, |c i| * x i ^ (-(1 / 2) : ℝ)) ^ 2 := by
    rw [sq (∑ i, _), Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum h0 hi) (h0 i hi)
  refine le_trans (le_of_eq ?_) h1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, sq_abs, ← Real.rpow_natCast (x i ^ _), ← Real.rpow_mul (hx i).le]
  norm_num [Real.rpow_neg_one, div_eq_mul_inv]

/-- **The value at the centre** of a form without external momentum is at most a sum over the lines
that carry the external momentum. -/
theorem abs_centerVal_le_of_ext (hx : ∀ i, 0 < x i)
    (h : (loopBlock (∑ i, x i • vecMulVec (u i) (u i))).PosDef) (hw : w (Fin.last L) = 0) :
    |centerVal (∑ i, x i • vecMulVec (u i) (u i)) w| ≤
      √(loopPair (∑ i, x i • vecMulVec (u i) (u i)) w w) *
        ∑ i, |u i (Fin.last L)| * (x i *
          √(loopPair (∑ i, x i • vecMulVec (u i) (u i)) (u i) (u i))) := by
  have hQs := isSymm_sum_vecMulVec u x
  set Q := ∑ i, x i • vecMulVec (u i) (u i) with hQ
  have h1 : (fun a : Fin L => Q a.castSucc (Fin.last L)) =
      ∑ i, (x i * u i (Fin.last L)) • loopVec (u i) := by
    funext a
    simp only [hQ, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Finset.sum_apply,
      Pi.smul_apply, loopVec, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : centerVal Q w = -∑ i, (x i * u i (Fin.last L)) * loopPair Q w (u i) := by
    rw [centerVal, hw, h1, zero_sub, mulVec_sum, dotProduct_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by
      rw [mulVec_smul, dotProduct_smul, smul_eq_mul, loopPair])
  rw [h2, abs_neg, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_mul, abs_of_pos (hx i)]
  refine (mul_le_mul_of_nonneg_left (abs_loopPair_le hQs h w (u i))
    (mul_nonneg (hx i).le (abs_nonneg _))).trans_eq ?_
  ring

end QED.DimReg
