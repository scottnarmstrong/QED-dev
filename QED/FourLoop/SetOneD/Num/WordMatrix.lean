/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussForm
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The derivative of a Gaussian integral in its quadratic form

For a symmetric matrix `Q` in the `L` loop momenta and the external momentum (the last index), let
`U` be the block of the loop momenta. `covE Q` is `U⁻¹`, extended by `0`; `meanE Q` is the point
where the quadratic form is stationary in the loop momenta, with last coordinate `1`; the value
there is `schur Q`. The derivatives along a symmetric matrix `B` are

* `hasDerivAt_covE`: `-(covE Q * B * covE Q)`;
* `hasDerivAt_meanE`: `-(covE Q * B) (meanE Q)`;
* `hasDerivAt_detE`: `det U` times the trace of `covE Q * B`;
* `hasDerivAt_schur`: the value of `B` at `meanE Q`.
-/

@[expose] public section

open Matrix QED.DimReg

namespace QED.FourLoop.QuenchedLoop.Num

variable {L : ℕ}

/-- The inverse of the block of the loop momenta, extended by `0`. -/
noncomputable def covE (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) :
    Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ := fun i j =>
  Fin.lastCases (motive := fun _ => ℝ) 0
    (fun a => Fin.lastCases (motive := fun _ => ℝ) 0 (fun b => (loopBlock Q)⁻¹ a b) j) i

/-- The stationary point in the loop momenta, with last coordinate `1`. -/
noncomputable def meanE (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (i : Fin (L + 1)) : ℝ :=
  Fin.lastCases (motive := fun _ => ℝ) 1
    (fun a => -((loopBlock Q)⁻¹ *ᵥ fun j => Q j.castSucc (Fin.last L)) a) i

section Values

variable (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)

@[simp] theorem covE_last_left (j) : covE Q (Fin.last L) j = 0 := by simp [covE]

@[simp] theorem covE_last_right (i) : covE Q i (Fin.last L) = 0 := by
  refine Fin.lastCases ?_ (fun a => ?_) i <;> simp [covE]

@[simp] theorem covE_castSucc (a b : Fin L) :
    covE Q a.castSucc b.castSucc = (loopBlock Q)⁻¹ a b := by simp [covE]

@[simp] theorem meanE_last : meanE Q (Fin.last L) = 1 := by simp [meanE]

@[simp] theorem meanE_castSucc (a : Fin L) : meanE Q a.castSucc =
    -((loopBlock Q)⁻¹ *ᵥ fun j => Q j.castSucc (Fin.last L)) a := by simp [meanE]

variable {Q}

theorem covE_symm (hQ : Q.IsSymm) (i j) : covE Q i j = covE Q j i := by
  have h : (loopBlock Q)⁻¹.IsSymm := by
    rw [IsSymm, transpose_nonsing_inv]
    congr 1
    exact hQ.submatrix _
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simp
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · simp
    · simpa using h.apply b a

end Values

section Derivatives

variable {Q B : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} (t₀ : ℝ)

open scoped Matrix.Norms.Operator in
theorem hasDerivAt_inv_entry {U V : Matrix (Fin L) (Fin L) ℝ} (h : U.det ≠ 0) (i j : Fin L) :
    HasDerivAt (fun t : ℝ => (U + (t - t₀) • V)⁻¹ i j) (-(U⁻¹ * V * U⁻¹) i j) t₀ := by
  have hu : IsUnit U := (isUnit_iff_isUnit_det U).2 (isUnit_iff_ne_zero.2 h)
  obtain ⟨u, rfl⟩ := hu
  have h1 : HasDerivAt (fun t : ℝ => (u : Matrix (Fin L) (Fin L) ℝ) + (t - t₀) • V) V t₀ := by
    have h1 := (((hasDerivAt_id t₀).sub_const t₀).smul_const V).const_add
      (u : Matrix (Fin L) (Fin L) ℝ)
    rw [one_smul] at h1
    exact h1
  have h2 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have e : (u : Matrix (Fin L) (Fin L) ℝ) = (u : Matrix (Fin L) (Fin L) ℝ) + (t₀ - t₀) • V := by
    simp
  rw [e] at h2
  have h3 := h2.comp_hasDerivAt t₀ h1
  have h4 := (LinearMap.toContinuousLinearMap
    (Matrix.entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt t₀ h3
  refine (h4.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
  · rw [_root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply, Matrix.coe_units_inv]
    rfl
  · exact congrFun (congrFun (Matrix.nonsing_inv_eq_ringInverse _) i) j

theorem loopBlock_add (r : ℝ) : loopBlock (Q + r • B) = loopBlock Q + r • loopBlock B := rfl

variable (hU : (loopBlock Q).det ≠ 0)

include hU

theorem hasDerivAt_detE : HasDerivAt (fun t => (loopBlock (Q + (t - t₀) • B)).det)
    ((loopBlock Q).det * (covE Q * B).trace) t₀ := by
  simp only [loopBlock_add]
  set U := loopBlock Q
  set V := loopBlock B with hV
  have hu : IsUnit U.det := isUnit_iff_ne_zero.2 hU
  let p : Polynomial ℝ := det (1 + (Polynomial.X : Polynomial ℝ) • (U⁻¹ * V).map Polynomial.C)
  have h1 (r : ℝ) : (U + r • V).det = U.det * p.eval r := by
    have e : U + r • V = U * (1 + r • (U⁻¹ * V)) := by
      rw [mul_add, mul_one, mul_smul_comm, mul_nonsing_inv_cancel_left _ _ hu]
    rw [e, det_mul]
    congr 1
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    rw [RingHom.mapMatrix_apply, map_apply, Polynomial.coe_evalRingHom, Matrix.add_apply,
      Matrix.add_apply, Polynomial.eval_add, Matrix.smul_apply, Matrix.smul_apply, map_apply,
      smul_eq_mul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  simp only [h1]
  have h2 : p.derivative.eval 0 = (U⁻¹ * V).trace := derivative_det_one_add_X_smul _
  have h3 : HasDerivAt (fun t => p.eval (t - t₀)) (p.derivative.eval (t₀ - t₀) * 1) t₀ :=
    HasDerivAt.comp (h₂ := fun r => p.eval r) (h := fun t => t - t₀) t₀ (p.hasDerivAt (t₀ - t₀))
      ((hasDerivAt_id t₀).sub_const t₀)
  rw [sub_self, h2] at h3
  refine (h3.const_mul U.det).congr_deriv ?_
  rw [mul_one, trace, trace, Fin.sum_univ_castSucc]
  simp [Matrix.mul_apply, Fin.sum_univ_castSucc, hV, loopBlock, U]

theorem hasDerivAt_covE (i j) : HasDerivAt (fun t => covE (Q + (t - t₀) • B) i j)
    (-(covE Q * B * covE Q) i j) t₀ := by
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simpa [Matrix.mul_apply] using hasDerivAt_const t₀ (0 : ℝ)
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · simpa [Matrix.mul_apply] using hasDerivAt_const t₀ (0 : ℝ)
    · simp only [covE_castSucc, loopBlock_add]
      refine (hasDerivAt_inv_entry t₀ hU a b).congr_deriv ?_
      simp [Matrix.mul_apply, Fin.sum_univ_castSucc, loopBlock]

theorem hasDerivAt_meanE (i) : HasDerivAt (fun t => meanE (Q + (t - t₀) • B) i)
    (-(covE Q *ᵥ (B *ᵥ meanE Q)) i) t₀ := by
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simpa [Matrix.mulVec, dotProduct] using hasDerivAt_const t₀ (1 : ℝ)
  · simp only [meanE_castSucc, loopBlock_add]
    set q : Fin L → ℝ := fun j => Q j.castSucc (Fin.last L) with hq
    set b : Fin L → ℝ := fun j => B j.castSucc (Fin.last L) with hb
    have h1 (j : Fin L) : HasDerivAt (fun t : ℝ => (Q + (t - t₀) • B) j.castSucc (Fin.last L))
        (b j) t₀ := by
      have := (((hasDerivAt_id t₀).sub_const t₀).mul_const (b j)).const_add (q j)
      rw [one_mul] at this
      exact this
    have e : (covE Q *ᵥ (B *ᵥ meanE Q)) a.castSucc =
        ((loopBlock Q)⁻¹ *ᵥ (loopBlock B *ᵥ (-((loopBlock Q)⁻¹ *ᵥ q)) + b)) a := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, loopBlock, hq, hb]
    rw [e, mulVec_add, mulVec_neg, mulVec_neg, mulVec_mulVec, mulVec_mulVec]
    have h2 : HasDerivAt (fun t : ℝ => ∑ j, (loopBlock Q + (t - t₀) • loopBlock B)⁻¹ a j *
        (Q + (t - t₀) • B) j.castSucc (Fin.last L)) _ t₀ := HasDerivAt.fun_sum fun j _ =>
      (hasDerivAt_inv_entry (V := loopBlock B) t₀ hU a j).mul (h1 j)
    refine h2.neg.congr_deriv ?_
    simp only [sub_self, zero_smul, add_zero, Pi.add_apply, Pi.neg_apply, mulVec, dotProduct,
      Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib, hq, hb]

omit hU in
theorem schur_eq (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) : schur Q =
    Q (Fin.last L) (Fin.last L) +
      ∑ i : Fin L, Q i.castSucc (Fin.last L) * meanE Q i.castSucc := by
  simp [schur, dotProduct, sub_eq_add_neg]

theorem hasDerivAt_schur (hQ : Q.IsSymm) (hB : B.IsSymm) :
    HasDerivAt (fun t => schur (Q + (t - t₀) • B)) (meanE Q ⬝ᵥ (B *ᵥ meanE Q)) t₀ := by
  simp only [schur_eq]
  have h1 (i j) : HasDerivAt (fun t : ℝ => (Q + (t - t₀) • B) i j) (B i j) t₀ := by
    have := (((hasDerivAt_id t₀).sub_const t₀).mul_const (B i j)).const_add (Q i j)
    rw [one_mul] at this
    exact this
  refine ((h1 _ _).add (HasDerivAt.fun_sum fun i _ =>
    (h1 i.castSucc (Fin.last L)).mul (hasDerivAt_meanE t₀ hU i.castSucc))).congr_deriv ?_
  set w := B *ᵥ meanE Q with hw
  have h2 : ∑ i : Fin L, Q i.castSucc (Fin.last L) * (covE Q *ᵥ w) i.castSucc =
      -∑ j : Fin L, meanE Q j.castSucc * w j.castSucc := by
    simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, covE_last_right, zero_mul, add_zero,
      Finset.mul_sum, meanE_castSucc, ← Finset.sum_neg_distrib, Finset.sum_mul, neg_mul, neg_neg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [covE_symm hQ, covE_castSucc]
    ring
  have h3 : w (Fin.last L) = B (Fin.last L) (Fin.last L) +
      ∑ i : Fin L, B i.castSucc (Fin.last L) * meanE Q i.castSucc := by
    simp only [hw, mulVec, dotProduct, Fin.sum_univ_castSucc, meanE_last, mul_one,
      hB.apply (Fin.last L)]
    exact add_comm _ _
  simp only [sub_self, zero_smul, add_zero, Finset.sum_add_distrib, mul_neg,
    Finset.sum_neg_distrib, h2, dotProduct, Fin.sum_univ_castSucc, meanE_last, one_mul, h3]
  ring

end Derivatives

end QED.FourLoop.QuenchedLoop.Num
