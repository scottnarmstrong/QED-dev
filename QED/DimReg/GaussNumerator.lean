/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussSmooth
public import Mathlib.LinearAlgebra.Matrix.PosDef
import QED.ChainProof.SetDWardParamGram
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# The integrand with one or two numerators

A numerator whose form is the product of two linear forms `w` and `w'` in the momenta
(`symProd w w'`) inserts this product into the integral over the loop momenta. The result is a sum
over the pairings of the linear forms, as for the moments of a Gaussian measure:

* `loopPair Q u w`: the pairing of the loop parts of `u` and `w` by the inverse of the loop block;
* `centerVal Q w`: the value of `w` at the centre of the Gaussian;
* `ins_gauss`, `insPow_gauss_one`: **one numerator** gives the factor
  `insFac = m + (d / 2) loopPair w w' + s centerVal w centerVal w'`;
* `ins_ins_gauss`, `insPow_gauss_two`: **two numerators** give the product of the two factors and
  the terms with pairings between them;
* `abs_loopPair_le`, `abs_centerVal_le`: the Cauchy–Schwarz inequality for these numbers;
* `abs_centerVal_le_of_bases`: the value at the centre is at most the largest value at the momenta
  at which the lines of a base vanish. So it is bounded, for all parameters;
* `abs_insFac_le`, `abs_insCross_le`: the bounds of the factors that follow from it;
* `factorial_mul_adjugate`, `GaussForm.det_mul_loopPair`: the determinant of the loop block
  times `loopPair w z` is a sum of monomials; for `w = z` the coefficients are squares.
-/

@[expose] public section

open Filter Topology Matrix Set QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.ChainProof.SetDWard

namespace QED.DimReg

/-! ### Derivatives of the inverse along a line -/

section Inverse

variable {n : Type*} [Fintype n] [DecidableEq n] {M B : Matrix n n ℝ}

theorem hasDerivAt_self_mul {h : ℝ → ℝ} (hc : ContinuousAt h 0) :
    HasDerivAt (fun r => r * h r) (h 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  simp [ht']

theorem continuous_det_line : Continuous fun r : ℝ => (M + r • B).det :=
  (continuous_const.add (continuous_id.smul continuous_const)).matrix_det

theorem continuousAt_pair_line (hM : M.det ≠ 0) (a b : n → ℝ) :
    ContinuousAt (fun r : ℝ => a ⬝ᵥ (M + r • B)⁻¹ *ᵥ b) 0 := by
  have h1 : (fun r : ℝ => a ⬝ᵥ (M + r • B)⁻¹ *ᵥ b) =
      fun r => ((M + r • B).det)⁻¹ * (a ⬝ᵥ (M + r • B).adjugate *ᵥ b) := funext fun r => by
    rw [Matrix.inv_def, Matrix.smul_mulVec, dotProduct_smul, Ring.inverse_eq_inv', smul_eq_mul]
  rw [h1]
  refine ContinuousAt.mul (continuous_det_line.continuousAt.inv₀ (by simpa using hM)) ?_
  exact (continuous_const.dotProduct (((continuous_const.add (continuous_id.smul
    continuous_const)).matrix_adjugate).matrix_mulVec continuous_const)).continuousAt

/-- The derivative of an entry of the inverse. -/
theorem hasDerivAt_pair_line (hM : M.det ≠ 0) (a b : n → ℝ) :
    HasDerivAt (fun r : ℝ => a ⬝ᵥ (M + r • B)⁻¹ *ᵥ b) (-(a ⬝ᵥ M⁻¹ *ᵥ (B *ᵥ (M⁻¹ *ᵥ b)))) 0 := by
  have h1 := (hasDerivAt_self_mul (continuousAt_pair_line (B := B) hM a
    (B *ᵥ (M⁻¹ *ᵥ b)))).const_sub (a ⬝ᵥ M⁻¹ *ᵥ b)
  simp only [zero_smul, add_zero] at h1
  refine h1.congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ r : ℝ in 𝓝 0, (M + r • B).det ≠ 0 :=
    (continuous_det_line (M := M) (B := B)).continuousAt.eventually_ne (by simpa using hM)
  filter_upwards [h2] with r hr
  have h3 : (M + r • B)⁻¹ = M⁻¹ - r • ((M + r • B)⁻¹ * (B * M⁻¹)) := by
    have h4 := Matrix.nonsing_inv_mul (M + r • B) hr.isUnit
    have h5 := Matrix.mul_nonsing_inv M hM.isUnit
    have h6 : (M + r • B)⁻¹ * ((M + r • B) * M⁻¹) = M⁻¹ := by
      rw [← Matrix.mul_assoc, h4, Matrix.one_mul]
    rw [Matrix.add_mul, h5, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
      at h6
    exact eq_sub_of_add_eq h6
  conv_lhs => rw [h3]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- The derivative of the determinant. -/
theorem hasDerivAt_det_line (hM : M.det ≠ 0) :
    HasDerivAt (fun r : ℝ => (M + r • B).det) (M.det * (M⁻¹ * B).trace) 0 := by
  have h1 (r : ℝ) : (M + r • B).det = M.det * (1 + r • (M⁻¹ * B)).det := by
    rw [← det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv M hM.isUnit, Matrix.one_mul]
  simp only [h1]
  refine HasDerivAt.const_mul _ ?_
  simp only [det_one_add_smul _ (M⁻¹ * B)]
  set p := (det (1 + (Polynomial.X : Polynomial ℝ) • (M⁻¹ * B).map Polynomial.C)).divX.divX
  have h2 := ((hasDerivAt_id (0 : ℝ)).const_mul (M⁻¹ * B).trace).const_add 1
  have h3 := hasDerivAt_self_mul (h := fun r => r * p.eval r)
    (continuous_id.mul p.continuous).continuousAt
  convert h2.add h3 using 1
  · funext r
    simp only [Pi.add_apply, id]
    ring
  · simp

end Inverse

/-! ### The numbers of a Gaussian -/

section Numbers

variable {L N : ℕ}

/-- The quadratic form that is the product of two linear forms. -/
noncomputable def symProd (w w' : Fin (L + 1) → ℝ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  of fun i j => (w i * w' j + w' i * w j) / 2

/-- The coefficients of the loop momenta. -/
def loopVec (w : Fin (L + 1) → ℝ) : Fin L → ℝ := fun i => w i.castSucc

/-- **The pairing** of two linear forms by the inverse of the loop block. -/
noncomputable def loopPair (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (u w : Fin (L + 1) → ℝ) :
    ℝ := loopVec u ⬝ᵥ (loopBlock Q)⁻¹ *ᵥ loopVec w

/-- **The value of a linear form at the centre** of the Gaussian, in units of the external
momentum. -/
noncomputable def centerVal (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (w : Fin (L + 1) → ℝ) :
    ℝ := w (Fin.last L) - loopVec w ⬝ᵥ (loopBlock Q)⁻¹ *ᵥ fun i => Q i.castSucc (Fin.last L)

variable {Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} {u u' w w' : Fin (L + 1) → ℝ}

theorem isSymm_symProd : (symProd w w').IsSymm := by
  ext i j
  simp only [symProd, transpose_apply, of_apply]
  ring

theorem isSymm_loopBlock_inv (hQ : Q.IsSymm) : (loopBlock Q)⁻¹.IsSymm := by
  have h : (loopBlock Q).IsSymm := by
    ext i j
    exact hQ.apply _ _
  rw [IsSymm, transpose_nonsing_inv, h.eq]

theorem dotProduct_mulVec_comm_of_isSymm {n : Type*} [Fintype n] {G : Matrix n n ℝ}
    (hG : G.IsSymm) (a b : n → ℝ) : a ⬝ᵥ G *ᵥ b = b ⬝ᵥ G *ᵥ a := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hG.eq, dotProduct_comm]

theorem loopPair_comm (hQ : Q.IsSymm) (u w : Fin (L + 1) → ℝ) :
    loopPair Q u w = loopPair Q w u :=
  dotProduct_mulVec_comm_of_isSymm (isSymm_loopBlock_inv hQ) _ _

theorem symProd_block_mulVec (z : Fin L → ℝ) : loopBlock (symProd w w') *ᵥ z =
    ((loopVec w' ⬝ᵥ z) / 2) • loopVec w + ((loopVec w ⬝ᵥ z) / 2) • loopVec w' := by
  funext i
  simp only [loopBlock, symProd, mulVec, dotProduct, submatrix_apply, of_apply, loopVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem symProd_col : (fun i : Fin L => symProd w w' i.castSucc (Fin.last L)) =
    (w' (Fin.last L) / 2) • loopVec w + (w (Fin.last L) / 2) • loopVec w' := by
  funext i
  simp only [symProd, of_apply, loopVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem loopBlock_line (B : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (r : ℝ) :
    loopBlock (Q + r • B) = loopBlock Q + r • loopBlock B := rfl

theorem col_line (B : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (r : ℝ) :
    (fun i : Fin L => (Q + r • B) i.castSucc (Fin.last L)) =
      (fun i : Fin L => Q i.castSucc (Fin.last L)) +
        r • fun i : Fin L => B i.castSucc (Fin.last L) := rfl

/-- The derivative of a pairing. -/
theorem hasDerivAt_loopPair (h : (loopBlock Q).det ≠ 0) (u u' : Fin (L + 1) → ℝ) :
    HasDerivAt (fun r : ℝ => loopPair (Q + r • symProd w w') u u')
      (-(loopPair Q u w * loopPair Q w' u' + loopPair Q u w' * loopPair Q w u') / 2) 0 := by
  have h1 := hasDerivAt_pair_line (B := loopBlock (symProd w w')) h (loopVec u) (loopVec u')
  simp only [← loopBlock_line] at h1
  refine h1.congr_deriv ?_
  rw [symProd_block_mulVec]
  simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, loopPair]
  ring

/-- The derivative of a value at the centre. -/
theorem hasDerivAt_centerVal (h : (loopBlock Q).det ≠ 0) (u : Fin (L + 1) → ℝ) :
    HasDerivAt (fun r : ℝ => centerVal (Q + r • symProd w w') u)
      (-(loopPair Q u w * centerVal Q w' + loopPair Q u w' * centerVal Q w) / 2) 0 := by
  let c : Fin L → ℝ := fun i => Q i.castSucc (Fin.last L)
  let e : Fin L → ℝ := fun i => symProd w w' i.castSucc (Fin.last L)
  have h1 := hasDerivAt_pair_line (B := loopBlock (symProd w w')) h (loopVec u) c
  have h2 := hasDerivAt_self_mul
    (continuousAt_pair_line (B := loopBlock (symProd w w')) h (loopVec u) e)
  have h3 := (h1.add h2).const_sub (u (Fin.last L))
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv ?_
  · simp only [centerVal, col_line, loopBlock_line, mulVec_add, mulVec_smul, dotProduct_add,
      dotProduct_smul, smul_eq_mul, Pi.add_apply]
    rfl
  · simp only [zero_smul, add_zero, symProd_block_mulVec, e, symProd_col, mulVec_add,
      mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, loopPair, centerVal, c]
    ring

/-- The derivative of the coefficient of the external square. -/
theorem hasDerivAt_schur (hQ : Q.IsSymm) (h : (loopBlock Q).det ≠ 0) :
    HasDerivAt (fun r : ℝ => schur (Q + r • symProd w w'))
      (centerVal Q w * centerVal Q w') 0 := by
  let c : Fin L → ℝ := fun i => Q i.castSucc (Fin.last L)
  let e : Fin L → ℝ := fun i => symProd w w' i.castSucc (Fin.last L)
  let B := loopBlock (symProd w w')
  have hG := isSymm_loopBlock_inv hQ
  have h1 := hasDerivAt_pair_line (B := B) h c c
  have h2 := hasDerivAt_self_mul (continuousAt_pair_line (B := B) h c e)
  have h3 := hasDerivAt_self_mul (continuousAt_pair_line (B := B) h e c)
  have h4 := hasDerivAt_self_mul (continuousAt_id.mul (continuousAt_pair_line (B := B) h e e))
  have h5 := (((hasDerivAt_id (0 : ℝ)).mul_const (symProd w w' (Fin.last L) (Fin.last L))).const_add
    (Q (Fin.last L) (Fin.last L))).sub (((h1.add h2).add h3).add h4)
  refine (h5.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv ?_
  · simp only [schur, col_line, loopBlock_line, mulVec_add, mulVec_smul, dotProduct_add,
      add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, Pi.add_apply, Pi.sub_apply,
      Pi.mul_apply, id, c, e, B]
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · have h6 (z : Fin L → ℝ) : c ⬝ᵥ (loopBlock Q)⁻¹ *ᵥ z = z ⬝ᵥ (loopBlock Q)⁻¹ *ᵥ c :=
      dotProduct_mulVec_comm_of_isSymm hG _ _
    have h7 : symProd w w' (Fin.last L) (Fin.last L) = w (Fin.last L) * w' (Fin.last L) := by
      simp only [symProd, of_apply]
      ring
    simp only [zero_smul, add_zero, B, symProd_block_mulVec, e, symProd_col, mulVec_add,
      mulVec_smul, dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul,
      centerVal, h6, h7, Pi.mul_apply, id]
    ring

/-- The trace in the derivative of the determinant is a pairing. -/
theorem trace_symProd (hQ : Q.IsSymm) :
    ((loopBlock Q)⁻¹ * loopBlock (symProd w w')).trace = loopPair Q w w' := by
  have h1 : loopBlock (symProd w w') = (1 / 2 : ℝ) • (vecMulVec (loopVec w) (loopVec w') +
      vecMulVec (loopVec w') (loopVec w)) := by
    ext i j
    simp only [loopBlock, symProd, submatrix_apply, of_apply, Matrix.smul_apply, Matrix.add_apply,
      vecMulVec_apply, loopVec, smul_eq_mul]
    ring
  have h2 (a b : Fin L → ℝ) : ((loopBlock Q)⁻¹ * vecMulVec a b).trace =
      b ⬝ᵥ (loopBlock Q)⁻¹ *ᵥ a := by
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  rw [h1, Matrix.mul_smul, Matrix.mul_add, trace_smul, trace_add, h2, h2, smul_eq_mul]
  have h3 := loopPair_comm hQ w w'
  simp only [loopPair] at h3 ⊢
  rw [h3]
  ring

/-! ### The Cauchy–Schwarz inequality -/

theorem loopPair_self_nonneg (h : (loopBlock Q).PosDef) (w : Fin (L + 1) → ℝ) :
    0 ≤ loopPair Q w w := by
  have h1 := h.inv.posSemidef.dotProduct_mulVec_nonneg (loopVec w)
  rwa [star_trivial] at h1

theorem dotProduct_mulVec_sq_le {n : Type*} [Fintype n] {G : Matrix n n ℝ} (h : G.PosSemidef)
    (hG : G.IsSymm) (a b : n → ℝ) : (a ⬝ᵥ G *ᵥ b) ^ 2 ≤ (a ⬝ᵥ G *ᵥ a) * (b ⬝ᵥ G *ᵥ b) := by
  have h1 := discrim_le_zero (a := b ⬝ᵥ G *ᵥ b) (b := 2 * (a ⬝ᵥ G *ᵥ b)) (c := a ⬝ᵥ G *ᵥ a)
    fun t => by
      have h2 := h.dotProduct_mulVec_nonneg (a + t • b)
      simp only [star_trivial, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
        smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_mulVec_comm_of_isSymm hG b a] at h2
      linarith
  rw [discrim] at h1
  linarith

/-- **The Cauchy–Schwarz inequality for the pairing.** -/
theorem abs_loopPair_le (hQ : Q.IsSymm) (h : (loopBlock Q).PosDef) (u w : Fin (L + 1) → ℝ) :
    |loopPair Q u w| ≤ √(loopPair Q u u) * √(loopPair Q w w) := by
  rw [← Real.sqrt_mul (loopPair_self_nonneg h u)]
  exact Real.abs_le_sqrt
    (dotProduct_mulVec_sq_le h.inv.posSemidef (isSymm_loopBlock_inv hQ) _ _)

/-- **The value at the centre** of a form without external momentum is at most the pairing times
`Q (p, p) - schur Q`. This number is the exponent of the lines on the mass shell. -/
theorem centerVal_sq_le (hQ : Q.IsSymm) (h : (loopBlock Q).PosDef) (hw : w (Fin.last L) = 0) :
    centerVal Q w ^ 2 ≤ loopPair Q w w * (Q (Fin.last L) (Fin.last L) - schur Q) := by
  rw [centerVal, hw, zero_sub, neg_sq, schur, sub_sub_cancel]
  exact dotProduct_mulVec_sq_le h.inv.posSemidef (isSymm_loopBlock_inv hQ) _ _

theorem abs_centerVal_le (hQ : Q.IsSymm) (h : (loopBlock Q).PosDef) (hw : w (Fin.last L) = 0) :
    |centerVal Q w| ≤ √(loopPair Q w w) * √(Q (Fin.last L) (Fin.last L) - schur Q) := by
  rw [← Real.sqrt_mul (loopPair_self_nonneg h w)]
  exact Real.abs_le_sqrt (centerVal_sq_le hQ h hw)

/-- The external momentum itself has the value `1` and the pairings `0`. -/
theorem centerVal_of_loopVec_eq_zero (hw : loopVec w = 0) :
    centerVal Q w = w (Fin.last L) ∧ ∀ u, loopPair Q u w = 0 := by
  simp [centerVal, loopPair, hw]

/-- **The pairing of two forms** as a sum over the tuples of all lines but one of a base: `U` times
the pairing, times `M!`. The determinants are those of the tuples together with the forms. -/
theorem factorial_mul_adjugate {M : ℕ} (x : Fin N → ℝ) (u : Fin N → Fin (M + 1) → ℝ)
    (w z : Fin (M + 1) → ℝ) :
    (M.factorial : ℝ) * (w ⬝ᵥ (∑ i, x i • vecMulVec (u i) (u i)).adjugate *ᵥ z) =
      ∑ q : Fin M → Fin N, (∏ k, x (q k)) * ((of (Fin.cons w fun k => u (q k))).det *
        (of (Fin.cons z fun k => u (q k))).det) := by
  let D (q : Fin M → Fin N) (i : Fin (M + 1)) : ℝ :=
    ((of fun k : Fin N => u k ∘ i.succAbove).submatrix q id).det
  have h1 (i j : Fin (M + 1)) : (M.factorial : ℝ) *
      ((∑ i, x i • vecMulVec (u i) (u i)).submatrix j.succAbove i.succAbove).det =
        ∑ q : Fin M → Fin N, (∏ k, x (q k)) * D q j * D q i := by
    have h2 := sd_factorial_det_weightedGram x (of fun k : Fin N => u k ∘ j.succAbove)
      (of fun k : Fin N => u k ∘ i.succAbove)
    rw [Fintype.card_fin] at h2
    rw [← h2]
    congr 2
    ext a b
    simp only [sdWeightedGram, submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
      vecMulVec_apply, of_apply, Function.comp_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h3 (w : Fin (M + 1) → ℝ) (q : Fin M → Fin N) : (of (Fin.cons w fun k => u (q k))).det =
      ∑ i : Fin (M + 1), (-1) ^ (i : ℕ) * w i * D q i := by
    rw [det_succ_row_zero]
    rfl
  have h4 (i j : Fin (M + 1)) : (M.factorial : ℝ) *
      (w i * ((∑ i, x i • vecMulVec (u i) (u i)).adjugate i j * z j)) =
        ∑ q : Fin M → Fin N, (∏ k, x (q k)) *
          (((-1) ^ (i : ℕ) * w i * D q i) * ((-1) ^ (j : ℕ) * z j * D q j)) := by
    rw [adjugate_fin_succ_eq_det_submatrix, show ∀ a b c e f : ℝ, a * (b * (c * e * f)) =
      b * f * c * (a * e) from fun a b c e f => by ring, h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  have h5 (q : Fin M → Fin N) : (∏ k, x (q k)) * ((of (Fin.cons w fun k => u (q k))).det *
      (of (Fin.cons z fun k => u (q k))).det) =
      ∑ i : Fin (M + 1), ∑ j : Fin (M + 1), (∏ k, x (q k)) *
        (((-1) ^ (i : ℕ) * w i * D q i) * ((-1) ^ (j : ℕ) * z j * D q j)) := by
    rw [h3, h3, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  simp only [h5, dotProduct, mulVec, Finset.mul_sum, h4]
  refine Eq.symm (Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_))
  exact Finset.sum_comm

/-- The value at the centre as a quotient of determinants, by Cramer's rule. -/
theorem det_mul_centerVal (h : (loopBlock Q).det ≠ 0) (w : Fin (L + 1) → ℝ) :
    (loopBlock Q).det * centerVal Q w = (Q.updateRow (Fin.last L) w).det := by
  have : Invertible (loopBlock Q) := (loopBlock Q).invertibleOfIsUnitDet (isUnit_iff_ne_zero.2 h)
  let e : Fin L ⊕ Unit ≃ Fin (L + 1) :=
    ((Equiv.refl (Fin L)).sumCongr (finOneEquiv.symm)).trans finSumFinEquiv
  have he : (Q.updateRow (Fin.last L) w).submatrix e e = fromBlocks (loopBlock Q)
      (of fun i _ => Q i.castSucc (Fin.last L)) (of fun _ i => w i.castSucc)
      (of fun _ _ => w (Fin.last L)) := by
    ext i j
    have h1 (i : Fin L) : e (Sum.inl i) = i.castSucc := rfl
    have h2 (i : Unit) : e (Sum.inr i) = Fin.last L := rfl
    rcases i with i | i <;> rcases j with j | j <;>
      simp [h1, h2, loopBlock, updateRow_ne, (Fin.castSucc_lt_last _).ne]
  rw [← det_submatrix_equiv_self e, he, det_fromBlocks₁₁]
  congr 1
  rw [det_unique, Matrix.sub_apply, Matrix.mul_assoc, centerVal, invOf_eq_nonsing_inv]
  simp [loopVec, Matrix.mul_apply, mulVec, dotProduct]

/-- The determinant of a sum of squares, as a sum over tuples. -/
theorem factorial_mul_det_loopBlock (x : Fin N → ℝ) (u : Fin N → Fin (L + 1) → ℝ) :
    (L.factorial : ℝ) * (loopBlock (∑ i, x i • vecMulVec (u i) (u i))).det =
      ∑ q : Fin L → Fin N, (∏ k, x (q k)) * (of fun k => loopVec (u (q k))).det ^ 2 := by
  have h2 := sd_factorial_det_weightedGram x (of fun k : Fin N => loopVec (u k))
    (of fun k : Fin N => loopVec (u k))
  rw [Fintype.card_fin] at h2
  have h3 : loopBlock (∑ i, x i • vecMulVec (u i) (u i)) =
      sdWeightedGram x (of fun k => loopVec (u k)) (of fun k => loopVec (u k)) := by
    ext a b
    simp only [loopBlock, sdWeightedGram, submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
      vecMulVec_apply, of_apply, loopVec, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h3, h2]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [sq, mul_assoc]
  rfl

/-- The numerator of the value at the centre, as a sum over tuples. The second determinant is that
of the lines of the tuple and the form `w`, with the external momentum. -/
theorem factorial_mul_det_updateRow (x : Fin N → ℝ) (u : Fin N → Fin (L + 1) → ℝ)
    (w : Fin (L + 1) → ℝ) :
    (L.factorial : ℝ) * ((∑ i, x i • vecMulVec (u i) (u i)).updateRow (Fin.last L) w).det =
      ∑ q : Fin L → Fin N, (∏ k, x (q k)) * ((of fun k => loopVec (u (q k))).det *
        (of (Fin.snoc (α := fun _ => Fin (L + 1) → ℝ) (fun k => u (q k)) w)).det) := by
  let D (q : Fin L → Fin N) (j : Fin (L + 1)) : ℝ :=
    ((of fun k : Fin N => u k ∘ j.succAbove).submatrix q id).det
  let S := ∑ i, x i • vecMulVec (u i) (u i)
  have h1 (j : Fin (L + 1)) : (L.factorial : ℝ) *
      ((S.updateRow (Fin.last L) w).submatrix (Fin.last L).succAbove j.succAbove).det =
        ∑ q : Fin L → Fin N, (∏ k, x (q k)) * (of fun k => loopVec (u (q k))).det * D q j := by
    have h2 := sd_factorial_det_weightedGram x (of fun k : Fin N => loopVec (u k))
      (of fun k : Fin N => u k ∘ j.succAbove)
    rw [Fintype.card_fin] at h2
    have h3 : (S.updateRow (Fin.last L) w).submatrix (Fin.last L).succAbove j.succAbove =
        sdWeightedGram x (of fun k => loopVec (u k)) (of fun k => u k ∘ j.succAbove) := by
      ext a b
      rw [submatrix_apply, updateRow_ne (Fin.succAbove_ne _ _)]
      simp only [S, sdWeightedGram, Fin.succAbove_last, Matrix.sum_apply, Matrix.smul_apply,
        vecMulVec_apply, of_apply, loopVec, Function.comp_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h3, h2]
    rfl
  have h3 (q : Fin L → Fin N) :
      (of (Fin.snoc (α := fun _ => Fin (L + 1) → ℝ) (fun k => u (q k)) w)).det =
        ∑ j : Fin (L + 1), (-1) ^ (L + j : ℕ) * w j * D q j := by
    rw [det_succ_row _ (Fin.last L)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h4 : (of (Fin.snoc (α := fun _ => Fin (L + 1) → ℝ) (fun k => u (q k)) w)).submatrix
        (Fin.last L).succAbove j.succAbove =
          (of fun k : Fin N => u k ∘ j.succAbove).submatrix q id := by
      ext a b
      simp [Fin.succAbove_last]
    rw [h4]
    simp [D]
  rw [det_succ_row _ (Fin.last L), Finset.mul_sum]
  simp only [h3, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [updateRow_self, show ∀ a b c e : ℝ, a * (b * c * e) = b * c * (a * e) from
    fun a b c e => by ring, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fin.val_last]
  ring

/-- **The value at the centre is bounded.** For each base of lines, the quotient of the two
determinants is, up to the sign, the value of `w` at the momentum at which the forms of all lines
of the base vanish. The value at the centre is an average of these values. -/
theorem abs_centerVal_le_of_bases {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i)
    {u : Fin N → Fin (L + 1) → ℝ} (hQs : Q = ∑ i, x i • vecMulVec (u i) (u i))
    (h : 0 < (loopBlock Q).det) {c : ℝ}
    (hc : ∀ q : Fin L → Fin N, (of fun k => loopVec (u (q k))).det ≠ 0 →
      |(of (Fin.snoc (α := fun _ => Fin (L + 1) → ℝ) (fun k => u (q k)) w)).det| ≤
        c * |(of fun k => loopVec (u (q k))).det|) : |centerVal Q w| ≤ c := by
  have hL : (0 : ℝ) < L.factorial := by exact_mod_cast L.factorial_pos
  have h1 : L.factorial * ((loopBlock Q).det * |centerVal Q w|) ≤
      L.factorial * ((loopBlock Q).det * c) := by
    rw [← abs_of_pos h, ← abs_mul, abs_of_pos h, det_mul_centerVal h.ne', ← abs_of_pos hL,
      ← abs_mul, abs_of_pos hL, ← mul_assoc, hQs, factorial_mul_det_updateRow,
      factorial_mul_det_loopBlock, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    have h2 : 0 ≤ ∏ k, x (q k) := Finset.prod_nonneg fun k _ => hx _
    rw [abs_mul, abs_of_nonneg h2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h2
    rw [abs_mul, ← sq_abs (det _)]
    by_cases h0 : (of fun k => loopVec (u (q k))).det = 0
    · simp [h0]
    · nlinarith [mul_le_mul_of_nonneg_left (hc q h0) (abs_nonneg
        (of fun k => loopVec (u (q k))).det)]
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h1 hL) h

end Numbers

/-! ### The insertions -/

namespace GaussForm

variable {L K N : ℕ} (E : GaussForm L K) (d s : ℝ)

/-- **The factor of one numerator** with the constant `m` and the form `w w'`. -/
noncomputable def insFac (m : ℝ) (w w' : Fin (L + 1) → ℝ) (y : Fin K → ℝ) : ℝ :=
  m + d / 2 * loopPair (E.Q y) w w' + s * (centerVal (E.Q y) w * centerVal (E.Q y) w')

/-- **The pairings between two numerators** `w w'` and `z z'`. -/
noncomputable def insCross (w w' z z' : Fin (L + 1) → ℝ) (y : Fin K → ℝ) : ℝ :=
  d / 4 * (loopPair (E.Q y) w z * loopPair (E.Q y) z' w' +
      loopPair (E.Q y) w z' * loopPair (E.Q y) z w') +
    s / 2 * ((loopPair (E.Q y) w z * centerVal (E.Q y) z' +
        loopPair (E.Q y) w z' * centerVal (E.Q y) z) * centerVal (E.Q y) w' +
      centerVal (E.Q y) w * (loopPair (E.Q y) w' z * centerVal (E.Q y) z' +
        loopPair (E.Q y) w' z' * centerVal (E.Q y) z))

variable {E d s} {b c : Fin K} {w w' z z' : Fin (L + 1) → ℝ} {y : Fin K → ℝ}

theorem Q_update (y : Fin K → ℝ) (b : Fin K) (r : ℝ) :
    E.Q (Function.update y b (y b + r)) = E.Q y + r • E.B b := by
  classical
  simp only [Q]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b),
    ← Finset.sum_erase_add _ (fun h => y h • E.B h) (Finset.mem_univ b), Function.update_self,
    add_smul, add_assoc]
  exact congrArg (· + _) (Finset.sum_congr rfl fun h hh => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hh)])

theorem isSymm_Q_of_symm (hE : ∀ h, (E.B h).IsSymm) (y : Fin K → ℝ) : (E.Q y).IsSymm := by
  simp only [Q, IsSymm, transpose_sum, transpose_smul]
  exact Finset.sum_congr rfl fun h _ => by rw [(hE h).eq]

/-- A derivative along a line at `0` gives the derivative along a variable. -/
theorem hasDerivAt_of_line {f : (Fin K → ℝ) → ℝ} {f' : ℝ}
    (h : HasDerivAt (fun r => f (Function.update y b (y b + r))) f' 0) :
    HasDerivAt (fun r => f (Function.update y b r)) f' (y b) := by
  have h1 := HasDerivAt.comp_sub_const (y b) (y b)
    (f := fun r => f (Function.update y b (y b + r))) (by rwa [sub_self])
  simpa only [add_sub_cancel] using h1

theorem hasDerivAt_gauss (hE : ∀ h, (E.B h).IsSymm) (hb : E.B b = symProd w w')
    (hy : y ∈ E.dom) : HasDerivAt (fun r => E.gauss d s (Function.update y b r))
      (-(E.insFac d s (E.m b) w w' y * E.gauss d s y)) (y b) := by
  classical
  have hQ := isSymm_Q_of_symm hE y
  have hdet : 0 < (loopBlock (E.Q y)).det := hy
  refine hasDerivAt_of_line ?_
  have h1 (r : ℝ) : ∑ h, Function.update y b (y b + r) h * E.m h =
      ∑ h, y h * E.m h + r * E.m b := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b),
      ← Finset.sum_erase_add _ (fun h => y h * E.m h) (Finset.mem_univ b), Function.update_self,
      add_mul, add_assoc]
    exact congrArg (· + _) (Finset.sum_congr rfl fun h hh => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hh)])
  simp only [gauss, h1, Q_update, hb, loopBlock_line]
  have h2 := (hasDerivAt_det_line (B := loopBlock (symProd w w')) hdet.ne').rpow_const
    (p := -d / 2) (Or.inl (by simpa using hdet.ne'))
  have h3 := (((((hasDerivAt_id (0 : ℝ)).mul_const (E.m b)).const_add (∑ h, y h * E.m h)).neg).sub
    ((hasDerivAt_schur (w := w) (w' := w') hQ hdet.ne').const_mul s)).exp
  refine (h2.mul h3).congr_deriv ?_
  simp only [zero_smul, add_zero, id, zero_mul, trace_symProd hQ, insFac, Pi.sub_apply,
    Pi.neg_apply]
  rw [Real.rpow_sub_one hdet.ne']
  field_simp
  ring

/-- The derivative of the factor of one numerator. -/
theorem hasDerivAt_insFac (hc : E.B c = symProd z z') (hy : y ∈ E.dom) (m : ℝ) :
    HasDerivAt (fun r => E.insFac d s m w w' (Function.update y c r))
      (-E.insCross d s w w' z z' y) (y c) := by
  have hdet : (loopBlock (E.Q y)).det ≠ 0 := ne_of_gt hy
  refine hasDerivAt_of_line ?_
  simp only [insFac, Q_update, hc]
  refine (((hasDerivAt_loopPair (w := z) (w' := z') hdet w w').const_mul (d / 2)).const_add m |>.add
    (((hasDerivAt_centerVal hdet w).mul (hasDerivAt_centerVal hdet w')).const_mul s)).congr_deriv ?_
  simp only [zero_smul, add_zero, insCross]
  ring

/-- **The insertion of one numerator.** -/
theorem ins_gauss (hE : ∀ h, (E.B h).IsSymm) (hb : E.B b = symProd w w') (hy : y ∈ E.dom) :
    ins b (fun y => (E.gauss d s y : ℂ)) y =
      ((E.insFac d s (E.m b) w w' y * E.gauss d s y : ℝ) : ℂ) := by
  rw [ins, (hasDerivAt_gauss hE hb hy).ofReal_comp.deriv]
  simp

/-- **The insertion of two numerators**, which may be the same variable. -/
theorem ins_ins_gauss (hE : ∀ h, (E.B h).IsSymm) (hb : E.B b = symProd w w')
    (hc : E.B c = symProd z z') (hy : y ∈ E.dom) :
    ins c (ins b fun y => (E.gauss d s y : ℂ)) y =
      (((E.insFac d s (E.m b) w w' y * E.insFac d s (E.m c) z z' y +
        E.insCross d s w w' z z' y) * E.gauss d s y : ℝ) : ℂ) := by
  rw [Smooth.ins_congr E.isOpen_dom (fun y hy => ins_gauss hE hb hy) c hy, ins]
  have h1 := (hasDerivAt_insFac (d := d) (s := s) (w := w) (w' := w') hc hy (E.m b)).mul
    (hasDerivAt_gauss (d := d) (s := s) hE hc hy)
  have h2 := h1.ofReal_comp.deriv
  simp only [Pi.mul_apply, Function.update_eq_self] at h2
  rw [h2]
  push_cast
  ring

theorem insPow_gauss_one (hE : ∀ h, (E.B h).IsSymm) (hb : E.B b = symProd w w')
    (hy : y ∈ E.dom) : insPow (Pi.single b 1) (fun y => (E.gauss d s y : ℂ)) y =
      ((E.insFac d s (E.m b) w w' y * E.gauss d s y : ℝ) : ℂ) := by
  have h1 := (E.smooth_gauss d s).ins_insPow 0 b hy
  rw [zero_add, insPow_zero] at h1
  rw [← h1, ins_gauss hE hb hy]

theorem insPow_gauss_two (hE : ∀ h, (E.B h).IsSymm) (hb : E.B b = symProd w w')
    (hc : E.B c = symProd z z') (hy : y ∈ E.dom) :
    insPow (Pi.single b 1 + Pi.single c 1) (fun y => (E.gauss d s y : ℂ)) y =
      (((E.insFac d s (E.m b) w w' y * E.insFac d s (E.m c) z z' y +
        E.insCross d s w w' z z' y) * E.gauss d s y : ℝ) : ℂ) := by
  have h1 := (E.smooth_gauss d s).ins_insPow (Pi.single b 1) c hy
  rw [← h1, ← ins_ins_gauss hE hb hc hy]
  refine Smooth.ins_congr E.isOpen_dom (fun y hy => ?_) c hy
  rw [insPow_gauss_one hE hb hy, ins_gauss hE hb hy]

/-! ### Bounds of the factors -/

/-- The loop block is positive for positive parameters of the lines. -/
theorem Lines.posDef {g : Fin N ↪ Fin K} (h : E.Lines g s) {x : Fin N → ℝ} (hx : ∀ i, 0 < x i) :
    (loopBlock (E.Q (mellinZeroExtend g x))).PosDef := by
  have hdet : 0 < (loopBlock (E.Q (mellinZeroExtend g x))).det := h.mem_dom hx
  have h1 : loopBlock (E.Q (mellinZeroExtend g x)) = ∑ i, x i • loopBlock (E.B (g i)) := by
    simp only [Q_extend]
    refine Matrix.ext fun a c => ?_
    simp [loopBlock, Matrix.sum_apply]
  refine Matrix.PosSemidef.posDef_iff_det_ne_zero (?_) |>.2 hdet.ne'
  rw [h1]
  refine posSemidef_sum _ fun i _ => PosSemidef.smul ?_ (hx i).le
  obtain ⟨v, hv, -⟩ := h.line i
  rw [hv]
  exact posSemidef_vecMulVec_self_star fun a : Fin L => v a.castSucc

/-- **The determinant times a pairing**, as a polynomial in the parameters of the lines. -/
theorem det_mul_loopPair {M : ℕ} {E : GaussForm (M + 1) K} {g : Fin N ↪ Fin K}
    {u : Fin N → Fin (M + 2) → ℝ} (hu : ∀ i, E.B (g i) = vecMulVec (u i) (u i)) {x : Fin N → ℝ}
    (h : (loopBlock (E.Q (mellinZeroExtend g x))).det ≠ 0) (w z : Fin (M + 2) → ℝ) :
    (loopBlock (E.Q (mellinZeroExtend g x))).det * loopPair (E.Q (mellinZeroExtend g x)) w z =
      (∑ q : Fin M → Fin N, (∏ k, x (q k)) *
        ((of (Fin.cons (loopVec w) fun k => loopVec (u (q k)))).det *
          (of (Fin.cons (loopVec z) fun k => loopVec (u (q k)))).det)) / M.factorial := by
  have h1 : loopBlock (E.Q (mellinZeroExtend g x)) =
      ∑ i, x i • vecMulVec (loopVec (u i)) (loopVec (u i)) := by
    simp only [Q_extend, hu]
    refine Matrix.ext fun a c => ?_
    simp [loopBlock, loopVec, Matrix.sum_apply, vecMulVec_apply]
  have h2 : (M.factorial : ℝ) ≠ 0 := by exact_mod_cast M.factorial_ne_zero
  rw [eq_div_iff h2, ← factorial_mul_adjugate x (fun i => loopVec (u i)), ← h1, loopPair,
    Matrix.inv_def, Matrix.smul_mulVec, dotProduct_smul, Ring.inverse_eq_inv', smul_eq_mul,
    mul_inv_cancel_left₀ h, mul_comm]

/-- **The determinant times the pairing of a form with itself**, as a polynomial in the parameters
of the lines with coefficients that are not negative. -/
theorem det_mul_loopPair_self {M : ℕ} {E : GaussForm (M + 1) K} {g : Fin N ↪ Fin K}
    {u : Fin N → Fin (M + 2) → ℝ} (hu : ∀ i, E.B (g i) = vecMulVec (u i) (u i)) {x : Fin N → ℝ}
    (h : (loopBlock (E.Q (mellinZeroExtend g x))).det ≠ 0) (w : Fin (M + 2) → ℝ) :
    (loopBlock (E.Q (mellinZeroExtend g x))).det * loopPair (E.Q (mellinZeroExtend g x)) w w =
      (∑ q : Fin M → Fin N, (∏ k, x (q k)) *
        (of (Fin.cons (loopVec w) fun k => loopVec (u (q k)))).det ^ 2) / M.factorial := by
  simp only [det_mul_loopPair hu h, sq]

/-- **The bound of the factor of one numerator.** -/
theorem abs_insFac_le (hQ : (E.Q y).IsSymm) (h : (loopBlock (E.Q y)).PosDef) (hd : 0 ≤ d) (m : ℝ)
    (w w' : Fin (L + 1) → ℝ) : |E.insFac d s m w w' y| ≤
      |m| + d / 2 * (√(loopPair (E.Q y) w w) * √(loopPair (E.Q y) w' w')) +
        |s| * (|centerVal (E.Q y) w| * |centerVal (E.Q y) w'|) := by
  rw [insFac]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add_right ?_ _)) ?_)
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ d / 2)]
    exact mul_le_mul_of_nonneg_left (abs_loopPair_le hQ h w w') (by positivity)
  · rw [abs_mul, abs_mul]

/-- **The bound of the pairings between two numerators.** -/
theorem abs_insCross_le (hQ : (E.Q y).IsSymm) (h : (loopBlock (E.Q y)).PosDef) (hd : 0 ≤ d)
    (w w' z z' : Fin (L + 1) → ℝ) :
    |E.insCross d s w w' z z' y| ≤
      d / 2 * (√(loopPair (E.Q y) w w) * √(loopPair (E.Q y) w' w') *
        (√(loopPair (E.Q y) z z) * √(loopPair (E.Q y) z' z'))) +
      |s| / 2 * ((√(loopPair (E.Q y) w w) * |centerVal (E.Q y) w'| +
          √(loopPair (E.Q y) w' w') * |centerVal (E.Q y) w|) *
        (√(loopPair (E.Q y) z z) * |centerVal (E.Q y) z'| +
          √(loopPair (E.Q y) z' z') * |centerVal (E.Q y) z|)) := by
  have hp := abs_loopPair_le hQ h
  have hm {u₁ u₂ v₁ v₂ : Fin (L + 1) → ℝ} : |loopPair (E.Q y) u₁ v₁ * loopPair (E.Q y) u₂ v₂| ≤
      √(loopPair (E.Q y) u₁ u₁) * √(loopPair (E.Q y) v₁ v₁) *
        (√(loopPair (E.Q y) u₂ u₂) * √(loopPair (E.Q y) v₂ v₂)) := by
    rw [abs_mul]
    exact mul_le_mul (hp _ _) (hp _ _) (abs_nonneg _) (by positivity)
  have hq (u v t t' : Fin (L + 1) → ℝ) :
      |loopPair (E.Q y) u v * centerVal (E.Q y) t * centerVal (E.Q y) t'| ≤
        √(loopPair (E.Q y) u u) * √(loopPair (E.Q y) v v) * |centerVal (E.Q y) t| *
          |centerVal (E.Q y) t'| := by
    rw [abs_mul, abs_mul]
    gcongr
    exact hp _ _
  have h1 := (abs_add_le _ _).trans
    (add_le_add (hm (u₁ := w) (v₁ := z) (u₂ := z') (v₂ := w'))
      (hm (u₁ := w) (v₁ := z') (u₂ := z) (v₂ := w')))
  have h2 := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    (hq w z z' w') (hq w z' z w'))) ((abs_add_le _ _).trans (add_le_add
      (hq w' z z' w) (hq w' z' z w))))
  have e : E.insCross d s w w' z z' y = d / 4 * (loopPair (E.Q y) w z * loopPair (E.Q y) z' w' +
      loopPair (E.Q y) w z' * loopPair (E.Q y) z w') + s / 2 *
      (loopPair (E.Q y) w z * centerVal (E.Q y) z' * centerVal (E.Q y) w' +
        loopPair (E.Q y) w z' * centerVal (E.Q y) z * centerVal (E.Q y) w' +
        (loopPair (E.Q y) w' z * centerVal (E.Q y) z' * centerVal (E.Q y) w +
          loopPair (E.Q y) w' z' * centerVal (E.Q y) z * centerVal (E.Q y) w)) := by
    rw [insCross]
    ring
  have h4 : |s / 2| = |s| / 2 := by rw [abs_div, abs_two]
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, h4, abs_of_nonneg (by positivity : 0 ≤ d / 4)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
    (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_
  ring

end GaussForm

end QED.DimReg
