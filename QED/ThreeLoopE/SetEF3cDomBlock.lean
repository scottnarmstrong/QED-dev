/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block coordinates of f3c

The quadratic form of f3c is diagonalised in the order `k₂, k₃, k₁`. This gives the core
`V = α₁ + α₄ + α₅ + α₆`, the second block `W = c₂ + c₇` and the last one `T = b₀ + b₃`, where
`c₂ - α₂`, `c₇ - α₇`, `b₀ - α₀` and `b₃ - α₃` are nonnegative functions of the inner parameters.
Then `U = V W T`, `F / U = S ² / V + W y ² + T z ²`, and the means and covariances are simple
functions of `V`, `W`, `T`, `y = c₇ / W`, `z = b₃ / T` and of the fractions of the core.
-/

public section

namespace QED.ThreeLoopE.SetEF3c

variable {α : Fin 8 → ℝ}

/-- The sum of the core parameters. -/
@[expose] noncomputable def bV (α : Fin 8 → ℝ) : ℝ := α 1 + (α 4 + (α 5 + α 6))

/-- The shifted parameters of the second block. -/
@[expose] noncomputable def bC2 (α : Fin 8 → ℝ) : ℝ := α 2 + α 4 * (α 5 + α 6) / bV α

/-- The shifted electron parameter of the second block. -/
@[expose] noncomputable def bC7 (α : Fin 8 → ℝ) : ℝ := α 7 + α 1 * (α 5 + α 6) / bV α

/-- The parameter sum of the second block. -/
@[expose] noncomputable def bW (α : Fin 8 → ℝ) : ℝ := bC2 α + bC7 α

/-- The coupling of the last block to the second one. -/
@[expose] noncomputable def bG (α : Fin 8 → ℝ) : ℝ := (α 4 * α 6 - α 1 * α 5) / (bV α * bW α)

/-- The shift of `α₀`. -/
@[expose] noncomputable def bS0 (α : Fin 8 → ℝ) : ℝ := α 5 * α 6 / bV α +
  ((α 2 + α 4 * α 5 / bV α) * (α 4 * α 6 / bV α) + (α 7 + α 1 * α 6 / bV α) * (α 1 * α 5 / bV α) +
    2 * (α 1 * α 5 / bV α) * (α 4 * α 6 / bV α)) / bW α

/-- The shift of `α₃`. -/
@[expose] noncomputable def bS3 (α : Fin 8 → ℝ) : ℝ := α 1 * α 4 / bV α +
  ((α 2 + α 4 * α 5 / bV α) * (α 1 * α 5 / bV α) + (α 7 + α 1 * α 6 / bV α) * (α 4 * α 6 / bV α) +
    2 * (α 1 * α 5 / bV α) * (α 4 * α 6 / bV α)) / bW α

/-- The parameter sum of the last block. -/
@[expose] noncomputable def bT (α : Fin 8 → ℝ) : ℝ := (α 0 + bS0 α) + (α 3 + bS3 α)

/-- The electron fraction of the second block. -/
@[expose] noncomputable def bY (α : Fin 8 → ℝ) : ℝ := bC7 α / bW α

/-- The electron fraction of the last block. -/
@[expose] noncomputable def bZ (α : Fin 8 → ℝ) : ℝ := (α 3 + bS3 α) / bT α

/-- The fraction of the lines `4` and `5` of the core. -/
@[expose] noncomputable def bR (α : Fin 8 → ℝ) : ℝ := (α 4 + α 5) / bV α

/-- The fraction of the lines `5` and `6` of the core. -/
@[expose] noncomputable def bQ (α : Fin 8 → ℝ) : ℝ := (α 5 + α 6) / bV α

section Pos

variable (h : ∀ i, 0 < α i)
include h

theorem bV_pos : 0 < bV α := by
  have := h 1; have := h 4; have := h 5; have := h 6; unfold bV; positivity

theorem bC2_pos : 0 < bC2 α := by
  have := h 2; have := h 4; have := h 5; have := h 6; have := bV_pos h; unfold bC2; positivity

theorem bC7_pos : 0 < bC7 α := by
  have := h 7; have := h 1; have := h 5; have := h 6; have := bV_pos h; unfold bC7; positivity

theorem bW_pos : 0 < bW α := add_pos (bC2_pos h) (bC7_pos h)

theorem bS0_pos : 0 < bS0 α := by
  have := h 1; have := h 2; have := h 4; have := h 5; have := h 6; have := h 7
  have := bV_pos h; have := bW_pos h; unfold bS0; positivity

theorem bS3_pos : 0 < bS3 α := by
  have := h 1; have := h 2; have := h 4; have := h 5; have := h 6; have := h 7
  have := bV_pos h; have := bW_pos h; unfold bS3; positivity

theorem bT_pos : 0 < bT α :=
  add_pos (add_pos (h 0) (bS0_pos h)) (add_pos (h 3) (bS3_pos h))

/-- The two inner blocks give the first Symanzik polynomial of the block `P`. -/
theorem bVW : bV α * bW α = cUP α := by
  have hV := (bV_pos h).ne'
  have e : bV α * bW α = bV α * (α 2 + α 7) + (α 1 + α 4) * (α 5 + α 6) := by
    unfold bW bC2 bC7; field_simp; ring
  rw [e]; unfold cUP bV; ring

theorem bS0_mul : bV α * bS0 α * cUP α = α 5 * α 6 * cUP α +
    ((α 2 * bV α + α 4 * α 5) * (α 4 * α 6) + (α 7 * bV α + α 1 * α 6) * (α 1 * α 5) +
      2 * (α 1 * α 5) * (α 4 * α 6)) := by
  have hV := (bV_pos h).ne'; have hW := (bW_pos h).ne'
  rw [← bVW h]; unfold bS0; field_simp

theorem bS3_mul : bV α * bS3 α * cUP α = α 1 * α 4 * cUP α +
    ((α 2 * bV α + α 4 * α 5) * (α 1 * α 5) + (α 7 * bV α + α 1 * α 6) * (α 4 * α 6) +
      2 * (α 1 * α 5) * (α 4 * α 6)) := by
  have hV := (bV_pos h).ne'; have hW := (bW_pos h).ne'
  rw [← bVW h]; unfold bS3; field_simp

/-- **The first Symanzik polynomial is the product of the three block sums.** -/
theorem cU_eq_VWT : cU α = bV α * bW α * bT α := by
  have hV := (bV_pos h).ne'
  refine mul_left_cancel₀ hV ?_
  have h0 := bS0_mul h; have h3 := bS3_mul h
  rw [bVW h, bT]
  have e : bV α * (cUP α * (α 0 + bS0 α + (α 3 + bS3 α))) = bV α * cUP α * (α 0 + α 3) +
      (bV α * bS0 α * cUP α + bV α * bS3 α * cUP α) := by ring
  rw [e, h0, h3]; unfold cU cUP bV; ring

/-! ### Means -/

theorem bT_mul : cUP α * bT α = cU α := by rw [cU_eq_VWT h, bVW h]

theorem bG_mul : cUP α * bG α = α 4 * α 6 - α 1 * α 5 := by
  have hV := (bV_pos h).ne'; have hW := (bW_pos h).ne'
  rw [← bVW h]; unfold bG; field_simp

theorem bZ_mul : cU α * bZ α = cUP α * (α 3 + bS3 α) := by
  have hT := (bT_pos h).ne'
  rw [← bT_mul h]; unfold bZ; field_simp

theorem bY_mul : cUP α * bY α = bV α * α 7 + α 1 * (α 5 + α 6) := by
  have hV := (bV_pos h).ne'; have hW := (bW_pos h).ne'
  rw [← bVW h]; unfold bY bC7; field_simp

/-- The mean of `k₁`. -/
theorem cS_zero : cS α 0 = bZ α := by
  have hU := (cU_pos h).ne'; have hV := (bV_pos h).ne'
  rw [cS, div_eq_iff hU, mul_comm, bZ_mul h]
  refine mul_left_cancel₀ hV ?_
  have e : bV α * (cUP α * (α 3 + bS3 α)) = bV α * cUP α * α 3 + bV α * bS3 α * cUP α := by ring
  rw [e, bS3_mul h]
  simp [cMat, cVec, Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  unfold cUP bV; ring

/-- The mean of `k₃`. -/
theorem cS_two : cS α 2 = bY α + bG α * bZ α := by
  have hU := (cU_pos h).ne'; have hP := (cUP_pos h).ne'
  have hM := congrFun (cMat_mulVec_cS hU)
  have h1 := hM 1; have h2 := hM 2
  have hV := (bV_pos h).ne'
  simp [cMat, cVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1 h2
  rw [cS_zero h] at h1 h2
  refine mul_left_cancel₀ hP ?_
  rw [mul_add, ← mul_assoc, bY_mul h, bG_mul h]
  unfold cUP bV
  linear_combination (α 1 + α 4 + α 5 + α 6) * h2 - (α 5 + α 6) * h1

/-- The mean of `k₂`. -/
theorem cS_one : cS α 1 = (α 4 + α 5 + α 6) / bV α - bR α * cS α 0 - bQ α * cS α 2 := by
  have hU := (cU_pos h).ne'
  have h1 := congrFun (cMat_mulVec_cS hU) 1
  have hV := (bV_pos h).ne'
  simp [cMat, cVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1
  unfold bR bQ
  field_simp
  unfold bV
  linear_combination h1

/-- The shift of `α₃` in terms of the electron fraction of the second block. -/
theorem bS3_eq : bV α * bS3 α =
    α 1 * α 4 + (α 1 * α 5 * (1 - bY α) + α 4 * α 6 * bY α) := by
  have hW := (bW_pos h).ne'; have hV := (bV_pos h).ne'
  have e2 : bW α * bY α = bC7 α := by unfold bY; field_simp
  have e2' : bW α * (1 - bY α) = bC2 α := by rw [mul_sub, e2]; unfold bW; ring
  refine mul_left_cancel₀ hW ?_
  have r : bW α * (α 1 * α 4 + (α 1 * α 5 * (1 - bY α) + α 4 * α 6 * bY α)) =
      bW α * (α 1 * α 4) + α 1 * α 5 * (bW α * (1 - bY α)) + α 4 * α 6 * (bW α * bY α) := by ring
  rw [r, e2, e2']
  unfold bS3 bC2 bC7
  field_simp
  ring

/-- The shift of `α₀` in terms of the electron fraction of the second block. -/
theorem bS0_eq : bV α * bS0 α + bV α * bS3 α =
    α 5 * α 6 + α 1 * α 4 + α 1 * α 5 + α 4 * α 6 - (α 4 * α 6 - α 1 * α 5) * bG α := by
  have hW := (bW_pos h).ne'; have hV := (bV_pos h).ne'
  refine mul_left_cancel₀ hV (mul_left_cancel₀ hW ?_)
  have r : bW α * (bV α * (α 5 * α 6 + α 1 * α 4 + α 1 * α 5 + α 4 * α 6 -
      (α 4 * α 6 - α 1 * α 5) * bG α)) =
      bV α * bW α * (α 5 * α 6 + α 1 * α 4 + α 1 * α 5 + α 4 * α 6) -
        (α 4 * α 6 - α 1 * α 5) * (bV α * bW α * bG α) := by ring
  have l : bW α * (bV α * (bV α * bS0 α + bV α * bS3 α)) =
      bV α * bS0 α * (bV α * bW α) + bV α * bS3 α * (bV α * bW α) := by ring
  rw [r, l, bVW h, bS0_mul h, bS3_mul h, bG_mul h]
  unfold cUP bV; ring

/-- **The exponent in block coordinates.** -/
theorem cF_div_cU_eq : cF α / cU α = (α 4 + (α 5 + α 6)) ^ 2 / bV α + bW α * bY α ^ 2 +
    bT α * bZ α ^ 2 := by
  have hT := (bT_pos h).ne'; have hW := (bW_pos h).ne'; have hV := (bV_pos h).ne'
  have e1 : bT α * bZ α = α 3 + bS3 α := by unfold bZ; field_simp
  have e2 : bW α * bY α = bC7 α := by unfold bY; field_simp
  have e3 : bV α * (bW α * bG α) = α 4 * α 6 - α 1 * α 5 := by unfold bG; field_simp
  have e4 := bS3_eq h
  have e5 : bV α * bC7 α = bV α * α 7 + α 1 * (α 5 + α 6) := by unfold bC7; field_simp
  rw [cF_div_cU]
  simp only [Fin.sum_univ_three]
  rw [cS_one h, cS_two h, cS_zero h]
  simp only [cVec, Matrix.cons_val]
  have r : (α 4 + (α 5 + α 6)) ^ 2 / bV α + bW α * bY α ^ 2 + bT α * bZ α ^ 2 =
      (α 4 + (α 5 + α 6)) ^ 2 / bV α + bC7 α * bY α + (α 3 + bS3 α) * bZ α := by
    rw [← e1, ← e2]; ring
  have hR : bV α * bR α = α 4 + α 5 := by unfold bR; field_simp
  have hQ : bV α * bQ α = α 5 + α 6 := by unfold bQ; field_simp
  have hv : bV α = α 1 + (α 4 + (α 5 + α 6)) := rfl
  have hA : α 5 + α 6 + α 7 - (α 4 + (α 5 + α 6)) * bQ α = bC7 α := by
    refine mul_left_cancel₀ hV ?_
    linear_combination -(α 4 + (α 5 + α 6)) * hQ - e5 + (α 5 + α 6) * hv
  have hB : α 3 + α 4 + α 5 - (α 4 + (α 5 + α 6)) * bR α + bG α * bC7 α = α 3 + bS3 α := by
    refine mul_left_cancel₀ hV ?_
    linear_combination -(α 4 + (α 5 + α 6)) * hR - e4 + (α 4 + α 5) * hv + bY α * e3 -
      bV α * bG α * e2
  rw [r]
  linear_combination (bY α + bG α * bZ α) * hA + bZ α * hB

/-! ### Covariances -/

/-- The covariances solve the linear system of the quadratic form. -/
theorem cMat_mul_cC (j k : Fin 3) :
    ∑ i, cMat α j i * cC α i k = if j = k then 1 / 2 else 0 := by
  have hU := (cU_pos h).ne'
  have e := congrFun (congrFun (Matrix.mul_adjugate (cMat α)) j) k
  rw [Matrix.mul_apply, ← cU_eq_det, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at e
  have : ∑ i, cMat α j i * cC α i k = (∑ i, cMat α j i * (cMat α).adjugate i k) / (2 * cU α) := by
    simp only [cC, Fin.sum_univ_three]; ring
  rw [this, e]
  split_ifs
  · field_simp
  · simp

theorem cC_00 : cC α 0 0 = 1 / (2 * bT α) := by
  have hT := (bT_pos h).ne'; have hP := (cUP_pos h).ne'
  rw [cC, ← bT_mul h]
  have : (cMat α).adjugate 0 0 = cUP α := by
    simp [cMat, Matrix.adjugate_fin_three]; unfold cUP; ring
  rw [this]; field_simp

theorem cC_02 : cC α 0 2 = bG α / (2 * bT α) := by
  have hT := (bT_pos h).ne'; have hP := (cUP_pos h).ne'
  rw [cC, ← bT_mul h]
  have : (cMat α).adjugate 0 2 = cUP α * bG α := by
    rw [bG_mul h]; simp [cMat, Matrix.adjugate_fin_three]; ring
  rw [this]; field_simp

omit h in
theorem cC_symm (j k : Fin 3) : cC α j k = cC α k j := by
  unfold cC
  fin_cases j <;> fin_cases k <;> simp [cMat, Matrix.adjugate_fin_three] <;> ring

/-- The row of the core momentum. -/
theorem cC_one (k : Fin 3) : cC α 1 k =
    (if k = 1 then 1 / (2 * bV α) else 0) - bR α * cC α 0 k - bQ α * cC α 2 k := by
  have hV := (bV_pos h).ne'
  have e := cMat_mul_cC h 1 k
  simp only [cMat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val] at e
  unfold bR bQ
  rcases eq_or_ne k 1 with rfl | hk
  · simp only [ite_true] at e ⊢
    field_simp
    unfold bV
    linear_combination 2 * e
  · simp only [hk, hk.symm, ite_false] at e ⊢
    field_simp
    unfold bV
    linear_combination e

theorem cC_22 : cC α 2 2 = 1 / (2 * bW α) + bG α ^ 2 / (2 * bT α) := by
  have hV := (bV_pos h).ne'; have hW := (bW_pos h).ne'; have hP := (cUP_pos h).ne'
  have hT := (bT_pos h).ne'
  have e2 := cMat_mul_cC h 2 2
  have e1 := cMat_mul_cC h 1 2
  simp only [cMat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val] at e1 e2
  simp only [ite_true, show ((1 : Fin 3) = 2) = False by decide, ite_false, cC_02 h] at e1 e2
  refine mul_left_cancel₀ hP ?_
  have e3 : cUP α * (1 / (2 * bW α) + bG α ^ 2 / (2 * bT α)) =
      bV α / 2 + cUP α * bG α * (bG α / (2 * bT α)) := by
    rw [← bVW h]; field_simp
  rw [e3, bG_mul h]
  unfold cUP bV
  linear_combination (α 1 + α 4 + α 5 + α 6) * e2 - (α 5 + α 6) * e1

end Pos

end QED.ThreeLoopE.SetEF3c
