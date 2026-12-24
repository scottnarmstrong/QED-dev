/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jDefs
public import QED.ThreeLoopE.SetEF3jLiftSound
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Parametric derivatives of the Gaussian integral of f3j

In the partial sums of the loop momenta the quadratic form has the matrix `jq` and the linear form
the vector `jb`. The mean and the half covariance (`jState`) and the logarithm of the Gaussian
integral have polynomial derivatives in the state. These are the operators of
`QED/ThreeLoopE/SetEF3jLiftCheck.lean`.
-/

public section

namespace QED.ThreeLoopE.SetEF3j

open QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector

/-! ### The state -/

/-- The nine loop momenta in terms of the partial sums `k₁, k₁ + k₂, k₁ + k₂ + k₃`. -/
@[expose] def jQ : Fin 9 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![-1, 1, 0], ![0, -1, 1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
    ![0, 1, 0], ![1, -1, 1], ![-1, 0, 1]]

/-- The matrix of the quadratic form in the partial sums. -/
@[expose] def jq (a b : Fin 3) (β : Fin 9 → ℝ) : ℝ := ∑ i, β i * (jQ i a * jQ i b)

/-- The vector of the linear form in the partial sums. -/
@[expose] def jb (a : Fin 3) (β : Fin 9 → ℝ) : ℝ := ∑ i, β i * (jExt i * jQ i a)

/-- The adjugate of a symmetric matrix, by the six entries `11, 12, 13, 22, 23, 33`. -/
@[expose] def jAdj (q : Fin 3 → Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![q 1 1 * q 2 2 - q 1 2 * q 1 2, q 0 2 * q 1 2 - q 0 1 * q 2 2, q 0 1 * q 1 2 - q 0 2 * q 1 1,
    q 0 0 * q 2 2 - q 0 2 * q 0 2, q 0 1 * q 0 2 - q 0 0 * q 1 2, q 0 0 * q 1 1 - q 0 1 * q 0 1]

/-- The determinant of a symmetric matrix. -/
@[expose] def jDet (q : Fin 3 → Fin 3 → ℝ) : ℝ :=
  q 0 0 * jAdj q 0 + q 0 1 * jAdj q 1 + q 0 2 * jAdj q 2

/-- The numerators of the three coefficients of the mean. -/
@[expose] def jNum (q : Fin 3 → Fin 3 → ℝ) (b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![jAdj q 0 * b 0 + jAdj q 1 * b 1 + jAdj q 2 * b 2,
    jAdj q 1 * b 0 + jAdj q 3 * b 1 + jAdj q 4 * b 2,
    jAdj q 2 * b 0 + jAdj q 4 * b 1 + jAdj q 5 * b 2]

/-- One minus the mean and half of the covariance, as functions of the two forms. -/
@[expose] noncomputable def jSt (q : Fin 3 → Fin 3 → ℝ) (b : Fin 3 → ℝ) : Fin 9 → ℝ :=
  ![1 - jNum q b 0 / jDet q, 1 - jNum q b 1 / jDet q, 1 - jNum q b 2 / jDet q,
    jAdj q 0 / (2 * jDet q), jAdj q 1 / (2 * jDet q), jAdj q 2 / (2 * jDet q),
    jAdj q 3 / (2 * jDet q), jAdj q 4 / (2 * jDet q), jAdj q 5 / (2 * jDet q)]

/-- The state at a parameter point. -/
@[expose] noncomputable def jState (β : Fin 9 → ℝ) : Fin 9 → ℝ :=
  jSt (fun a b => jq a b β) fun a => jb a β

theorem jU9_eq (β : Fin 9 → ℝ) : jU9 β = jDet fun a b => jq a b β := by
  simp only [jU9, Matrix.det_fin_three, jMat, Matrix.of_apply, jDet, jAdj, jq,
    Fin.sum_univ_castSucc, Fin.sum_univ_zero, jLine, jQ]
  simp [Fin.castSucc, Fin.last]
  ring

theorem jF9_eq (β : Fin 9 → ℝ) : jF9 β =
    ∑ a, jb a β * jNum (fun a b => jq a b β) (fun a => jb a β) a := by
  simp only [jF9, Matrix.adjugate_fin_three, jMat, Matrix.of_apply, jNum, jAdj, jq, jb, jVec,
    Fin.sum_univ_castSucc, Fin.sum_univ_zero, jLine, jQ, jExt, dotProduct, Matrix.mulVec]
  simp [Fin.castSucc, Fin.last]
  ring

/-! ### Derivatives along a line -/

/-- `C v` for the half covariance `C` of the state `x`. -/
@[expose] def jCv (v : Fin 3 → ℝ) (x : Fin 9 → ℝ) : Fin 3 → ℝ :=
  ![v 0 * x 3 + v 1 * x 4 + v 2 * x 5, v 0 * x 4 + v 1 * x 6 + v 2 * x 7,
    v 0 * x 5 + v 1 * x 7 + v 2 * x 8]

/-- `Σ v - e - v · r`. -/
@[expose] def jEv (v : Fin 3 → ℝ) (e : ℝ) (x : Fin 9 → ℝ) : ℝ :=
  v 0 * (1 - x 0) + v 1 * (1 - x 1) + v 2 * (1 - x 2) - e

/-- The derivative of the state in the direction of a line `v` with external coefficient `e`. -/
@[expose] def jDst (v : Fin 3 → ℝ) (e : ℝ) (x : Fin 9 → ℝ) : Fin 9 → ℝ :=
  ![2 * jCv v x 0 * jEv v e x, 2 * jCv v x 1 * jEv v e x, 2 * jCv v x 2 * jEv v e x,
    -2 * jCv v x 0 * jCv v x 0, -2 * jCv v x 0 * jCv v x 1, -2 * jCv v x 0 * jCv v x 2,
    -2 * jCv v x 1 * jCv v x 1, -2 * jCv v x 1 * jCv v x 2, -2 * jCv v x 2 * jCv v x 2]

/-- The coefficient of `d` in minus the logarithmic derivative of the Gaussian integral. -/
@[expose] def jMA (v : Fin 3 → ℝ) (x : Fin 9 → ℝ) : ℝ :=
  v 0 * jCv v x 0 + v 1 * jCv v x 1 + v 2 * jCv v x 2

/-- The remaining part of minus the logarithmic derivative of the Gaussian integral. -/
@[expose] def jMB (v : Fin 3 → ℝ) (e : ℝ) (x : Fin 9 → ℝ) : ℝ := e ^ 2 - jEv v e x ^ 2

section Line

variable {q : ℝ → Fin 3 → Fin 3 → ℝ} {b : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {e t : ℝ}

private theorem mul_sub_mul {f g h k : ℝ → ℝ} {f' g' h' k' : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) (hk : HasDerivAt k k' t) :
    HasDerivAt (fun u => f u * g u - h u * k u)
      (f' * g t + f t * g' - (h' * k t + h t * k')) t :=
  (hf.fun_mul hg).fun_sub (hh.fun_mul hk)

private theorem three_mul {f g h k l m : ℝ → ℝ} {f' g' h' k' l' m' : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) (hk : HasDerivAt k k' t)
    (hl : HasDerivAt l l' t) (hm : HasDerivAt m m' t) :
    HasDerivAt (fun u => f u * g u + h u * k u + l u * m u)
      (f' * g t + f t * g' + (h' * k t + h t * k') + (l' * m t + l t * m')) t :=
  ((hf.fun_mul hg).fun_add (hh.fun_mul hk)).fun_add (hl.fun_mul hm)

/-- The derivative of the adjugate. -/
private def dAdj (q : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![v 1 * v 1 * q 2 2 + q 1 1 * (v 2 * v 2) - (v 1 * v 2 * q 1 2 + q 1 2 * (v 1 * v 2)),
    v 0 * v 2 * q 1 2 + q 0 2 * (v 1 * v 2) - (v 0 * v 1 * q 2 2 + q 0 1 * (v 2 * v 2)),
    v 0 * v 1 * q 1 2 + q 0 1 * (v 1 * v 2) - (v 0 * v 2 * q 1 1 + q 0 2 * (v 1 * v 1)),
    v 0 * v 0 * q 2 2 + q 0 0 * (v 2 * v 2) - (v 0 * v 2 * q 0 2 + q 0 2 * (v 0 * v 2)),
    v 0 * v 1 * q 0 2 + q 0 1 * (v 0 * v 2) - (v 0 * v 0 * q 1 2 + q 0 0 * (v 1 * v 2)),
    v 0 * v 0 * q 1 1 + q 0 0 * (v 1 * v 1) - (v 0 * v 1 * q 0 1 + q 0 1 * (v 0 * v 1))]

variable (hq : ∀ a b, HasDerivAt (fun u => q u a b) (v a * v b) t)
  (hb : ∀ a, HasDerivAt (fun u => b u a) (e * v a) t)

include hq in
private theorem hasDerivAt_adj (i : Fin 6) :
    HasDerivAt (fun u => jAdj (q u) i) (dAdj (q t) v i) t := by
  fin_cases i
  · exact mul_sub_mul (hq 1 1) (hq 2 2) (hq 1 2) (hq 1 2)
  · exact mul_sub_mul (hq 0 2) (hq 1 2) (hq 0 1) (hq 2 2)
  · exact mul_sub_mul (hq 0 1) (hq 1 2) (hq 0 2) (hq 1 1)
  · exact mul_sub_mul (hq 0 0) (hq 2 2) (hq 0 2) (hq 0 2)
  · exact mul_sub_mul (hq 0 1) (hq 0 2) (hq 0 0) (hq 1 2)
  · exact mul_sub_mul (hq 0 0) (hq 1 1) (hq 0 1) (hq 0 1)

/-- `v · adj v`. -/
private def dDet (q : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) : ℝ :=
  v 0 * v 0 * jAdj q 0 + 2 * (v 0 * v 1) * jAdj q 1 + 2 * (v 0 * v 2) * jAdj q 2 +
    v 1 * v 1 * jAdj q 3 + 2 * (v 1 * v 2) * jAdj q 4 + v 2 * v 2 * jAdj q 5

include hq in
private theorem hasDerivAt_det : HasDerivAt (fun u => jDet (q u)) (dDet (q t) v) t := by
  refine (three_mul (hq 0 0) (hasDerivAt_adj hq 0) (hq 0 1) (hasDerivAt_adj hq 1) (hq 0 2)
    (hasDerivAt_adj hq 2)).congr_deriv ?_
  simp only [dAdj, dDet, jAdj, Matrix.cons_val]
  ring

include hq in
private theorem hasDerivAt_cov (h0 : jDet (q t) ≠ 0) (i : Fin 6) :
    HasDerivAt (fun u => jAdj (q u) i / (2 * jDet (q u)))
      ((dAdj (q t) v i * jDet (q t) - jAdj (q t) i * dDet (q t) v) / (2 * jDet (q t) ^ 2)) t := by
  refine ((hasDerivAt_adj hq i).fun_div ((hasDerivAt_det hq).const_mul 2)
    (by simpa using h0)).congr_deriv ?_
  field_simp

/-- The derivative of the numerators of the mean. -/
private def dNum (q : Fin 3 → Fin 3 → ℝ) (b v : Fin 3 → ℝ) (e : ℝ) : Fin 3 → ℝ :=
  ![dAdj q v 0 * b 0 + jAdj q 0 * (e * v 0) + (dAdj q v 1 * b 1 + jAdj q 1 * (e * v 1)) +
      (dAdj q v 2 * b 2 + jAdj q 2 * (e * v 2)),
    dAdj q v 1 * b 0 + jAdj q 1 * (e * v 0) + (dAdj q v 3 * b 1 + jAdj q 3 * (e * v 1)) +
      (dAdj q v 4 * b 2 + jAdj q 4 * (e * v 2)),
    dAdj q v 2 * b 0 + jAdj q 2 * (e * v 0) + (dAdj q v 4 * b 1 + jAdj q 4 * (e * v 1)) +
      (dAdj q v 5 * b 2 + jAdj q 5 * (e * v 2))]

include hq hb in
private theorem hasDerivAt_num (i : Fin 3) :
    HasDerivAt (fun u => jNum (q u) (b u) i) (dNum (q t) (b t) v e i) t := by
  have h := hasDerivAt_adj hq
  fin_cases i
  · exact three_mul (h 0) (hb 0) (h 1) (hb 1) (h 2) (hb 2)
  · exact three_mul (h 1) (hb 0) (h 3) (hb 1) (h 4) (hb 2)
  · exact three_mul (h 2) (hb 0) (h 4) (hb 1) (h 5) (hb 2)

include hq hb in
private theorem hasDerivAt_mean (h0 : jDet (q t) ≠ 0) (i : Fin 3) :
    HasDerivAt (fun u => jNum (q u) (b u) i / jDet (q u))
      ((dNum (q t) (b t) v e i * jDet (q t) - jNum (q t) (b t) i * dDet (q t) v) /
        jDet (q t) ^ 2) t :=
  (hasDerivAt_num hq hb i).fun_div (hasDerivAt_det hq) h0

include hq hb in
/-- **The derivative of the state.** -/
theorem hasDerivAt_jSt (h0 : jDet (q t) ≠ 0) (s : Fin 9) :
    HasDerivAt (fun u => jSt (q u) (b u) s) (jDst v e (jSt (q t) (b t)) s) t := by
  have hm := hasDerivAt_mean hq hb h0
  have hc := hasDerivAt_cov hq h0
  fin_cases s
  · refine ((hm 0).const_sub 1).congr_deriv ?_
    simp only [jDst, jSt, jCv, jEv, jNum, dNum, Matrix.cons_val, Fin.zero_eta]
    field_simp
    simp only [dDet, dAdj, jDet, jAdj, Matrix.cons_val]
    ring
  · refine ((hm 1).const_sub 1).congr_deriv ?_
    simp only [jDst, jSt, jCv, jEv, jNum, dNum, Matrix.cons_val, Fin.mk_one]
    field_simp
    simp only [dDet, dAdj, jDet, jAdj, Matrix.cons_val]
    ring
  · refine ((hm 2).const_sub 1).congr_deriv ?_
    simp only [jDst, jSt, jCv, jEv, jNum, dNum, Matrix.cons_val, Fin.reduceFinMk]
    field_simp
    simp only [dDet, dAdj, jDet, jAdj, Matrix.cons_val]
    ring
  · refine (hc 0).congr_deriv ?_
    simp only [jDst, jSt, jCv, Matrix.cons_val, Fin.reduceFinMk]
    field_simp
    simp only [dDet, dAdj, jDet, jAdj, Matrix.cons_val]
    ring
  · refine (hc 1).congr_deriv ?_
    simp only [jDst, jSt, jCv, Matrix.cons_val, Fin.reduceFinMk]
    field_simp
    simp only [dDet, dAdj, jDet, jAdj, Matrix.cons_val]
    ring
  · refine (hc 2).congr_deriv ?_
    simp only [jDst, jSt, jCv, Matrix.cons_val, Fin.reduceFinMk]
    field_simp
    simp only [dDet, dAdj, jDet, jAdj, Matrix.cons_val]
    ring
  · refine (hc 3).congr_deriv ?_
    simp only [jDst, jSt, jCv, Matrix.cons_val, Fin.reduceFinMk]
    field_simp
    simp only [dDet, dAdj, jDet, jAdj, Matrix.cons_val]
    ring
  · refine (hc 4).congr_deriv ?_
    simp only [jDst, jSt, jCv, Matrix.cons_val, Fin.reduceFinMk]
    field_simp
    simp only [dDet, dAdj, jDet, jAdj, Matrix.cons_val]
    ring
  · refine (hc 5).congr_deriv ?_
    simp only [jDst, jSt, jCv, Matrix.cons_val, Fin.reduceFinMk]
    field_simp
    simp only [dDet, dAdj, jDet, jAdj, Matrix.cons_val]
    ring

/-- The Gaussian integral in terms of the two forms. -/
@[expose] noncomputable def jG (d : ℂ) (q : Fin 3 → Fin 3 → ℝ) (b : Fin 3 → ℝ) : ℂ :=
  (jDet q : ℂ) ^ (-d / 2) * (Real.exp (-((∑ a, b a * jNum q b a) / jDet q)) : ℂ)

include hq hb in
/-- **The logarithmic derivative of the Gaussian integral.** -/
theorem hasDerivAt_jG (d : ℂ) (h0 : 0 < jDet (q t)) :
    HasDerivAt (fun u => jG d (q u) (b u)) (-(jG d (q t) (b t) *
      (d * jMA v (jSt (q t) (b t)) + jMB v e (jSt (q t) (b t)) : ℂ))) t := by
  have hU := hasDerivAt_det hq
  have h1 : HasDerivAt (fun u => (∑ a, b u a * jNum (q u) (b u) a) / jDet (q u))
      (jMB v e (jSt (q t) (b t))) t := by
    have h2 := (three_mul (hb 0) (hasDerivAt_num hq hb 0) (hb 1) (hasDerivAt_num hq hb 1) (hb 2)
      (hasDerivAt_num hq hb 2)).fun_div hU h0.ne'
    simp only [Fin.sum_univ_three]
    refine h2.congr_deriv ?_
    have h0' := h0.ne'
    simp only [jMB, jEv, jSt, jNum, dNum, Matrix.cons_val]
    field_simp
    simp only [dDet, dAdj, jDet, jAdj, Matrix.cons_val]
    ring
  have h3 : HasDerivAt (fun u => ((jDet (q u) : ℝ) : ℂ) ^ (-d / 2))
      (-(((jDet (q t) : ℝ) : ℂ) ^ (-d / 2) * (d * jMA v (jSt (q t) (b t))))) t := by
    have hz : ((jDet (q t) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    have h4 := (hasDerivAt_id' (((jDet (q t) : ℝ) : ℂ))).cpow_const (c := -d / 2)
      (Complex.ofReal_mem_slitPlane.2 h0)
    refine (h4.comp t hU.ofReal_comp).congr_deriv ?_
    have h5 : dDet (q t) v = 2 * jDet (q t) * jMA v (jSt (q t) (b t)) := by
      have h0' := h0.ne'
      simp only [jMA, jCv, jSt, dDet, Matrix.cons_val]
      field_simp
      ring
    rw [h5, Complex.cpow_sub _ _ hz, Complex.cpow_one]
    push_cast
    field_simp
  have h6 := h3.fun_mul (h1.fun_neg.exp.ofReal_comp)
  refine h6.congr_deriv ?_
  simp only [jG]
  push_cast
  ring

end Line

/-! ### Coordinate lines -/

theorem hasDerivAt_update_sum (β : Fin 9 → ℝ) (i : Fin 9) (c : Fin 9 → ℝ) :
    HasDerivAt (fun u => ∑ j, Function.update β i u j * c j) (c i) (β i) := by
  have h : ∀ j, HasDerivAt (fun u => Function.update β i u j * c j) (if j = i then c j else 0)
      (β i) := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simpa using (hasDerivAt_id (β j)).mul_const (c j)
    · simpa [Function.update_of_ne hj, hj] using hasDerivAt_const (β i) (β j * c j)
  simpa using HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => h j

theorem hasDerivAt_jState (β : Fin 9 → ℝ) (i : Fin 9) (h0 : jU9 β ≠ 0) (s : Fin 9) :
    HasDerivAt (fun u => jState (Function.update β i u) s)
      (jDst (jQ i) (jExt i) (jState β) s) (β i) := by
  have h := hasDerivAt_jSt (q := fun u a b => jq a b (Function.update β i u))
    (b := fun u a => jb a (Function.update β i u)) (v := jQ i) (e := jExt i) (t := β i)
    (fun a b => hasDerivAt_update_sum β i fun i => jQ i a * jQ i b)
    (fun a => hasDerivAt_update_sum β i fun i => jExt i * jQ i a)
  simp only [Function.update_eq_self, ← jU9_eq] at h
  exact h h0 s

theorem jGauss_eq (d : ℂ) (β : Fin 9 → ℝ) :
    jGauss d β = jG d (fun a b => jq a b β) fun a => jb a β := by
  rw [jGauss, jG, jU9_eq, jF9_eq]

theorem hasDerivAt_jGauss (d : ℂ) (β : Fin 9 → ℝ) (i : Fin 9) (h0 : 0 < jU9 β) :
    HasDerivAt (fun u => jGauss d (Function.update β i u)) (-(jGauss d β *
      (d * jMA (jQ i) (jState β) + jMB (jQ i) (jExt i) (jState β) : ℂ))) (β i) := by
  have h := hasDerivAt_jG (q := fun u a b => jq a b (Function.update β i u))
    (b := fun u a => jb a (Function.update β i u)) (v := jQ i) (e := jExt i) (t := β i)
    (fun a b => hasDerivAt_update_sum β i fun i => jQ i a * jQ i b)
    (fun a => hasDerivAt_update_sum β i fun i => jExt i * jQ i a) d
  simp only [Function.update_eq_self, ← jU9_eq] at h
  simp only [jGauss_eq]
  exact h h0

end QED.ThreeLoopE.SetEF3j
