/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopWickRot
public import QED.Integration.LoopWickStein
public import QED.Integration.LoopWickSubstitution
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! Wick rotation of the energy integral at fixed spatial momentum. -/

public section

open Complex Matrix MeasureTheory MvPolynomial
open scoped Real

namespace QED.Integration.LoopWick

/-- The inverse power of the negative quadratic kernel in principal-branch form. -/
theorem inv_neg_quadratic_pow_eq_loopWick (q : ℝ) (z : ℂ) (n : ℕ) :
    ((-(q : ℂ) + z) ^ n)⁻¹ = (-1 : ℂ) ^ n * ((q : ℂ) + -z) ^ (-(n : ℂ)) := by
  rw [show -(q : ℂ) + z = -1 * ((q : ℂ) + -z) by ring, mul_pow, mul_inv, cpow_neg, cpow_natCast,
    ← inv_pow (-1 : ℂ)]
  norm_num

/-- Integrability of the polynomial energy slice under the energy power count. -/
theorem integrable_eval_mul_inv_neg_quadratic_loopWick {L n : ℕ}
    {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef) {z : ℂ} (hz : z.im < 0)
    (P : MvPolynomial (Fin L) ℂ) (hn : P.totalDegree + L < 2 * n) :
    Integrable (fun t : Fin L → ℝ => eval (fun r => (t r : ℂ)) P *
      ((-((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + z) ^ n)⁻¹) := by
  have hw : -z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simpa using hz.ne))
  have hs : ((P.totalDegree : ℝ) + Fintype.card (Fin L)) / 2 < (n : ℂ).re := by
    have hc : (P.totalDegree : ℝ) + L < 2 * (n : ℝ) := by exact_mod_cast hn
    simp only [Fintype.card_fin, natCast_re]
    linarith
  simpa only [inv_neg_quadratic_pow_eq_loopWick, mul_left_comm] using
    (integrable_eval_mul_quadratic_cpow_loopWick hA hw P hs).const_mul ((-1 : ℂ) ^ n)

/-- Integrability of the rotated polynomial energy slice. -/
theorem integrable_eval_I_mul_inv_quadratic_loopWick {L n : ℕ}
    {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef) {z : ℂ} (hz : z.im < 0)
    (P : MvPolynomial (Fin L) ℂ) (hn : P.totalDegree + L < 2 * n) :
    Integrable (fun t : Fin L → ℝ => eval (fun r => I * (t r : ℂ)) P *
      ((((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + z) ^ n)⁻¹) := by
  let R := scaleVariablesLoopWick I P
  have hR : R.totalDegree ≤ P.totalDegree :=
    totalDegree_eval₂Hom_le_loopWick P _ fun i =>
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])
  have hs : ((R.totalDegree : ℝ) + Fintype.card (Fin L)) / 2 < (n : ℂ).re := by
    have hc : R.totalDegree + L < 2 * n := by omega
    have hc' : (R.totalDegree : ℝ) + L < 2 * (n : ℝ) := by exact_mod_cast hc
    simp only [Fintype.card_fin, natCast_re]
    linarith
  have hw : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hz.ne)
  simpa only [R, eval_scaleVariables_loopWick, cpow_neg, cpow_natCast] using
    integrable_eval_mul_quadratic_cpow_loopWick hA hw R hs

private theorem energy_wick_of_degree_zero_loopWick {L n : ℕ}
    {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef) {z : ℂ} (hz : z.im < 0)
    (P : MvPolynomial (Fin L) ℂ) (hp : P.totalDegree = 0) (hn : L < 2 * n) :
    ∫ t : Fin L → ℝ, eval (fun r => (t r : ℂ)) P *
      ((-((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + z) ^ n)⁻¹ =
    I ^ L * ∫ t : Fin L → ℝ, eval (fun r => I * (t r : ℂ)) P *
      ((((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + z) ^ n)⁻¹ := by
  rw [totalDegree_eq_zero_iff_eq_C.mp hp]
  simp only [eval_C, integral_const_mul]
  have hw : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hz.ne)
  have hs : (L : ℝ) / 2 < (n : ℂ).re := by
    have hc : (L : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hn
    simp only [natCast_re]
    linarith
  have he := integral_dotProduct_mulVec_add_cpow_loopWick hA hw hs
  rw [integral_energy_kernel_loopWick hA hz hn]
  simp only [cpow_neg, cpow_natCast] at he
  rw [he]
  ring

private theorem loopWick_basis_dot {L : ℕ} (i : Fin L) (x : Fin L → ℝ) :
    Pi.single i (1 : ℝ) ⬝ᵥ x = x i := by
  simp [dotProduct, Pi.single_apply, ite_mul]

private theorem loopWick_direction_degree_le {L : ℕ} (P : MvPolynomial (Fin L) ℂ)
    (v : Fin L → ℝ) :
    (∑ i, (v i : ℂ) • pderiv i P).totalDegree ≤ P.totalDegree - 1 :=
  totalDegree_finsetSum_le fun i _ =>
    (totalDegree_smul_le _ _).trans (loopWick_pderiv_totalDegree_le P i)

private theorem loopWick_energy_mul_X_step {L n : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) {z : ℂ} (hz : z.im < 0) (hn2 : 2 ≤ n)
    (P : MvPolynomial (Fin L) ℂ) (i : Fin L) (hn : P.totalDegree + L + 1 < 2 * n)
    (ih : ∫ t : Fin L → ℝ,
      eval (fun j => (t j : ℂ)) (∑ j, ((A⁻¹ *ᵥ Pi.single i 1) j : ℂ) • pderiv j P) *
        ((-((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + z) ^ (n - 1))⁻¹ =
      I ^ L * ∫ t : Fin L → ℝ,
        eval (fun j => I * (t j : ℂ)) (∑ j, ((A⁻¹ *ᵥ Pi.single i 1) j : ℂ) • pderiv j P) *
        ((((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + z) ^ (n - 1))⁻¹) :
    ∫ t : Fin L → ℝ, eval (fun j => (t j : ℂ)) (P * X i) *
      ((-((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + z) ^ n)⁻¹ =
    I ^ L * ∫ t : Fin L → ℝ, eval (fun j => I * (t j : ℂ)) (P * X i) *
      ((((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + z) ^ n)⁻¹ := by
  let c : Fin L → ℝ := Pi.single i (1 : ℝ)
  let v := A⁻¹ *ᵥ c
  let R := scaleVariablesLoopWick I P
  have hR : R.totalDegree ≤ P.totalDegree :=
    totalDegree_eval₂Hom_le_loopWick P _ fun j =>
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])
  have hw : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hz.ne)
  have hs : (R.totalDegree : ℝ) + Fintype.card (Fin L) + 1 < 2 * (n : ℂ).re := by
    have hc : R.totalDegree + L + 1 < 2 * n := by omega
    simpa only [Fintype.card_fin, natCast_re] using
      (show (R.totalDegree : ℝ) + L + 1 < 2 * (n : ℝ) by exact_mod_cast hc)
  have hn' : (((n - 1 : ℕ) : ℂ)) = (n : ℂ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hm := integral_dot_mul_eval_inv_neg_quadratic_pow hA hz hn2 P hn c
  have he := integral_dot_mul_eval_quadratic_cpow_loopWick hA hw R hs c
  have hscale (t : Fin L → ℝ) :
      eval (fun j => (t j : ℂ)) (∑ j, (v j : ℂ) • pderiv j R) =
        I * eval (fun j => I * (t j : ℂ)) (∑ j, (v j : ℂ) • pderiv j P) := by
    simp only [R, map_sum, pderiv_scaleVariables_loopWick, smul_eval,
      eval_scaleVariables_loopWick, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  change _ = _ * (∫ t, eval (fun j => (t j : ℂ)) (∑ j, (v j : ℂ) • pderiv j R) *
    (((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + z) ^ (-((n : ℂ) - 1))) at he
  simp_rw [hscale, ← hn', cpow_neg, cpow_natCast, mul_assoc, integral_const_mul] at he
  simp only [v, c] at he
  simp only [c, loopWick_basis_dot] at hm he
  simp only [map_mul, eval_X]
  conv_lhs =>
    enter [2, t]
    rw [mul_comm (eval _ P) (t i : ℂ)]
  rw [hm, ih]
  conv_rhs =>
    enter [2, 2, t]
    rw [show eval (fun j => I * (t j : ℂ)) P * (I * (t i : ℂ)) *
      ((((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + z) ^ n)⁻¹ =
      I * ((t i : ℂ) * (eval (fun j => I * (t j : ℂ)) P *
        ((((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + z) ^ n)⁻¹)) by ring]
  rw [integral_const_mul]
  simp only [R, eval_scaleVariables_loopWick] at he
  rw [he, hn']
  generalize (∫ t : Fin L → ℝ,
    eval (fun j => I * (t j : ℂ)) (∑ j, ((A⁻¹ *ᵥ Pi.single i 1) j : ℂ) • pderiv j P) *
    ((((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + z) ^ (n - 1))⁻¹) = B
  calc
    _ = (I * I) * ((1 / (2 * ((n : ℂ) - 1))) * (I ^ L * B)) := by rw [I_mul_I]; ring
    _ = _ := by ring

/-- Rotation of the energy integral with any polynomial numerator and a fixed shift. -/
theorem integral_eval_inv_neg_quadratic_wick_loopWick {L n : ℕ}
    {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef) {z : ℂ} (hz : z.im < 0)
    (P : MvPolynomial (Fin L) ℂ) (hn : P.totalDegree + L < 2 * n) :
    ∫ t : Fin L → ℝ, eval (fun j => (t j : ℂ)) P *
      ((-((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + z) ^ n)⁻¹ =
    I ^ L * ∫ t : Fin L → ℝ, eval (fun j => I * (t j : ℂ)) P *
      ((((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + z) ^ n)⁻¹ := by
  classical
  generalize hd : P.totalDegree = d at *
  induction d using Nat.strong_induction_on generalizing P n with
  | h d ih =>
    let M (e : Fin L →₀ ℕ) := monomial e (P.coeff e)
    have hdeg (e : Fin L →₀ ℕ) (he : e ∈ P.support) : (M e).totalDegree ≤ d :=
      (totalDegree_monomial_le _ _).trans (hd ▸ le_totalDegree he)
    have hbound (e : Fin L →₀ ℕ) (he : e ∈ P.support) : (M e).totalDegree + L < 2 * n :=
      lt_of_le_of_lt (Nat.add_le_add_right (hdeg e he) L) hn
    have hmono (e : Fin L →₀ ℕ) (he : e ∈ P.support) :
        ∫ t : Fin L → ℝ, eval (fun j => (t j : ℂ)) (M e) *
          ((-((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + z) ^ n)⁻¹ =
        I ^ L * ∫ t : Fin L → ℝ, eval (fun j => I * (t j : ℂ)) (M e) *
          ((((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + z) ^ n)⁻¹ := by
      by_cases hzero : e = 0
      · apply energy_wick_of_degree_zero_loopWick hA hz
        · simp [M, hzero, ← C_apply]
        · omega
      obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
        contrapose! hzero
        ext i
        simpa using hzero i
      let Q := monomial (e - Finsupp.single i 1) (P.coeff e)
      have hM : M e = Q * X i := by
        simp only [Q, M, X, monomial_mul_monomial, mul_one, Finsupp.sub_add_single_one_cancel hi]
      have hcoeff : P.coeff e ≠ 0 := mem_support_iff.mp he
      have hstep : Q.totalDegree + 1 = (M e).totalDegree := by
        simp only [Q, M, totalDegree_monomial _ hcoeff]
        change Finsupp.degree (e - Finsupp.single i 1) + 1 = Finsupp.degree e
        simpa only [map_add, Finsupp.degree_single] using
          congrArg Finsupp.degree (Finsupp.sub_add_single_one_cancel hi)
      have hn2 : 2 ≤ n := by
        have hL := i.isLt
        have := hbound e he
        omega
      rw [hM]
      refine loopWick_energy_mul_X_step hA hz hn2 Q i (by have := hbound e he; omega) ?_
      let R := ∑ j, ((A⁻¹ *ᵥ Pi.single i 1) j : ℂ) • pderiv j Q
      have hR : R.totalDegree ≤ Q.totalDegree - 1 :=
        loopWick_direction_degree_le Q (A⁻¹ *ᵥ Pi.single i 1)
      change (∫ t : Fin L → ℝ, eval (fun j => (t j : ℂ)) R *
        ((-((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + z) ^ (n - 1))⁻¹) =
        I ^ L * ∫ t : Fin L → ℝ, eval (fun j => I * (t j : ℂ)) R *
          ((((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + z) ^ (n - 1))⁻¹
      by_cases hQ : Q.totalDegree = 0
      · have hR0 : R = 0 := by simp [R, loopWick_pderiv_eq_zero_of_degree_zero Q hQ]
        simp [hR0]
      · have hlt : R.totalDegree < d := by have := hdeg e he; omega
        have hb : R.totalDegree + L < 2 * (n - 1) := by have := hbound e he; omega
        exact ih R.totalDegree hlt R rfl hb
    have hm : P = ∑ e ∈ P.support, M e := (support_sum_monomial_coeff P).symm
    conv_lhs => rw [hm]; simp only [map_sum, Finset.sum_mul]
    conv_rhs => enter [2]; rw [hm]; simp only [map_sum, Finset.sum_mul]
    rw [integral_finsetSum _ (fun e he =>
      integrable_eval_mul_inv_neg_quadratic_loopWick hA hz (M e) (hbound e he)),
      integral_finsetSum _ (fun e he =>
        integrable_eval_I_mul_inv_quadratic_loopWick hA hz (M e) (hbound e he)), Finset.mul_sum]
    exact Finset.sum_congr rfl hmono

end QED.Integration.LoopWick
