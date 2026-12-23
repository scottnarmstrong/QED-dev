/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEJetTraceCov

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The boost term of the change of frame

`boostVertex a V` is the derivative at rest of a diagonal vertex `p ↦ U p` that is covariant under
boosts, along the momenta `m (√(1 + x²), x e_a)`. This is the term by which the derivative tensor
with incoming momentum at rest differs from the one at fixed average momentum.
-/

public section

open Complex Matrix Filter Topology
open QED.Dirac QED.TwoLoop.PauliZero QED.TwoLoop.LimitCovariance

namespace QED.ChainProof.SetEJet

/-- The boost along the spatial axis `a` with momentum `x` per unit mass. -/
@[expose] noncomputable def axisBoost (a : Fin 3) (x : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 ∨ i = a.succ ∧ j = a.succ then Real.sqrt (1 + x ^ 2)
    else if i = 0 ∧ j = a.succ ∨ i = a.succ ∧ j = 0 then x
    else if i = j then 1 else 0

private noncomputable def boostK (a : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ := gamma 0 * gamma a.succ

/-- The spin lift of `axisBoost`, normalized without a square root. -/
@[expose] noncomputable def axisBoostSpin (a : Fin 3) (x : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 + (Real.sqrt (1 + x ^ 2) : ℂ)) • 1 - (x : ℂ) • (gamma 0 * gamma a.succ)

/-- The inverse of `axisBoostSpin`. -/
@[expose] noncomputable def axisBoostSpinInv (a : Fin 3) (x : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (2 * (1 + (Real.sqrt (1 + x ^ 2) : ℂ)))⁻¹ •
    ((1 + (Real.sqrt (1 + x ^ 2) : ℂ)) • 1 + (x : ℂ) • (gamma 0 * gamma a.succ))

private theorem boostK_sq (a : Fin 3) : boostK a * boostK a = 1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [boostK, gamma, Matrix.mul_apply, Fin.sum_univ_four]

private theorem boostK_gamma (a : Fin 3) (i : Fin 4) :
    boostK a * gamma i =
      (if i = 0 ∨ i = a.succ then (-1 : ℂ) else 1) • (gamma i * boostK a) := by
  have hs {i j : Fin 4} (h : i ≠ j) : gamma i * gamma j = -(gamma j * gamma i) := by
    have h' := gamma_anticomm i j
    simp only [Minkowski.metric, h, ite_false, mul_zero, ofReal_zero, zero_smul] at h'
    exact eq_neg_of_add_eq_zero_left h'
  have ha : a.succ ≠ 0 := Fin.succ_ne_zero a
  by_cases h₀ : i = 0
  · subst h₀
    simp only [boostK, true_or, ite_true, neg_smul, one_smul]
    rw [Matrix.mul_assoc, hs ha, Matrix.mul_neg]
  by_cases h₁ : i = a.succ
  · subst h₁
    simp only [boostK, or_true, ite_true, neg_smul, one_smul]
    rw [← Matrix.mul_assoc, hs ha, Matrix.neg_mul, neg_neg]
  · simp only [boostK, h₀, h₁, or_self, ite_false, one_smul]
    rw [Matrix.mul_assoc, hs (Ne.symm h₁), Matrix.mul_neg, ← Matrix.mul_assoc,
      hs (Ne.symm h₀), Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

private theorem gamma_boostK (a : Fin 3) :
    gamma 0 * boostK a = gamma a.succ ∧ gamma a.succ * boostK a = gamma 0 := by
  constructor <;> ext k l <;> fin_cases a <;> fin_cases k <;> fin_cases l <;>
    simp [boostK, gamma, Matrix.mul_apply, Fin.sum_univ_four]

private theorem sqrt_sq_cast (x : ℝ) : (Real.sqrt (1 + x ^ 2) : ℂ) ^ 2 = 1 + (x : ℂ) ^ 2 := by
  exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + x ^ 2)

private theorem one_add_sqrt_ne (x : ℝ) : 1 + (Real.sqrt (1 + x ^ 2) : ℂ) ≠ 0 := by
  exact_mod_cast (by positivity : (0 : ℝ) < 1 + Real.sqrt (1 + x ^ 2)).ne'

theorem isSpinLift_axisBoost (a : Fin 3) (x : ℝ) :
    IsSpinLift (axisBoost a x) (axisBoostSpin a x) (axisBoostSpinInv a x) := by
  have hc := sqrt_sq_cast x
  have hn := one_add_sqrt_ne x
  have hK := boostK_sq a
  have hST : axisBoostSpin a x * axisBoostSpinInv a x = 1 := by
    change ((1 + (Real.sqrt (1 + x ^ 2) : ℂ)) • 1 - (x : ℂ) • boostK a) *
      ((2 * (1 + (Real.sqrt (1 + x ^ 2) : ℂ)))⁻¹ •
        ((1 + (Real.sqrt (1 + x ^ 2) : ℂ)) • 1 + (x : ℂ) • boostK a)) = 1
    generalize (Real.sqrt (1 + x ^ 2) : ℂ) = c at hc hn
    rw [Matrix.mul_smul, inv_smul_eq_iff₀ (mul_ne_zero two_ne_zero hn)]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hK]
    match_scalars
    · linear_combination hc
    · ring
  refine ⟨hST, fun i => ?_⟩
  by_cases hi : i = 0 ∨ i = a.succ
  · have hg : boostK a * gamma i = -(gamma i * boostK a) := by
      simp only [boostK_gamma, hi, ite_true, neg_one_smul]
    have h : axisBoostSpin a x * gamma i * axisBoostSpinInv a x =
        (Real.sqrt (1 + x ^ 2) : ℂ) • gamma i + (x : ℂ) • (gamma i * boostK a) := by
      change ((1 + (Real.sqrt (1 + x ^ 2) : ℂ)) • 1 - (x : ℂ) • boostK a) * gamma i *
        ((2 * (1 + (Real.sqrt (1 + x ^ 2) : ℂ)))⁻¹ •
          ((1 + (Real.sqrt (1 + x ^ 2) : ℂ)) • 1 + (x : ℂ) • boostK a)) = _
      generalize (Real.sqrt (1 + x ^ 2) : ℂ) = c at hc hn
      rw [Matrix.mul_smul, inv_smul_eq_iff₀ (mul_ne_zero two_ne_zero hn)]
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, hg, Matrix.neg_mul, Matrix.mul_assoc, hK]
      match_scalars
      · linear_combination -hc
      · ring
    rw [h]
    have hG := gamma_boostK a
    rcases hi with rfl | rfl
    · rw [hG.1]
      fin_cases a <;> simp [vecAct, axisBoost, Fin.sum_univ_four]
    · rw [hG.2, add_comm]
      fin_cases a <;> simp [vecAct, axisBoost, Fin.sum_univ_four]
  · have hg : boostK a * gamma i = gamma i * boostK a := by
      simp only [boostK_gamma, hi, ite_false, one_smul]
    have hcomm : axisBoostSpin a x * gamma i = gamma i * axisBoostSpin a x := by
      change ((1 + (Real.sqrt (1 + x ^ 2) : ℂ)) • 1 - (x : ℂ) • boostK a) * gamma i =
        gamma i * ((1 + (Real.sqrt (1 + x ^ 2) : ℂ)) • 1 - (x : ℂ) • boostK a)
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, hg]
    rw [hcomm, Matrix.mul_assoc, hST, Matrix.mul_one]
    fin_cases a <;> fin_cases i <;>
      simp [vecAct, axisBoost] at hi ⊢

private theorem hasDerivAt_mul_mul {A B C : ℝ → Matrix (Fin 4) (Fin 4) ℂ}
    {A' B' C' : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : ∀ i j, HasDerivAt (fun x => A x i j) (A' i j) 0)
    (hB : ∀ i j, HasDerivAt (fun x => B x i j) (B' i j) 0)
    (hC : ∀ i j, HasDerivAt (fun x => C x i j) (C' i j) 0) (i j : Fin 4) :
    HasDerivAt (fun x => (A x * B x * C x) i j)
      (((A' * B 0 + A 0 * B') * C 0 + A 0 * B 0 * C') i j) 0 := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ =>
    (HasDerivAt.fun_sum fun l _ => (hA i l).fun_mul (hB l k)).fun_mul (hC k j)

private theorem vecAct_axisBoost (a : Fin 3) (x : ℝ) (V : Vertex) (μ : Fin 4) :
    vecAct (axisBoost a x) V μ =
      (if μ = 0 ∨ μ = a.succ then (Real.sqrt (1 + x ^ 2) : ℂ) else 1) • V μ +
        (x : ℂ) • ((if μ = 0 then V a.succ else 0) + if μ = a.succ then V 0 else 0) := by
  fin_cases a <;> fin_cases μ <;> simp [vecAct, axisBoost, Fin.sum_univ_four, add_comm]

private theorem hasDerivAt_sqrt_cast :
    HasDerivAt (fun x : ℝ => (Real.sqrt (1 + x ^ 2) : ℂ)) 0 0 := by
  have h₁ : HasDerivAt (fun x : ℝ => 1 + x ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1
  simpa using (h₁.sqrt (by simp)).ofReal_comp

private theorem hasDerivAt_cast : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp

private theorem hasDerivAt_spin (a : Fin 3) (i j : Fin 4) :
    HasDerivAt (fun x => axisBoostSpin a x i j) ((-boostK a) i j) 0 := by
  have h := ((hasDerivAt_sqrt_cast.const_add 1).mul_const
    ((1 : Matrix (Fin 4) (Fin 4) ℂ) i j)).fun_sub (hasDerivAt_cast.mul_const (boostK a i j))
  simpa [axisBoostSpin, boostK] using h

private theorem hasDerivAt_spinInv (a : Fin 3) (i j : Fin 4) :
    HasDerivAt (fun x => axisBoostSpinInv a x i j) (((1 / 4 : ℂ) • boostK a) i j) 0 := by
  have hc₀ : (Real.sqrt (1 + (0 : ℝ) ^ 2) : ℂ) = 1 := by simp
  have hinv := ((hasDerivAt_sqrt_cast.const_add 1).const_mul 2).fun_inv
    (by rw [hc₀]; norm_num)
  have h := hinv.fun_mul (((hasDerivAt_sqrt_cast.const_add 1).mul_const
    ((1 : Matrix (Fin 4) (Fin 4) ℂ) i j)).fun_add (hasDerivAt_cast.mul_const (boostK a i j)))
  refine h.congr_deriv ?_
  simp only [hc₀, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem hasDerivAt_vecAct (a : Fin 3) (V : Vertex) (μ i j : Fin 4) :
    HasDerivAt (fun x => vecAct (axisBoost a x) V μ i j)
      (((if μ = 0 then V a.succ else 0) + if μ = a.succ then V 0 else 0) i j) 0 := by
  generalize hE : ((if μ = 0 then V a.succ else 0) + if μ = a.succ then V 0 else 0) = E
  have hk : HasDerivAt (fun x : ℝ => if μ = 0 ∨ μ = a.succ then (Real.sqrt (1 + x ^ 2) : ℂ)
      else 1) 0 0 := by
    split_ifs
    · exact hasDerivAt_sqrt_cast
    · exact hasDerivAt_const _ _
  have h := (hk.mul_const (V μ i j)).fun_add (hasDerivAt_cast.mul_const (E i j))
  simp only [vecAct_axisBoost, hE, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact h.congr_deriv (by ring)

private theorem hasDerivAt_boost_entry (a : Fin 3) (m : ℝ) {U : (Fin 4 → ℝ) → Vertex}
    (hU : ∀ x : ℝ, ∀ μ, axisBoostSpin a x * U (axisBoost a x *ᵥ restMomentum m) μ *
      axisBoostSpinInv a x = vecAct (axisBoost a x) (U (restMomentum m)) μ)
    (μ i j : Fin 4) :
    HasDerivAt (fun x : ℝ => U (axisBoost a x *ᵥ restMomentum m) μ i j)
      (boostVertex a (U (restMomentum m)) μ i j) 0 := by
  generalize hV : U (restMomentum m) = V at hU
  have he (x : ℝ) (μ : Fin 4) : U (axisBoost a x *ᵥ restMomentum m) μ =
      axisBoostSpinInv a x * vecAct (axisBoost a x) V μ * axisBoostSpin a x := by
    have hS := isSpinLift_axisBoost a x
    rw [← hU x μ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hS.mul_eq_one', Matrix.one_mul,
      Matrix.mul_assoc, hS.mul_eq_one', Matrix.mul_one]
  simp only [he]
  refine (hasDerivAt_mul_mul (hasDerivAt_spinInv a) (hasDerivAt_vecAct a V μ)
    (hasDerivAt_spin a) i j).congr_deriv (congrFun (congrFun ?_ i) j)
  have hS₀ : axisBoostSpin a 0 = (2 : ℂ) • 1 := by simp [axisBoostSpin]; norm_num
  have hT₀ : axisBoostSpinInv a 0 = (1 / 2 : ℂ) • 1 := by
    simp [axisBoostSpinInv, smul_smul]; norm_num
  have hv₀ : vecAct (axisBoost a 0) V μ = V μ := by rw [vecAct_axisBoost]; simp
  rw [hS₀, hT₀, hv₀]
  change _ = (1 / 2 : ℂ) • (boostK a * V μ - V μ * boostK a) +
    ((if μ = 0 then V a.succ else 0) + if μ = a.succ then V 0 else 0)
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_neg]
  module

/-- The derivative at rest of a boost-covariant diagonal vertex is `boostVertex`. The curve
parameter is momentum per unit mass, so the derivative in the momentum carries `1 / m`. -/
theorem hasDerivAt_boost_vertex (a : Fin 3) (m : ℝ) {U : (Fin 4 → ℝ) → Vertex}
    (hU : ∀ x : ℝ, ∀ μ, axisBoostSpin a x * U (axisBoost a x *ᵥ restMomentum m) μ *
      axisBoostSpinInv a x = vecAct (axisBoost a x) (U (restMomentum m)) μ) :
    HasDerivAt (fun x : ℝ => U (axisBoost a x *ᵥ restMomentum m))
      (boostVertex a (U (restMomentum m))) 0 := by
  have h := hasDerivAt_boost_entry a m hU
  change HasDerivAt (fun x => (fun μ i j => U (axisBoost a x *ᵥ restMomentum m) μ i j :
    Fin 4 → Fin 4 → Fin 4 → ℂ)) (fun μ i j => boostVertex a (U (restMomentum m)) μ i j) 0
  exact hasDerivAt_pi.2 fun μ => hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => h μ i j

end QED.ChainProof.SetEJet

end
