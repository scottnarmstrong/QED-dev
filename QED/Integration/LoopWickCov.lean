/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopWickCovAlgebra
public import QED.Integration.LoopWickRot
import QED.Integration.LoopWickCovStein
import QED.Integration.LoopWickJoint

/-! Lorentz invariance of Wick-rotated loop integrals with polynomial numerators. -/

public section

open Complex Matrix MeasureTheory MvPolynomial

namespace QED.Integration.LoopWick

private theorem wickCovDeriv_weighted_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : κ → ℂ) (c : κ → ι → ℂ) (P : MvPolynomial ι ℂ) :
    wickCovDeriv (∑ k, a k • c k) P = ∑ k, C (a k) * wickCovDeriv (c k) P := by
  classical
  have h (s : Finset κ) :
      wickCovDeriv (∑ k ∈ s, a k • c k) P = ∑ k ∈ s, C (a k) * wickCovDeriv (c k) P := by
    induction s using Finset.induction_on with
    | empty => simp [wickCovDeriv]
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, wickCovDeriv_add_dir,
        wickCovDeriv_smul_dir, ih]
  exact h Finset.univ

private theorem lorentz_contraction_dir {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ)
    {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : Λ * wickCovMetric * Λᵀ = wickCovMetric)
    (i : Fin L × Fin 4) :
    (fun j : Fin L × Fin 4 => ∑ ν, (Λ j.2 ν : ℂ) *
      (∑ μ, (Λ i.2 μ : ℂ) • wickCovContraction A (i.1, μ)) (j.1, ν)) =
      wickCovContraction A i := by
  funext j
  have hentry : ∑ μ, ∑ ν, Λ j.2 ν * Minkowski.metric ν μ * Λ i.2 μ =
      Minkowski.metric j.2 i.2 := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M j.2 i.2) hΛ
    simpa only [wickCovMetric, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Finset.sum_mul] using h
  have hc : ∑ μ, ∑ ν, (Λ j.2 ν : ℂ) * (Minkowski.metric ν μ : ℂ) * (Λ i.2 μ : ℂ) =
      (Minkowski.metric j.2 i.2 : ℂ) := by exact_mod_cast hentry
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wickCovContraction, ofReal_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  trans (A⁻¹ j.1 i.1 : ℂ) *
    (∑ μ, ∑ ν, (Λ j.2 ν : ℂ) * (Minkowski.metric ν μ : ℂ) * (Λ i.2 μ : ℂ))
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  · rw [hc]

private theorem lorentz_contracted_deriv {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ)
    {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : Λ * wickCovMetric * Λᵀ = wickCovMetric)
    (i : Fin L × Fin 4) (P : MvPolynomial (Fin L × Fin 4) ℂ) :
    (∑ μ, C (Λ i.2 μ : ℂ) *
      wickCovDeriv (wickCovContraction A (i.1, μ)) (lorentzSubst Λ P)) =
      lorentzSubst Λ (wickCovDeriv (wickCovContraction A i) P) := by
  rw [← wickCovDeriv_weighted_sum, wickCovDeriv_lorentzSubst, lorentz_contraction_dir A hΛ i]

private theorem wickIntegral_lorentzSubst_mul_X {L n : ℕ}
    {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef) {w : ℂ} (hw : w.im < 0)
    {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : Λ * wickCovMetric * Λᵀ = wickCovMetric)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (i : Fin L × Fin 4)
    (hn : P.totalDegree + 4 * L + 1 < 2 * n) :
    wickIntegral A w n (lorentzSubst Λ (P * X i)) = (1 / (2 * ((n : ℂ) - 1))) *
      wickIntegral A w (n - 1) (lorentzSubst Λ (wickCovDeriv (wickCovContraction A i) P)) := by
  let Q := lorentzSubst Λ P
  have hQ := totalDegree_lorentzSubst_le Λ P
  have hnQ : Q.totalDegree + 4 * L + 1 < 2 * n := by
    change (lorentzSubst Λ P).totalDegree + 4 * L + 1 < 2 * n
    omega
  have hexpand : lorentzSubst Λ (P * X i) = ∑ μ, C (Λ i.2 μ : ℂ) * (Q * X (i.1, μ)) := by
    rw [map_mul, lorentzSubst_X, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by
      change Q * (C (Λ i.2 μ : ℂ) * X (i.1, μ)) = _
      ring
  have hlinear (μ : Fin 4) :
      (C (Λ i.2 μ : ℂ) * (Q * X (i.1, μ))).totalDegree + 4 * L < 2 * n := by
    have hmul := totalDegree_mul Q (X (i.1, μ))
    have hscale := totalDegree_mul (C (Λ i.2 μ : ℂ)) (Q * X (i.1, μ))
    simp only [totalDegree_C, totalDegree_X, zero_add] at hscale hmul
    omega
  rw [hexpand, wickIntegral_finsetSum hA hw _ _ (fun μ _ => hlinear μ)]
  simp_rw [wickIntegral_C_mul, wickIntegral_mul_X hA hw Q _ hnQ]
  by_cases hzero : P.totalDegree = 0
  · have hQzero : Q.totalDegree = 0 := by
      change (lorentzSubst Λ P).totalDegree = 0
      omega
    simp [wickCovDeriv_eq_zero_of_degree_zero _ P hzero,
      wickCovDeriv_eq_zero_of_degree_zero _ Q hQzero, wickIntegral]
  · have hsmall (μ : Fin 4) :
        (C (Λ i.2 μ : ℂ) * wickCovDeriv (wickCovContraction A (i.1, μ)) Q).totalDegree +
          4 * L < 2 * (n - 1) := by
      have hderiv := totalDegree_wickCovDeriv_le (wickCovContraction A (i.1, μ)) Q
      have hscale := totalDegree_mul (C (Λ i.2 μ : ℂ))
        (wickCovDeriv (wickCovContraction A (i.1, μ)) Q)
      simp only [totalDegree_C, zero_add] at hscale
      change Q.totalDegree ≤ P.totalDegree at hQ
      omega
    rw [← lorentz_contracted_deriv A hΛ i P,
      wickIntegral_finsetSum hA hw _ _ (fun μ _ => hsmall μ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [wickIntegral_C_mul, mul_left_comm]

private theorem wickIntegral_lorentzSubst {L : ℕ}
    {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef) {w : ℂ} (hw : w.im < 0)
    {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : Λ * wickCovMetric * Λᵀ = wickCovMetric)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (n : ℕ)
    (hn : P.totalDegree + 4 * L < 2 * n) :
    wickIntegral A w n (lorentzSubst Λ P) = wickIntegral A w n P := by
  classical
  generalize hd : P.totalDegree = d
  induction d using Nat.strong_induction_on generalizing P n with
  | h d ih =>
    have hC (a : ℂ) : lorentzSubst (L := L) Λ (C a) = C a :=
      (lorentzSubst Λ).commutes a
    have hmul (Q : MvPolynomial (Fin L × Fin 4) ℂ) (i : Fin L × Fin 4)
        (hnQ : Q.totalDegree + 4 * L + 1 < 2 * n) (hdQ : Q.totalDegree + 1 ≤ d) :
        wickIntegral A w n (lorentzSubst Λ (Q * X i)) = wickIntegral A w n (Q * X i) := by
      rw [wickIntegral_lorentzSubst_mul_X hA hw hΛ Q i hnQ,
        wickIntegral_mul_X hA hw Q i hnQ]
      by_cases hzero : Q.totalDegree = 0
      · simp [wickCovDeriv_eq_zero_of_degree_zero _ Q hzero]
      · have hb := totalDegree_wickCovDeriv_le (wickCovContraction A i) Q
        rw [ih _ (by omega) _ (n - 1) (by omega) rfl]
    have hmon (e : Fin L × Fin 4 →₀ ℕ) (he : e ∈ P.support) :
        wickIntegral A w n (lorentzSubst Λ (monomial e (P.coeff e))) =
          wickIntegral A w n (monomial e (P.coeff e)) := by
      by_cases hz : e = 0
      · subst e
        rw [← C_apply, hC]
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr
          (show e.support ≠ ∅ from fun h => hz (Finsupp.support_eq_empty.mp h))
        have hi' : e i ≠ 0 := Finsupp.mem_support_iff.mp hi
        let e' := e - Finsupp.single i 1
        have hsplit : e' + Finsupp.single i 1 = e := Finsupp.sub_add_single_one_cancel hi'
        have hdeg : Finsupp.degree e' + 1 = Finsupp.degree e := by
          simpa only [map_add, Finsupp.degree_single] using congrArg Finsupp.degree hsplit
        have hle : Finsupp.degree e ≤ P.totalDegree := le_totalDegree he
        have hle' : (monomial e' (P.coeff e)).totalDegree ≤ Finsupp.degree e' :=
          totalDegree_monomial_le _ _
        have hf := congrArg (fun t => monomial t (P.coeff e)) hsplit
        rw [monomial_add_single, pow_one] at hf
        rw [← hf]
        exact hmul (monomial e' (P.coeff e)) i (by omega) (by omega)
    have hterm (e : Fin L × Fin 4 →₀ ℕ) (he : e ∈ P.support) :
        (monomial e (P.coeff e)).totalDegree + 4 * L < 2 * n :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right
        ((totalDegree_monomial_le _ _).trans (le_totalDegree he)) _) hn
    conv_lhs => rw [← support_sum_monomial_coeff P, map_sum]
    conv_rhs => rw [← support_sum_monomial_coeff P]
    rw [wickIntegral_finsetSum hA hw _ _ (fun e he =>
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (totalDegree_lorentzSubst_le Λ _) _) (hterm e he)),
      wickIntegral_finsetSum hA hw _ _ hterm]
    exact Finset.sum_congr rfl hmon

/-- Lorentz substitution of the numerator leaves the Wick-rotated integral invariant. -/
theorem integral_eval_lorentzSubst_wickArg {L : ℕ}
    {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef) {w : ℂ} (hw : w.im < 0) {n : ℕ}
    {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : Λ * wickCovMetric * Λᵀ = wickCovMetric)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (hn : P.totalDegree + 4 * L < 2 * n) :
    (∫ ℓE : Fin L → Fin 4 → ℝ, eval (wickArg ℓE) (lorentzSubst Λ P) *
      ((((euclQuad A ℓE : ℝ) : ℂ) + w) ^ n)⁻¹) =
    ∫ ℓE : Fin L → Fin 4 → ℝ, eval (wickArg ℓE) P *
      ((((euclQuad A ℓE : ℝ) : ℂ) + w) ^ n)⁻¹ :=
  wickIntegral_lorentzSubst hA hw hΛ P n hn

/-- The energy-first Minkowski prescription inherits Lorentz invariance from Wick rotation. -/
theorem jointEnergyFirstIntegral_eval_lorentzSubst {L : ℕ}
    {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef) {w : ℂ} (hw : w.im < 0) {n : ℕ}
    {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : Λ * wickCovMetric * Λᵀ = wickCovMetric)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (hn : P.totalDegree + 4 * L < 2 * n) :
    QED.TwoLoop.jointEnergyFirstIntegral L (fun ℓ =>
      eval (fun i => (ℓ i.1 i.2 : ℂ)) (lorentzSubst Λ P) *
        ((((minkQuad A ℓ : ℝ) : ℂ) + w) ^ n)⁻¹) =
    QED.TwoLoop.jointEnergyFirstIntegral L (fun ℓ =>
      eval (fun i => (ℓ i.1 i.2 : ℂ)) P *
        ((((minkQuad A ℓ : ℝ) : ℂ) + w) ^ n)⁻¹) := by
  have hdeg := totalDegree_lorentzSubst_le Λ P
  rw [jointEnergyFirstIntegral_eval_mul_inv_minkQuad_pow hA hw (lorentzSubst Λ P) (by omega),
    jointEnergyFirstIntegral_eval_mul_inv_minkQuad_pow hA hw P hn,
    integral_eval_lorentzSubst_wickArg hA hw hΛ P hn]

end QED.Integration.LoopWick
