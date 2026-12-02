/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.Contraction
import QED.Algebra.SandwichReduction
import Mathlib.Tactic.LinearCombination

/-!
# Rest-frame weight for the transverse set (d) trace

At unit mass, the P6 weight reduces to the negative spin-sandwiched
commutator. Its temporal component vanishes.
-/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Dirac

/-- Electron spin sum at unit mass and at rest. -/
@[expose] def sdRestSpinSum : Matrix (Fin 4) (Fin 4) ℂ := 1 + gamma 0

/-- The commutator weight at unit mass, with the second index spatial. -/
@[expose] noncomputable def sdRestCommutator (u ρ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  sdRestSpinSum * (gammaLower ρ * gamma u - gamma u * gammaLower ρ) * sdRestSpinSum

/-- The unit-mass P6 weight in a coordinate direction whose index is spatial. -/
@[expose] noncomputable def sdCovRestWeight (u ρ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  -(sdRestSpinSum * ((4 : ℂ) • gammaLower ρ +
    (if ρ = 0 then (4 : ℂ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * gamma u) +
    (if ρ = u then (-2 : ℂ) else 0) • (sdRestSpinSum * sdRestSpinSum)

private theorem gammaLower_nonzero (ρ : Fin 4) (hρ : ρ ≠ 0) : gammaLower ρ = gamma ρ := by
  rw [gammaLower_eq]
  fin_cases ρ <;> simp_all

private theorem gammaLower_zero : gammaLower 0 = -gamma 0 := by
  simp [gammaLower_eq]

private theorem rest_spin_mul_gamma0 : sdRestSpinSum * gamma 0 = sdRestSpinSum := by
  simp [sdRestSpinSum, Matrix.add_mul, gamma_zero_mul_gamma_zero, add_comm]

private theorem rest_spin_gamma_spatial (u : Fin 4) (hu : u ≠ 0) :
    sdRestSpinSum * gamma u * sdRestSpinSum = 0 := by
  have h := gamma_anticomm u 0
  simp only [Minkowski.metric, hu, ite_false, mul_zero, Complex.ofReal_zero, zero_smul] at h
  have hr : gamma u * sdRestSpinSum = (1 - gamma 0) * gamma u := by
    simp only [sdRestSpinSum, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    rw [eq_neg_of_add_eq_zero_left h, sub_eq_add_neg]
  rw [Matrix.mul_assoc, hr, ← Matrix.mul_assoc]
  have hz : sdRestSpinSum * (1 - gamma 0) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, rest_spin_mul_gamma0, sub_self]
  rw [hz, Matrix.zero_mul]

private theorem rest_spin_sq :
    sdRestSpinSum * sdRestSpinSum = (2 : ℂ) • sdRestSpinSum := by
  conv_lhs => arg 2; unfold sdRestSpinSum
  rw [Matrix.mul_add, Matrix.mul_one, rest_spin_mul_gamma0, two_smul]

private theorem gamma_spatial_anticomm_zero (u : Fin 4) (hu : u ≠ 0) :
    gamma u * gamma 0 = -(gamma 0 * gamma u) := by
  have h := gamma_anticomm u 0
  simp only [Minkowski.metric, hu, ite_false, mul_zero, Complex.ofReal_zero, zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem rest_spin_even (u ρ : Fin 4) (hu : u ≠ 0) (hρ : ρ ≠ 0) :
    sdRestSpinSum * (gamma ρ * gamma u) * sdRestSpinSum =
      (2 : ℂ) • (sdRestSpinSum * (gamma ρ * gamma u)) := by
  have h : (gamma ρ * gamma u) * gamma 0 = gamma 0 * (gamma ρ * gamma u) := by
    rw [Matrix.mul_assoc, gamma_spatial_anticomm_zero u hu, Matrix.mul_neg,
      ← Matrix.mul_assoc  (gamma ρ) (gamma 0), gamma_spatial_anticomm_zero ρ hρ,
      Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have hN : (gamma ρ * gamma u) * sdRestSpinSum = sdRestSpinSum * (gamma ρ * gamma u) := by
    simp only [sdRestSpinSum, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, h]
  rw [Matrix.mul_assoc, hN, ← Matrix.mul_assoc, rest_spin_sq, Matrix.smul_mul]

/-- At spatial indices the exact P6 weight is the negative of the
spin-sandwiched commutator. The scalar term cancels the diagonal. -/
theorem sdCovRestWeight_spatial (u ρ : Fin 4) (hu : u ≠ 0) (hρ : ρ ≠ 0) :
    sdCovRestWeight u ρ = -sdRestCommutator u ρ := by
  have hc := gamma_anticomm ρ u
  rw [sdCovRestWeight, sdRestCommutator, gammaLower_nonzero ρ hρ]
  have h := congrArg (fun A => sdRestSpinSum * A) hc
  by_cases he : ρ = u
  · subst ρ
    simp [hρ, Minkowski.metric, Matrix.mul_add, rest_spin_sq, smul_smul,
      ← Matrix.mul_assoc] at h ⊢
    ext i j
    have h' := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A i j) h
    simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.zero_apply,
      smul_eq_mul] at h' ⊢
    linear_combination (-2 : ℂ) * h'
  · simp [he, hρ, Minkowski.metric, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
      ← Matrix.mul_assoc] at h ⊢
    have h₁ := rest_spin_even u ρ hu hρ
    have h₂ := rest_spin_even ρ u hρ hu
    simp only [← Matrix.mul_assoc] at h₁ h₂
    rw [h₁, h₂, eq_neg_of_add_eq_zero_right h]
    simp only [smul_neg, sub_eq_add_neg, ← neg_smul, ← add_smul]
    norm_num

/-- The P6 weight vanishes in the temporal component at rest. -/
theorem sdCovRestWeight_temporal (u : Fin 4) (hu : u ≠ 0) : sdCovRestWeight u 0 = 0 := by
  rw [sdCovRestWeight, gammaLower_zero]
  simp [Ne.symm hu, Matrix.mul_add, rest_spin_mul_gamma0]

/-- The temporal projector commutator dies between the spin sums. -/
theorem sdRestCommutator_temporal (u : Fin 4) (hu : u ≠ 0) : sdRestCommutator u 0 = 0 := by
  have h := gamma_anticomm 0 u
  simp only [Minkowski.metric, Ne.symm hu, ite_false, mul_zero, Complex.ofReal_zero, zero_smul] at h
  rw [sdRestCommutator, gammaLower_zero, Matrix.neg_mul, Matrix.mul_neg,
    eq_neg_of_add_eq_zero_right h]
  simp [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, rest_spin_mul_gamma0,
    rest_spin_gamma_spatial u hu]

end QED.ThreeLoopD.SetDTrace

end
