/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopWickSubstitution
public import QED.Algebra.Minkowski
public import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Polynomial substitutions and contracted derivatives for Wick covariance. -/

public section

open Complex Matrix MvPolynomial

namespace QED.Integration.LoopWick

/-- The mostly-plus metric, as a matrix acting on Lorentz coordinates. -/
@[expose] def wickCovMetric : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of QED.Minkowski.metric

private theorem wickCovMetric_sq : wickCovMetric * wickCovMetric = 1 := by
  ext μ ν
  simp only [Matrix.mul_apply, wickCovMetric, Matrix.of_apply, Minkowski.metric_mul_metric,
    Matrix.one_apply]

/-- Row and column versions of the Lorentz condition are equivalent. -/
theorem lorentz_mul_metric_mul_transpose_iff (Λ : Matrix (Fin 4) (Fin 4) ℝ) :
    Λ * wickCovMetric * Λᵀ = wickCovMetric ↔ Λᵀ * wickCovMetric * Λ = wickCovMetric := by
  have exchange (M : Matrix (Fin 4) (Fin 4) ℝ)
      (h : M * wickCovMetric * Mᵀ = wickCovMetric) : Mᵀ * wickCovMetric * M = wickCovMetric := by
    have h₁ : (wickCovMetric * M * wickCovMetric) * Mᵀ = 1 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc M, h, wickCovMetric_sq]
    have h₂ : Mᵀ * (wickCovMetric * M * wickCovMetric) = 1 := mul_eq_one_comm.mp h₁
    calc
      Mᵀ * wickCovMetric * M = Mᵀ * (wickCovMetric * M * wickCovMetric) * wickCovMetric := by
        simp only [Matrix.mul_assoc, wickCovMetric_sq, Matrix.mul_one]
      _ = wickCovMetric := by rw [h₂, Matrix.one_mul]
  exact ⟨exchange Λ, fun h => by simpa using exchange Λᵀ (by simpa using h)⟩

/-- Substitute each loop variable by the corresponding component of the Lorentz action. -/
@[expose] noncomputable def lorentzSubst {L : ℕ} (Λ : Matrix (Fin 4) (Fin 4) ℝ) :
    MvPolynomial (Fin L × Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin L × Fin 4) ℂ :=
  aeval fun i => ∑ ν, C (Λ i.2 ν : ℂ) * X (i.1, ν)

/-- A substituted variable is a linear form in the coordinates of the same loop. -/
theorem lorentzSubst_X {L : ℕ} (Λ : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin L × Fin 4) :
    lorentzSubst Λ (X i) = ∑ ν, C (Λ i.2 ν : ℂ) * X (i.1, ν) :=
  aeval_X _ _

/-- Evaluation after substitution is evaluation at the Lorentz-transformed argument. -/
theorem eval_lorentzSubst {L : ℕ} (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin L × Fin 4 → ℂ) (P : MvPolynomial (Fin L × Fin 4) ℂ) :
    eval x (lorentzSubst Λ P) = eval (fun i => ∑ ν, (Λ i.2 ν : ℂ) * x (i.1, ν)) P := by
  change eval x (eval₂ C (fun i => ∑ ν, C (Λ i.2 ν : ℂ) * X (i.1, ν)) P) = _
  rw [eval₂_comp_left (eval x)]
  have h : (eval x).comp C = RingHom.id ℂ := by ext a; simp
  rw [h]
  congr 1
  funext i
  simp [Function.comp_apply]

/-- Lorentz substitution does not raise polynomial degree. -/
theorem totalDegree_lorentzSubst_le {L : ℕ} (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) : (lorentzSubst Λ P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_eval₂Hom_le_loopWick
  intro i
  apply totalDegree_finsetSum_le
  intro ν _
  exact (totalDegree_mul _ _).trans (by simp)

/-- The formal directional derivative of a polynomial in a complex direction. -/
@[expose] noncomputable def wickCovDeriv {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (P : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  ∑ j, C (c j) * pderiv j P

/-- Directional differentiation lowers positive degree by at least one. -/
theorem totalDegree_wickCovDeriv_le {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (P : MvPolynomial ι ℂ) :
    (wickCovDeriv c P).totalDegree ≤ P.totalDegree - 1 := by
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by simpa using loopWick_pderiv_totalDegree_le P j)

/-- Every directional derivative of a constant polynomial vanishes. -/
theorem wickCovDeriv_eq_zero_of_degree_zero {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (P : MvPolynomial ι ℂ) (hP : P.totalDegree = 0) :
    wickCovDeriv c P = 0 := by
  simp [wickCovDeriv, loopWick_pderiv_eq_zero_of_degree_zero P hP]

private theorem wickCovDeriv_C {ι : Type*} [Fintype ι] (c : ι → ℂ) (a : ℂ) :
    wickCovDeriv c (C a) = 0 := by simp [wickCovDeriv]

private theorem wickCovDeriv_add {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (P Q : MvPolynomial ι ℂ) :
    wickCovDeriv c (P + Q) = wickCovDeriv c P + wickCovDeriv c Q := by
  simp only [wickCovDeriv, map_add, mul_add, Finset.sum_add_distrib]

/-- Directional differentiation is additive in its direction. -/
theorem wickCovDeriv_add_dir {ι : Type*} [Fintype ι] (c d : ι → ℂ) (P : MvPolynomial ι ℂ) :
    wickCovDeriv (c + d) P = wickCovDeriv c P + wickCovDeriv d P := by
  simp only [wickCovDeriv, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- Scaling the direction scales the directional derivative. -/
theorem wickCovDeriv_smul_dir {ι : Type*} [Fintype ι] (a : ℂ) (c : ι → ℂ)
    (P : MvPolynomial ι ℂ) :
    wickCovDeriv (a • c) P = C a * wickCovDeriv c P := by
  simp only [wickCovDeriv, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]

private theorem wickCovDeriv_mul {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (P Q : MvPolynomial ι ℂ) :
    wickCovDeriv c (P * Q) = wickCovDeriv c P * Q + P * wickCovDeriv c Q := by
  simp only [wickCovDeriv, pderiv_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring

/-- A coordinate function has directional derivative equal to the corresponding component. -/
theorem wickCovDeriv_X {ι : Type*} [Fintype ι] (c : ι → ℂ) (i : ι) :
    wickCovDeriv c (X i) = C (c i) := by
  classical
  simp [wickCovDeriv, pderiv_X, Pi.single_apply, mul_ite]

/-- Chain rule for polynomial substitutions with constant directional derivatives. -/
theorem wickCovDeriv_aeval {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : κ → ℂ) (d : ι → ℂ) (g : ι → MvPolynomial κ ℂ)
    (hg : ∀ i, wickCovDeriv c (g i) = C (d i)) (P : MvPolynomial ι ℂ) :
    wickCovDeriv c (aeval g P) = aeval g (wickCovDeriv d P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [wickCovDeriv_C]
  | add P Q hp hq => simp only [map_add, wickCovDeriv_add, hp, hq]
  | mul_X P i hp => simp [map_mul, wickCovDeriv_mul, wickCovDeriv_X, hp, hg]

/-- The directional derivative of a finite linear combination of coordinates. -/
theorem wickCovDeriv_sum_C_mul_X {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ι → ℂ) (a : κ → ℂ) (i : κ → ι) :
    wickCovDeriv c (∑ j, C (a j) * X (i j)) = C (∑ j, a j * c (i j)) := by
  classical
  have h (s : Finset κ) :
      wickCovDeriv c (∑ j ∈ s, C (a j) * X (i j)) = C (∑ j ∈ s, a j * c (i j)) := by
    induction s using Finset.induction_on with
    | empty => simp [wickCovDeriv]
    | insert j s hj ih =>
      simp [Finset.sum_insert hj, wickCovDeriv_add, wickCovDeriv_mul, wickCovDeriv_C,
        wickCovDeriv_X, ih]
  exact h Finset.univ

/-- Chain rule for the Lorentz substitution. -/
theorem wickCovDeriv_lorentzSubst {L : ℕ} (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (c : Fin L × Fin 4 → ℂ) (P : MvPolynomial (Fin L × Fin 4) ℂ) :
    wickCovDeriv c (lorentzSubst Λ P) =
      lorentzSubst Λ (wickCovDeriv (fun i => ∑ ν, (Λ i.2 ν : ℂ) * c (i.1, ν)) P) :=
  wickCovDeriv_aeval _ _ _ (fun _ => wickCovDeriv_sum_C_mul_X _ _ _) P

end QED.Integration.LoopWick
