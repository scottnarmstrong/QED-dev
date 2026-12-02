/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopParamNumerator
import QED.Integration.LoopWickEnergyPolynomial
import QED.Integration.LoopWickSpatial
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # The shifted Wick rotation on a single energy slice -/

public section

open Complex Matrix MeasureTheory MvPolynomial
open QED.Integration.LoopParam
open QED.Integration.LoopWick
open QED.Integration.Feynman (simplexPoint)
open QED.Integration.Spatial (quadForm)

namespace QED.ChainProof.SetDWard

private noncomputable def sdEnergyPoly {L : ℕ} (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (τ : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) : MvPolynomial (Fin L) ℂ :=
  eval₂Hom C (fun j => Fin.cases (X j.1 - C (τ j.1 : ℂ))
    (fun k => C (v j.1 k : ℂ)) j.2) P

private theorem sd_energyPoly_degree {L : ℕ} (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (τ : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :
    (sdEnergyPoly P τ v).totalDegree ≤ P.totalDegree := by
  apply totalDegree_eval₂Hom_le_loopWick
  rintro ⟨i, μ⟩
  induction μ using Fin.cases with
  | zero => exact (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X i)
  | succ k => simp

private theorem sd_energyPoly_eval {L : ℕ} (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (τ : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) (t : Fin L → ℂ) :
    eval t (sdEnergyPoly P τ v) =
      eval (fun j => Fin.cases (t j.1 - (τ j.1 : ℂ)) (fun k => (v j.1 k : ℂ)) j.2) P := by
  rw [sdEnergyPoly, map_eval₂Hom]
  have hC : (eval t).comp C = RingHom.id ℂ := by ext a; simp
  rw [hC]
  congr 2
  funext j
  obtain ⟨i, μ⟩ := j
  induction μ using Fin.cases <;> simp

private theorem sd_euclQuad_loopMomenta {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ)
    (t : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :
    euclQuad A (loopMomenta t v) = t ⬝ᵥ A *ᵥ t + quadForm A v := by
  have he : euclQuad A (loopMomenta t v) =
      ∑ μ : Fin 4, (fun s => loopMomenta t v s μ) ⬝ᵥ A *ᵥ (fun s => loopMomenta t v s μ) := by
    simp only [euclQuad, dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin 4)) (t := Finset.univ (α := Fin L))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm (s := Finset.univ (α := Fin 4)) (t := Finset.univ (α := Fin L))]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun μ _ => by ring
  rw [he, Fin.sum_univ_succ, quadForm_eq_columns_loopWick]
  simp only [loopMomenta, Fin.cons_zero, Fin.cons_succ]

/-- Rotate the energies at fixed spatial momentum, retaining the square-completion spatial
translation on the Euclidean side. -/
theorem sd_energyNumeratorValue_eq_wick_slice {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M : Fin (n + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ)
    {ε : ℝ} (hε : 0 < ε) (hdeg : P.totalDegree + L < 2 * (n + 1))
    (x : Fin n → ℝ) (hx : (symanzikMatrix a (simplexPoint x)).PosDef)
    (v : Fin L → Fin 3 → ℝ) :
    energyNumeratorValueLoopParam a p M P ε x v = I ^ L * ∫ t : Fin L → ℝ,
      euclNumeratorKernelLoopParam a p M P ε x
        (loopMomenta t (v + spatialShift a p (simplexPoint x))) := by
  let A := symanzikMatrix a (simplexPoint x)
  let τ := energyShift a p (simplexPoint x)
  let σ := spatialShift a p (simplexPoint x)
  let Q := sdEnergyPoly P τ v
  let w := shiftedConstLoopParam a p M ε x v
  have hW : w.im < 0 := by
    simpa only [w, shiftedConst_im_loopParam] using neg_lt_zero.mpr hε
  have hdegQ : Q.totalDegree + L < 2 * (n + 1) :=
    (Nat.add_le_add_right (sd_energyPoly_degree P τ v) L).trans_lt hdeg
  have he (t : Fin L → ℝ) : energyNumeratorKernelLoopParam a p M P ε x t v =
      eval (fun j => ((t + τ) j : ℂ)) Q *
        ((-((((t + τ) ⬝ᵥ A *ᵥ (t + τ)) : ℝ) : ℂ) + w) ^ (n + 1))⁻¹ := by
    rw [energyNumeratorKernelLoopParam, paramDenom_eq_loopParam a p M hx.det_pos.ne']
    congr 1
    rw [show Q = sdEnergyPoly P τ v from rfl, sd_energyPoly_eval]
    unfold loopParamEval
    apply congrArg (fun f => eval f P)
    funext j
    obtain ⟨i, μ⟩ := j
    induction μ using Fin.cases <;>
      simp [loopMomenta, Pi.add_apply]
  have hr (t : Fin L → ℝ) :
      eval (fun j => I * (t j : ℂ)) Q * ((((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + w) ^ (n + 1))⁻¹ =
        euclNumeratorKernelLoopParam a p M P ε x (loopMomenta t (v + σ)) := by
    simp only [euclNumeratorKernelLoopParam, sd_euclQuad_loopMomenta, ofReal_add, add_sub_assoc,
      add_assoc,
      A, w, shiftedConstLoopParam, σ]
    congr 1
    rw [show Q = sdEnergyPoly P τ v from rfl, sd_energyPoly_eval]
    apply congrArg (fun f => eval f P)
    funext j
    obtain ⟨i, μ⟩ := j
    induction μ using Fin.cases <;>
      simp [wickArg, loopParamShift, loopMomenta, τ, Pi.add_apply]
  simp only [σ] at hr
  simp only [energyNumeratorValueLoopParam, he, ← hr]
  rw [integral_add_right_eq_self (fun t : Fin L → ℝ =>
    eval (fun j => (t j : ℂ)) Q * ((-((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + w) ^ (n + 1))⁻¹) τ]
  exact integral_eval_inv_neg_quadratic_wick_loopWick hx hW Q hdegQ

end QED.ChainProof.SetDWard

end
