/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopParamNumerator
public import QED.Frozen.TwoLoop.JointEnergyFirstIntegrable
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Energy-first Fubini for the set (e) parametric integrals

The Wick rotation here acts only on the energy variables at each simplex point. The spatial
momenta stay in the original coordinates, allowing the rotated kernels to share a single
integrable majorant.
-/

public section

open Complex Matrix MeasureTheory MvPolynomial
open scoped Topology

namespace QED.ChainProof.SetELink

open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.LoopWick (integral_eval_inv_neg_quadratic_wick_loopWick)

variable {L m : ℕ}

private noncomputable def setEEnergySlice (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (τ : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) : MvPolynomial (Fin L) ℂ :=
  eval₂Hom C (fun j => Fin.cases (X j.1 - C (τ j.1 : ℂ)) (fun k => C (v j.1 k : ℂ)) j.2) P

private theorem setEEnergySlice_degree (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (τ : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :
    (setEEnergySlice P τ v).totalDegree ≤ P.totalDegree := by
  refine QED.Integration.LoopWick.totalDegree_eval₂Hom_le_loopWick P _ fun j => ?_
  cases j with
  | mk s c =>
    refine Fin.cases ?_ (fun _ => ?_) c
    · exact (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X s)
    · simp

private theorem setEEnergySlice_eval (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (τ : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) (q : Fin L → ℂ) :
    eval q (setEEnergySlice P τ v) =
      eval (fun j => Fin.cases (q j.1 - (τ j.1 : ℂ)) (fun k => (v j.1 k : ℂ)) j.2) P := by
  rw [setEEnergySlice, map_eval₂Hom]
  have h : (eval q).comp C = RingHom.id ℂ := by ext a; simp
  rw [h]
  congr 2
  funext j
  cases j with
  | mk s c => exact Fin.cases (by simp) (fun _ => by simp) c

variable (a : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
  (M : Fin (m + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ)

/-- The energy-rotated kernel at fixed spatial momentum, after completing the energy square. -/
@[expose] noncomputable def setERotatedSlice (ε : ℝ) (x : Fin m → ℝ)
    (v : Fin L → Fin 3 → ℝ) (t : Fin L → ℝ) : ℂ :=
  eval (fun j => Fin.cases (I * (t j.1 : ℂ) - (energyShift a p (simplexPoint x) j.1 : ℂ))
        (fun k => (v j.1 k : ℂ)) j.2) P *
    ((((t ⬝ᵥ symanzikMatrix a (simplexPoint x) *ᵥ t : ℝ) : ℂ) +
      shiftedConstLoopParam a p M ε x v) ^ (m + 1))⁻¹

/-- At each interior simplex point the energy integral is the rotated slice times I ^ L. -/
private theorem setE_energyValue_eq_rotatedSlice {ε : ℝ} (hε : 0 < ε)
    (hdeg : P.totalDegree + L < 2 * (m + 1)) {x : Fin m → ℝ}
    (hx : (symanzikMatrix a (simplexPoint x)).PosDef) (v : Fin L → Fin 3 → ℝ) :
    energyNumeratorValueLoopParam a p M P ε x v =
      I ^ L * ∫ t : Fin L → ℝ, setERotatedSlice a p M P ε x v t := by
  let A := symanzikMatrix a (simplexPoint x)
  let τ := energyShift a p (simplexPoint x)
  let z := shiftedConstLoopParam a p M ε x v
  let Q := setEEnergySlice P τ v
  have hz : z.im < 0 := by
    rw [show z.im = -ε from shiftedConst_im_loopParam a p M (ε := ε) x v]
    exact neg_lt_zero.mpr hε
  have hQ : Q.totalDegree + L < 2 * (m + 1) :=
    (Nat.add_le_add_right (setEEnergySlice_degree P τ v) _).trans_lt hdeg
  let f (t : Fin L → ℝ) := eval (fun s => (t s : ℂ)) Q *
    ((-((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + z) ^ (m + 1))⁻¹
  have hf (t : Fin L → ℝ) : energyNumeratorKernelLoopParam a p M P ε x t v = f (t + τ) := by
    rw [energyNumeratorKernelLoopParam, paramDenom_eq_loopParam a p M hx.det_pos.ne']
    congr 1
    dsimp only [loopParamEval, f, Q]
    rw [setEEnergySlice_eval]
    apply congrArg (fun q => eval q P)
    funext j
    cases j with
    | mk s c => exact Fin.cases (by simp [loopMomenta]) (fun _ => by simp [loopMomenta]) c
  simp only [energyNumeratorValueLoopParam, hf]
  rw [integral_add_right_eq_self f τ]
  dsimp only [f]
  rw [integral_eval_inv_neg_quadratic_wick_loopWick hx hz Q hQ]
  simp only [Q, setEEnergySlice_eval, setERotatedSlice, z, τ]

/-- Integrability of the real parameter-energy kernel and the rotated parameter-spacetime
kernel implies integrability in the energy-first prescription. -/
theorem jointEnergyFirstIntegrable_of_setE_parametric_kernels {ε : ℝ} (hε : 0 < ε)
    (hdeg : P.totalDegree + L < 2 * (m + 1))
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, a i s * y s = 0) → y = 0)
    (hEnergy : ∀ v : Fin L → Fin 3 → ℝ, Integrable
      (fun q : (Fin m → ℝ) × (Fin L → ℝ) =>
        energyNumeratorKernelLoopParam a p M P ε q.1 q.2 v)
      ((volume.restrict (simplexSet m)).prod volume))
    (hRot : Integrable
      (fun q : ((Fin m → ℝ) × (Fin L → Fin 3 → ℝ)) × (Fin L → ℝ) =>
        setERotatedSlice a p M P ε q.1.1 q.1.2 q.2)
      (((volume.restrict (simplexSet m)).prod volume).prod volume)) :
    QED.TwoLoop.jointEnergyFirstIntegrable L (fun ℓ =>
      loopParamEval P ℓ * ∏ i, (lineDenom a p M ε i ℓ)⁻¹) := by
  have hfey (t : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :
      loopParamEval P (loopMomenta t v) * ∏ i, (lineDenom a p M ε i (loopMomenta t v))⁻¹ =
        (m.factorial : ℂ) * ∫ x, energyNumeratorKernelLoopParam a p M P ε x t v
          ∂(volume.restrict (simplexSet m)) := by
    rw [QED.Integration.Feynman.prod_inv_eq_factorial_mul_integral_simplex (by
      intro i
      simp only [lineDenom, sub_im, ofReal_im, mul_im, ofReal_re, I_im, I_re,
        mul_one, mul_zero, add_zero, zero_sub]
      exact neg_lt_zero.mpr hε)]
    simp only [energyNumeratorKernelLoopParam, paramDenomLoopParam, integral_const_mul]
    ring
  have hval (v : Fin L → Fin 3 → ℝ) :
      (∫ t, loopParamEval P (loopMomenta t v) * ∏ i, (lineDenom a p M ε i (loopMomenta t v))⁻¹) =
        (m.factorial : ℂ) * ∫ x, energyNumeratorValueLoopParam a p M P ε x v
          ∂(volume.restrict (simplexSet m)) := by
    simp_rw [hfey, integral_const_mul, energyNumeratorValueLoopParam]
    rw [integral_integral_swap
      (f := fun x t => energyNumeratorKernelLoopParam a p M P ε x t v) (hEnergy v)]
  constructor
  · intro v
    change Integrable (fun t => loopParamEval P (loopMomenta t v) *
      ∏ i, (lineDenom a p M ε i (loopMomenta t v))⁻¹)
    simp_rw [hfey]
    exact (hEnergy v).integral_prod_right.const_mul _
  · change Integrable (fun v => ∫ t, loopParamEval P (loopMomenta t v) *
      ∏ i, (lineDenom a p M ε i (loopMomenta t v))⁻¹)
    simp only [hval]
    apply Integrable.const_mul
    refine (hRot.integral_prod_left.integral_prod_right.const_mul (I ^ L)).congr ?_
    filter_upwards with v
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_posDef_loopParam a hspan] with x hx
    exact (setE_energyValue_eq_rotatedSlice a p M P hε hdeg hx.2 v).symm

end QED.ChainProof.SetELink

end
