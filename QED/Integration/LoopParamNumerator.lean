/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopParam
public import QED.Integration.LoopWickJoint
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Feynman parametrization with polynomial numerators

Absolute convergence for the two exchanges arises from separate mixed integrability
hypotheses. The total degree controls the Wick theorem at each interior simplex point.
-/

public section

open Complex MeasureTheory Set Matrix Filter
open MvPolynomial

namespace QED.Integration.LoopParam

open Feynman (simplexSet simplexPoint)
open LoopWick (minkQuad euclQuad wickArg)

variable {L m : ℕ}

@[expose] noncomputable def loopParamEval (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (ℓ : Fin L → Fin 4 → ℝ) : ℂ :=
  eval (fun j => (ℓ j.1 j.2 : ℂ)) P

/-- The shift appearing in the completed square, with energy in coordinate zero. -/
@[expose] noncomputable def loopParamShift (α : Fin (m + 1) → Fin L → ℝ)
    (p : Fin (m + 1) → Fin 4 → ℝ) (x : Fin m → ℝ) : Fin L → Fin 4 → ℝ :=
  loopMomenta (energyShift α p (simplexPoint x)) (spatialShift α p (simplexPoint x))

variable (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ) (M : Fin (m + 1) → ℝ)

@[expose] noncomputable def energyNumeratorKernelLoopParam
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (ε : ℝ) (x : Fin m → ℝ)
    (t : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) : ℂ :=
  loopParamEval P (loopMomenta t v) * (paramDenomLoopParam α p M ε x t v ^ (m + 1))⁻¹

@[expose] noncomputable def energyNumeratorValueLoopParam
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (ε : ℝ) (x : Fin m → ℝ)
    (v : Fin L → Fin 3 → ℝ) : ℂ :=
  ∫ t : Fin L → ℝ, energyNumeratorKernelLoopParam α p M P ε x t v

/-- Evaluating the numerator at the Wick-rotated momentum with the square-completion shift. -/
@[expose] noncomputable def euclNumeratorKernelLoopParam
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (ε : ℝ) (x : Fin m → ℝ)
    (ℓE : Fin L → Fin 4 → ℝ) : ℂ :=
  eval (fun j => wickArg ℓE j - (loopParamShift α p x j.1 j.2 : ℂ)) P *
    (((euclQuad (symanzikMatrix α (simplexPoint x)) ℓE : ℂ) +
      (symanzikV α p M (simplexPoint x) : ℂ) - (ε : ℂ) * I) ^ (m + 1))⁻¹

private noncomputable def translateNumeratorLoopParam (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (σ : Fin L → Fin 4 → ℝ) : MvPolynomial (Fin L × Fin 4) ℂ :=
  eval₂Hom C (fun j => X j - C (σ j.1 j.2 : ℂ)) P

private theorem eval_translateNumerator_loopParam (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (σ : Fin L → Fin 4 → ℝ) (q : Fin L × Fin 4 → ℂ) :
    eval q (translateNumeratorLoopParam P σ) = eval (fun j => q j - (σ j.1 j.2 : ℂ)) P := by
  change eval q (eval₂ C (fun j => X j - C (σ j.1 j.2 : ℂ)) P) = _
  rw [← eval_assoc]
  change eval (fun j => eval q (X j - C (σ j.1 j.2 : ℂ))) P = _
  simp only [map_sub, eval_X, eval_C]

private theorem degree_translateNumerator_loopParam (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (σ : Fin L → Fin 4 → ℝ) :
    (translateNumeratorLoopParam P σ).totalDegree ≤ P.totalDegree := by
  refine LoopWick.totalDegree_eval₂Hom_le_loopWick P _ fun j => ?_
  exact (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X j)

private theorem loopMomenta_add_loopParam (t τ : Fin L → ℝ) (v σ : Fin L → Fin 3 → ℝ) :
    loopMomenta (t + τ) (v + σ) = loopMomenta t v + loopMomenta τ σ := by
  funext s μ
  induction μ using Fin.cases <;> rfl

private theorem integral_energyNumeratorValue_eq_eucl_loopParam
    (P : MvPolynomial (Fin L × Fin 4) ℂ) {ε : ℝ} (hε : 0 < ε)
    (hdeg : P.totalDegree + 4 * L < 2 * (m + 1))
    (x : Fin m → ℝ) (hx : (symanzikMatrix α (simplexPoint x)).PosDef) :
    (∫ v, energyNumeratorValueLoopParam α p M P ε x v) =
      I ^ L * ∫ ℓE, euclNumeratorKernelLoopParam α p M P ε x ℓE := by
  let A := symanzikMatrix α (simplexPoint x)
  let w : ℂ := (symanzikV α p M (simplexPoint x) : ℂ) - (ε : ℂ) * I
  let Q := translateNumeratorLoopParam P (loopParamShift α p x)
  have hw : w.im < 0 := by simp [w, hε]
  have hQ : Q.totalDegree + 4 * L < 2 * (m + 1) :=
    (Nat.add_le_add_right (degree_translateNumerator_loopParam P _) _).trans_lt hdeg
  let f (t : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :=
    loopParamEval Q (loopMomenta t v) * (((minkQuad A (loopMomenta t v) : ℂ) + w) ^ (m + 1))⁻¹
  have hf (t : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :
      energyNumeratorKernelLoopParam α p M P ε x t v =
        f (t + energyShift α p (simplexPoint x)) (v + spatialShift α p (simplexPoint x)) := by
    simp only [energyNumeratorKernelLoopParam,
      paramDenom_eq_minkQuad_loopParam α p M hx.det_pos.ne']
    congr 1
    dsimp only [f, loopParamEval, Q]
    rw [eval_translateNumerator_loopParam, loopMomenta_add_loopParam]
    apply congrArg (fun q => eval q P)
    funext j
    simp [loopParamShift, Pi.add_apply]
  simp only [energyNumeratorValueLoopParam, hf]
  have ht (v : Fin L → Fin 3 → ℝ) :
      (∫ t, f (t + energyShift α p (simplexPoint x)) v) = ∫ t, f t v :=
    integral_add_right_eq_self (fun t => f t v) _
  simp only [ht]
  rw [integral_add_right_eq_self (fun v => ∫ t, f t v)]
  change QED.TwoLoop.jointEnergyFirstIntegral L
    (fun ℓ => loopParamEval Q ℓ * (((minkQuad A ℓ : ℂ) + w) ^ (m + 1))⁻¹) = _
  have hA : A.PosDef := hx
  simp only [loopParamEval]
  rw [LoopWick.jointEnergyFirstIntegral_eval_mul_inv_minkQuad_pow hA hw Q hQ]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ℓ => ?_)
  dsimp only
  rw [show Q = translateNumeratorLoopParam P (loopParamShift α p x) from rfl,
    eval_translateNumerator_loopParam]
  simp only [euclNumeratorKernelLoopParam, A, w, add_sub_assoc]

/-- Feynman parametrization of a polynomial numerator, with both exchanges justified. -/
theorem jointEnergyFirstIntegral_eval_prod_inv_lineDenom_of_integrable
    (P : MvPolynomial (Fin L × Fin 4) ℂ) {ε : ℝ} (hε : 0 < ε)
    (hdeg : P.totalDegree + 4 * L < 2 * (m + 1))
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, α i s * y s = 0) → y = 0)
    (_hOuter : Integrable (fun v : Fin L → Fin 3 → ℝ => ∫ t : Fin L → ℝ,
      loopParamEval P (loopMomenta t v) * ∏ i, (lineDenom α p M ε i (loopMomenta t v))⁻¹))
    (hEnergy : ∀ᵐ v : Fin L → Fin 3 → ℝ, Integrable
      (fun q : (Fin m → ℝ) × (Fin L → ℝ) => energyNumeratorKernelLoopParam α p M P ε q.1 q.2 v)
      ((volume.restrict (simplexSet m)).prod volume))
    (hSpace : Integrable
      (fun q : (Fin m → ℝ) × (Fin L → Fin 3 → ℝ) =>
        energyNumeratorValueLoopParam α p M P ε q.1 q.2)
      ((volume.restrict (simplexSet m)).prod volume)) :
    QED.TwoLoop.jointEnergyFirstIntegral L
      (fun ℓ => loopParamEval P ℓ * ∏ i, (lineDenom α p M ε i ℓ)⁻¹) =
      (m.factorial : ℂ) * ∫ x in simplexSet m,
        I ^ L * ∫ ℓE, euclNumeratorKernelLoopParam α p M P ε x ℓE := by
  have hinner : ∀ᵐ v : Fin L → Fin 3 → ℝ,
      (∫ t : Fin L → ℝ, loopParamEval P (loopMomenta t v) *
        ∏ i, (lineDenom α p M ε i (loopMomenta t v))⁻¹) =
      (m.factorial : ℂ) * ∫ x in simplexSet m, energyNumeratorValueLoopParam α p M P ε x v := by
    filter_upwards [hEnergy] with v hv
    have hfey (t : Fin L → ℝ) :
        loopParamEval P (loopMomenta t v) * ∏ i, (lineDenom α p M ε i (loopMomenta t v))⁻¹ =
          (m.factorial : ℂ) * ∫ x in simplexSet m,
            energyNumeratorKernelLoopParam α p M P ε x t v := by
      have h := Feynman.prod_inv_eq_factorial_mul_integral_simplex
        (a := fun i => lineDenom α p M ε i (loopMomenta t v)) (fun i => by
          simp only [lineDenom, sub_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero,
            add_zero, zero_sub]
          exact neg_lt_zero.mpr hε)
      rw [h]
      simp only [paramDenomLoopParam, energyNumeratorKernelLoopParam, integral_const_mul]
      ring
    simp only [hfey, integral_const_mul, energyNumeratorValueLoopParam]
    rw [integral_integral_swap
      (f := fun x t => energyNumeratorKernelLoopParam α p M P ε x t v) hv]
  rw [QED.TwoLoop.jointEnergyFirstIntegral]
  change (∫ v, ∫ t, loopParamEval P (loopMomenta t v) *
    ∏ i, (lineDenom α p M ε i (loopMomenta t v))⁻¹) = _
  rw [integral_congr_ae hinner, integral_const_mul, ← integral_integral_swap
    (f := fun x v => energyNumeratorValueLoopParam α p M P ε x v) hSpace]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_posDef_loopParam α hspan] with x ⟨_, hx⟩
  exact integral_energyNumeratorValue_eq_eucl_loopParam α p M P hε hdeg x hx

end QED.Integration.LoopParam
