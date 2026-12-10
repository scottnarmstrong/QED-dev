/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelFamilyDenominator
public import QED.Integration.LoopWickRot
import QED.ChainProof.SetDModelSchwingerScale
import QED.ChainProof.SetDCovParam
import QED.Integration.TwoLoopParametricAlgebra

/-!
# Polynomial completion of the square in the canonical family

The real square-completion identity extends to the complex momentum
variables before the Wick argument is substituted. The ninth line remains
in the polynomial, including when its parameter is zero.
-/

public section

open Complex Matrix MvPolynomial
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Spatial (quadForm)
open QED.ThreeLoopD.SetDTrace (sdTraceDen)

namespace QED.ChainProof.SetDModel

private theorem affine_real (i : Fin 9) (k : Fin 3 → Fin 4 → ℝ) (μ : Fin 4) :
    sdModelFamilyAffine i (fun s ν => (k s ν : ℂ)) μ =
      (lineMomentum sdModelFamilyAlpha sdModelFamilyOffset i k μ : ℂ) := by
  simp only [sdModelFamilyAffine, lineMomentum, sdModelFamilyAlpha, ofReal_add, ofReal_sum,
    ofReal_mul, ofReal_intCast]
  congr 1
  induction μ using Fin.cases <;> simp [sdModelFamilyOffset]

/-- At real momenta the polynomial denominator equals the regulator-free line denominator. -/
theorem sdModel_loopParamEval_familyDen (i : Fin 9) (k : Fin 3 → Fin 4 → ℝ) :
    loopParamEval (sdModelFamilyDenPolynomial i) k =
      lineDenom sdModelFamilyAlpha sdModelFamilyOffset (fun i => (sdModelFamilyMass i : ℝ))
        0 i k := by
  unfold loopParamEval
  rw [sdModel_eval_familyDenPolynomial]
  change sdTraceDen (fun μ => (k 0 μ : ℂ)) (fun μ => (k 1 μ : ℂ)) (fun μ => (k 2 μ : ℂ)) i = _
  rw [← sdModel_familyQuadratic_eq_trace i (fun s μ => (k s μ : ℂ)), sdModelFamilyQuadratic]
  simp only [affine_real, lineDenom, QED.Integration.TwoLoop.minkowski_dot_self,
    ofReal_add, ofReal_neg, ofReal_sum, ofReal_pow, ofReal_natCast, ofReal_zero, zero_mul,
    sub_zero]

variable {L m : ℕ}

/-- Completed affine components in the loop momentum variables. -/
@[expose] noncomputable def sdModelCenteredVariable (a : Fin (m + 1) → Fin L → ℝ)
    (p : Fin (m + 1) → Fin 4 → ℝ) (z : Fin (m + 1) → ℝ)
    (j : Fin L × Fin 4) : MvPolynomial (Fin L × Fin 4) ℂ :=
  let τ := energyShift a p z
  let σ := spatialShift a p z
  X j + C (loopMomenta τ σ j.1 j.2 : ℂ)

/-- The completed Minkowski quadratic in the loop momentum variables. -/
@[expose] noncomputable def sdModelCompletedPolynomial (a : Fin (m + 1) → Fin L → ℝ)
    (p : Fin (m + 1) → Fin 4 → ℝ) (M : Fin (m + 1) → ℝ) (z : Fin (m + 1) → ℝ) :
    MvPolynomial (Fin L × Fin 4) ℂ :=
  let A := symanzikMatrix a z
  let Y := sdModelCenteredVariable a p z
  let V := symanzikV a p
    M z
  (∑ s, ∑ t, C (A s t : ℂ) *
    (-(Y (s, (0 : Fin 4)) * Y (t, (0 : Fin 4))) +
      ∑ c : Fin 3, Y (s, c.succ) * Y (t, c.succ))) + C (V : ℂ)

private theorem loopMomenta_columns (k : Fin L → Fin 4 → ℝ) :
    loopMomenta (fun s => k s 0) (fun s c => k s c.succ) = k := by
  funext s μ
  induction μ using Fin.cases <;> rfl

/-- The regulator-free combined denominator admits completion of the square
as an equality of loop polynomials on the normalized parameter slice. -/
private theorem completedPolynomial_eq
    (a : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) (D : Fin (m + 1) → MvPolynomial (Fin L × Fin 4) ℂ)
    (hD : ∀ i k, loopParamEval (D i) k = lineDenom a p M 0 i k)
    (z : Fin (m + 1) → ℝ) (hz : ∑ i, z i = 1)
    (hdet : symanzikU a z ≠ 0) :
    (∑ i, C (z i : ℂ) * D i) = sdModelCompletedPolynomial a p M z := by
  apply QED.ChainProof.SetDCov.loopParamEval_ext
  intro k
  let t (r : Fin L) := k r 0
  let v (r : Fin L) (c : Fin 3) := k r c.succ
  let A := symanzikMatrix a z
  let τ := energyShift a p z
  let σ := spatialShift a p z
  let V := symanzikV a p M z
  have hline (i : Fin (m + 1)) :
      eval (fun j => (k j.1 j.2 : ℂ)) (D i) =
        lineDenom a p M
          0 i k := hD i k
  have hh := sum_mul_lineDenom_eq a p
    M 0 hz hdet t v
  rw [show loopMomenta t v = k from loopMomenta_columns k] at hh
  simp only [ofReal_zero, zero_mul, sub_zero, ← ofReal_add] at hh
  unfold loopParamEval
  simp only [map_sum, map_mul, eval_C, hline, hh, sdModelCompletedPolynomial,
    sdModelCenteredVariable, map_add, eval_X, map_neg, loopMomenta,
    Fin.cons_zero, Fin.cons_succ]
  push_cast
  simp only [QED.Integration.Spatial.quadForm_eq_sum, dotProduct, mulVec,
    Pi.add_apply, Finset.mul_sum]
  push_cast
  rw [← add_assoc, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine congrArg (· + (V : ℂ)) (Finset.sum_congr rfl fun s _ => ?_)
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by
    simp only [mul_add, Finset.mul_sum]
    dsimp only [t, v]
    ring

private theorem completedPolynomial_smul
    (a : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) (t : ℝ) (ht : t ≠ 0) (z : Fin (m + 1) → ℝ)
    (hdet : symanzikU a z ≠ 0) :
    sdModelCompletedPolynomial a p M (t • z) =
      C (t : ℂ) * sdModelCompletedPolynomial a p M z := by
  obtain ⟨hτ, hσ⟩ := sdModel_shift_ray_smul a p z ht hdet
  have hV := sdModel_remainder_ray_smul a p z
    M ht hdet
  simp only [sdModelCompletedPolynomial, sdModelCenteredVariable, hτ, hσ, hV,
    sdModel_symanzikMatrix_ray_smul, Matrix.smul_apply, smul_eq_mul, ofReal_mul, map_mul,
    mul_add, Finset.mul_sum, mul_assoc]

/-- Completion of the square in the full parameter coordinates. -/
theorem sdModel_completedPolynomial_eq_of_sum_ne_zero
    (a : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) (D : Fin (m + 1) → MvPolynomial (Fin L × Fin 4) ℂ)
    (hD : ∀ i k, loopParamEval (D i) k = lineDenom a p M 0 i k) (z : Fin (m + 1) → ℝ)
    (hz : ∑ i, z i ≠ 0) (hdet : symanzikU a z ≠ 0) :
    (∑ i, C (z i : ℂ) * D i) = sdModelCompletedPolynomial a p M z := by
  let t := (∑ i, z i)⁻¹
  have ht : t ≠ 0 := inv_ne_zero hz
  have hs : ∑ i, (t • z) i = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, t, inv_mul_cancel₀ hz]
  have hdet' : symanzikU a (t • z) ≠ 0 := by
    rw [symanzikU, sdModel_symanzikMatrix_ray_smul, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ ht) hdet
  have hh := completedPolynomial_eq a p M D hD (t • z) hs hdet'
  rw [completedPolynomial_smul a p M t ht z hdet] at hh
  simp only [Pi.smul_apply, smul_eq_mul, ofReal_mul, map_mul, mul_assoc,
    ← Finset.mul_sum] at hh
  exact mul_left_cancel₀ (C_ne_zero.mpr (ofReal_ne_zero.mpr ht)) hh

/-- The shifted Wick argument used at an arbitrary parameter. -/
@[expose] noncomputable def sdModelShiftedWickArg (a : Fin (m + 1) → Fin L → ℝ)
    (p : Fin (m + 1) → Fin 4 → ℝ) (z : Fin (m + 1) → ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
    Fin L × Fin 4 → ℂ :=
  fun j => wickArg ℓ j - (loopMomenta (energyShift a p z)
    (spatialShift a p z) j.1 j.2 : ℂ)

/-- The real centered Euclidean form equals the Schwinger exponent
at the shifted Wick argument, including at the ninth face. -/
theorem sdModel_quadratic_wick_of_eval
    (a : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) (D : Fin (m + 1) → MvPolynomial (Fin L × Fin 4) ℂ)
    (hD : ∀ i k, loopParamEval (D i) k = lineDenom a p M 0 i k)
    (z : Fin (m + 1) → ℝ) (hz : ∑ i, z i ≠ 0)
    (hdet : symanzikU a z ≠ 0) (ℓ : Fin L → Fin 4 → ℝ) :
    (∑ i, (z i : ℂ) * eval (sdModelShiftedWickArg a p z ℓ) (D i)) =
      (euclQuad (symanzikMatrix a z) ℓ +
        symanzikV a p M z :
        ℝ) := by
  have hh := congrArg (eval (sdModelShiftedWickArg a p z ℓ))
    (sdModel_completedPolynomial_eq_of_sum_ne_zero a p M D hD z hz hdet)
  simp only [map_sum, map_mul, eval_C] at hh
  rw [hh]
  simp only [sdModelCompletedPolynomial, sdModelCenteredVariable, map_sum,
    map_mul, eval_C, map_add, map_neg, eval_X, sdModelShiftedWickArg, sub_add_cancel,
    ofReal_add, euclQuad, ofReal_sum, ofReal_mul]
  congr 1
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  congr 1
  rw [Fin.sum_univ_succ (f := fun μ : Fin 4 => (ℓ s μ : ℂ) * (ℓ r μ : ℂ))]
  simp only [wickArg, Fin.succ_ne_zero, ite_false, ite_true]
  have hI : -(I * (ℓ s 0 : ℂ) * (I * (ℓ r 0 : ℂ))) = (ℓ s 0 : ℂ) * (ℓ r 0 : ℂ) := by
    calc
      _ = -(I ^ 2 * ((ℓ s 0 : ℂ) * (ℓ r 0 : ℂ))) := by ring
      _ = _ := by rw [I_sq, neg_one_mul, neg_neg]
  rw [hI]

/-- Completed affine components in the canonical momentum variables. -/
@[expose] noncomputable def sdModelFamilyCenteredVariable (z : Fin 9 → ℝ)
    (j : Fin 3 × Fin 4) : MvPolynomial (Fin 3 × Fin 4) ℂ :=
  sdModelCenteredVariable sdModelFamilyAlpha sdModelFamilyOffset z j

/-- The completed Minkowski quadratic in the canonical momentum variables. -/
@[expose] noncomputable def sdModelFamilyCompletedPolynomial (z : Fin 9 → ℝ) :
    MvPolynomial (Fin 3 × Fin 4) ℂ :=
  let A := symanzikMatrix sdModelFamilyAlpha z
  let Y := sdModelFamilyCenteredVariable z
  let V := symanzikV sdModelFamilyAlpha sdModelFamilyOffset
    (fun i => (sdModelFamilyMass i : ℝ)) z
  (∑ s, ∑ t, C (A s t : ℂ) *
    (-(Y (s, (0 : Fin 4)) * Y (t, (0 : Fin 4))) +
      ∑ c : Fin 3, Y (s, c.succ) * Y (t, c.succ))) + C (V : ℂ)

/-- Completion of the canonical family square on the normalized slice. -/
theorem sdModel_familyCompletedPolynomial_eq (z : Fin 9 → ℝ) (hz : ∑ i, z i = 1)
    (hdet : symanzikU sdModelFamilyAlpha z ≠ 0) :
    (∑ i, C (z i : ℂ) * sdModelFamilyDenPolynomial i) = sdModelFamilyCompletedPolynomial z :=
  completedPolynomial_eq sdModelFamilyAlpha sdModelFamilyOffset
    (fun i => (sdModelFamilyMass i : ℝ)) sdModelFamilyDenPolynomial
    sdModel_loopParamEval_familyDen z hz hdet

/-- Completion of the canonical family square in the full parameter coordinates. -/
theorem sdModel_familyCompletedPolynomial_eq_of_sum_ne_zero (z : Fin 9 → ℝ)
    (hz : ∑ i, z i ≠ 0) (hdet : symanzikU sdModelFamilyAlpha z ≠ 0) :
    (∑ i, C (z i : ℂ) * sdModelFamilyDenPolynomial i) = sdModelFamilyCompletedPolynomial z :=
  sdModel_completedPolynomial_eq_of_sum_ne_zero sdModelFamilyAlpha sdModelFamilyOffset
    (fun i => (sdModelFamilyMass i : ℝ)) sdModelFamilyDenPolynomial
    sdModel_loopParamEval_familyDen z hz hdet

/-- The shifted Wick argument used at an arbitrary canonical parameter. -/
@[expose] noncomputable def sdModelFamilyWickArg (z : Fin 9 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    Fin 3 × Fin 4 → ℂ :=
  fun j => wickArg ℓ j - (loopMomenta (energyShift sdModelFamilyAlpha sdModelFamilyOffset z)
    (spatialShift sdModelFamilyAlpha sdModelFamilyOffset z) j.1 j.2 : ℂ)

/-- The real centered Euclidean form equals the family Schwinger exponent
at the shifted Wick argument, including at the ninth face. -/
theorem sdModel_familyQuadratic_wick (z : Fin 9 → ℝ) (hz : ∑ i, z i ≠ 0)
    (hdet : symanzikU sdModelFamilyAlpha z ≠ 0) (ℓ : Fin 3 → Fin 4 → ℝ) :
    (∑ i, (z i : ℂ) * eval (sdModelFamilyWickArg z ℓ) (sdModelFamilyDenPolynomial i)) =
      (euclQuad (symanzikMatrix sdModelFamilyAlpha z) ℓ +
        symanzikV sdModelFamilyAlpha sdModelFamilyOffset (fun i => (sdModelFamilyMass i : ℝ)) z :
        ℝ) :=
  sdModel_quadratic_wick_of_eval sdModelFamilyAlpha sdModelFamilyOffset
    (fun i => (sdModelFamilyMass i : ℝ)) sdModelFamilyDenPolynomial
    sdModel_loopParamEval_familyDen z hz hdet ℓ

end QED.ChainProof.SetDModel
