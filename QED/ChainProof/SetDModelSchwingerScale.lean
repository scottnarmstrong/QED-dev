/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopParamNumerator
import QED.Integration.TwoLoopParametricAlgebra

/-!
# Scaling the Schwinger parameters in the completed square

Scaling all parameters multiplies the kinetic form and the remainder by the
same factor. The affine shift is unchanged.
-/

public section

open Matrix
open QED.Integration.LoopParam
open QED.Integration.LoopWick (euclQuad)

namespace QED.ChainProof.SetDModel

variable {L m : ℕ} (a : Fin (m + 1) → Fin L → ℝ)
  (p : Fin (m + 1) → Fin 4 → ℝ) (z : Fin (m + 1) → ℝ)

/-- The Symanzik matrix is linear under a common rescaling of the parameters. -/
theorem sdModel_symanzikMatrix_ray_smul (t : ℝ) :
    symanzikMatrix a (t • z) = t • symanzikMatrix a z := by
  ext i j
  simp only [symanzikMatrix, of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem coefVec_ray_smul (q : Fin (m + 1) → ℝ) (t : ℝ) :
    coefVec a (t • z) q = t • coefVec a z q := by
  ext i
  simp only [coefVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem symanzikMatrix_inv_ray_smul {t : ℝ} (ht : t ≠ 0)
    (hA : (symanzikMatrix a z).det ≠ 0) :
    (symanzikMatrix a (t • z))⁻¹ = t⁻¹ • (symanzikMatrix a z)⁻¹ := by
  rw [sdModel_symanzikMatrix_ray_smul]
  exact Matrix.inv_smul' _ (Units.mk0 t ht) (isUnit_iff_ne_zero.mpr hA)

private theorem shift_column_ray_smul {t : ℝ} (ht : t ≠ 0)
    (hA : (symanzikMatrix a z).det ≠ 0) (q : Fin (m + 1) → ℝ) :
    (symanzikMatrix a (t • z))⁻¹ *ᵥ coefVec a (t • z) q =
      (symanzikMatrix a z)⁻¹ *ᵥ coefVec a z q := by
  rw [symanzikMatrix_inv_ray_smul a z ht hA, coefVec_ray_smul, smul_mulVec, mulVec_smul,
    smul_smul, inv_mul_cancel₀ ht, one_smul]

/-- Energy and spatial square-completion shifts are invariant along an orthant ray. -/
theorem sdModel_shift_ray_smul {t : ℝ} (ht : t ≠ 0) (hA : (symanzikMatrix a z).det ≠ 0) :
    energyShift a p (t • z) = energyShift a p z ∧
      spatialShift a p (t • z) = spatialShift a p z := by
  refine ⟨shift_column_ray_smul a z ht hA _, ?_⟩
  funext s c
  exact congrFun (shift_column_ray_smul a z ht hA (fun i => p i c.succ)) s

private theorem minkowski_dot_ray_smul (t : ℝ) (u v : Fin 4 → ℝ) :
    Minkowski.dot (t • u) (t • v) = t ^ 2 * Minkowski.dot u v := by
  simp only [QED.Integration.TwoLoop.minkowski_dot_eq, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

private theorem symanzikVector_ray_smul (t : ℝ) (s : Fin L) :
    symanzikVector a p (t • z) s = t • symanzikVector a p z s := by
  funext μ
  exact congrFun (coefVec_ray_smul a z (fun i => p i μ) t) s

/-- The projective remainder is homogeneous of degree one in the parameters. -/
theorem sdModel_remainder_ray_smul (M : Fin (m + 1) → ℝ)
    {t : ℝ} (ht : t ≠ 0) (hA : (symanzikMatrix a z).det ≠ 0) :
    symanzikV a p M (t • z) = t * symanzikV a p M z := by
  simp only [symanzikV, symanzikMatrix_inv_ray_smul a z ht hA,
    symanzikVector_ray_smul, minkowski_dot_ray_smul, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    mul_sub, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp

/-- The completed Euclidean Schwinger denominator is homogeneous of degree one. -/
theorem sdModel_euclDenominator_ray_smul (M : Fin (m + 1) → ℝ)
    {t : ℝ} (ht : t ≠ 0) (hA : (symanzikMatrix a z).det ≠ 0) (ℓ : Fin L → Fin 4 → ℝ) :
    euclQuad (symanzikMatrix a (t • z)) ℓ + symanzikV a p M (t • z) =
      t * (euclQuad (symanzikMatrix a z) ℓ + symanzikV a p M z) := by
  rw [sdModel_remainder_ray_smul a p z M ht hA, sdModel_symanzikMatrix_ray_smul, mul_add]
  congr 1
  simp only [euclQuad, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

end QED.ChainProof.SetDModel
