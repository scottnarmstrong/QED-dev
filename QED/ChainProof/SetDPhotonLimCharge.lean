/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPauliValue

/-! # Charge scaling of the set (d) Pauli projection -/

public section

open Complex Matrix
open QED.ChainProof.SetDWard
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.ChainProof.SetDPauli

private theorem sd_softVertexNorm_charge (e : ℝ) :
    sdSoftVertexNorm e = (e : ℂ) ^ 7 * sdSoftVertexNorm 1 := by
  simp only [sdSoftVertexNorm, ofReal_one, mul_one, mul_pow]
  ring

private theorem sd_softTensor_charge (e m mγ Λ M : ℝ) (p' p : Fin 4 → ℝ) :
    sdSoftTensor e m mγ Λ M p' p =
      (e : ℂ) ^ 7 • sdSoftTensor 1 m mγ Λ M p' p := by
  ext μ ρ α β
  simp only [sdSoftTensor, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
    sd_softVertexNorm_charge e, mul_assoc]

private theorem sd_physicalSoftTensor_charge (e m M : ℝ) (γ : Fin 3 → ℝ) :
    sdPhysicalSoftTensor e m M γ = (e : ℂ) ^ 7 • sdPhysicalSoftTensor 1 m M γ := by
  ext μ ρ α β
  simp only [sdPhysicalSoftTensor, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
    sd_softVertexNorm_charge e, mul_assoc]

private theorem sd_derivativePauliValueDir_charge (e m : ℝ) (u : Fin 4 → ℝ)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    derivativePauliValueDir e m u ((e : ℂ) ^ 7 • W) =
      (e : ℂ) ^ 6 * derivativePauliValueDir 1 m u W := by
  by_cases he : e = 0
  · subst e
    simp [derivativePauliValueDir]
  have he' : (e : ℂ) ≠ 0 := ofReal_ne_zero.mpr he
  have hf : (e : ℂ) ^ 7 * (e : ℂ)⁻¹ = (e : ℂ) ^ 6 := by
    rw [show (7 : ℕ) = 6 + 1 from rfl, pow_succ, mul_assoc, mul_inv_cancel₀ he', mul_one]
  rw [← hf]
  unfold derivativePauliValueDir
  simp only [ofReal_one, one_mul, Pi.smul_apply, smul_comm _ ((e : ℂ) ^ 7),
    ← Finset.smul_sum, smul_mul, trace_smul, smul_eq_mul, ← Finset.mul_sum]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- At fixed mass the charge dependence of the projected, order-seven tensor is (e^6). -/
theorem sd_covariantPauliValue_charge (e m : ℝ)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    covariantPauliValue e m ((e : ℂ) ^ 7 • W) =
      (e : ℂ) ^ 6 * covariantPauliValue 1 m W := by
  simp only [covariantPauliValue, sd_derivativePauliValueDir_charge]
  ring

private theorem sd_pauli_normalization_cancel {e : ℝ} (he : e ≠ 0) (z : ℂ) :
    (64 * Real.pi ^ 6 / e ^ 6) * ((e : ℂ) ^ 6 * z).re = (64 * Real.pi ^ 6) * z.re := by
  rw [← ofReal_pow, re_ofReal_mul]
  field_simp [he]

/-- The nonzero charge cancels from the normalized fixed-regulator Pauli value. -/
theorem sd_pauliFlavour_charge_one {e : ℝ} (he : e ≠ 0) (m mγ Λ M : ℝ) :
    sdPauliFlavour e m mγ Λ M = sdPauliFlavour 1 m mγ Λ M := by
  unfold sdPauliFlavour
  rw [sd_softTensor_charge e, sd_covariantPauliValue_charge, sd_pauli_normalization_cancel he]
  simp only [one_pow, div_one]

/-- The normalized massless expression gives the same value at every nonzero charge. -/
theorem sd_Ainf_eq_normalized {e : ℝ} (he : e ≠ 0) (m M : ℝ) :
    Ainf (m := m) M = (64 * Real.pi ^ 6 / e ^ 6) *
      (covariantPauliValue e m (sdPhysicalSoftTensor e m M 0)).re := by
  rw [sd_physicalSoftTensor_charge e, sd_covariantPauliValue_charge,
    sd_pauli_normalization_cancel he, Ainf]

end QED.ChainProof.SetDPauli

end
