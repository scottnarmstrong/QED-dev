/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCovNumerator
public import QED.Algebra.ChargeConjugation
import QED.Algebra.SandwichReductionMirror

/-! # Reversal of the closed trace by charge conjugation -/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Algebra.DiracTrace QED.Dirac QED.OneLoop

/-- Transpose in the charge-conjugated Dirac basis. -/
@[expose] def sdTraceChargeTranspose (A : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ := chargeConj * A.transpose * chargeConj

/-- Charge-transposition reverses the order of multiplication. -/
theorem sdTraceChargeTranspose_mul (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    sdTraceChargeTranspose (A * B) = sdTraceChargeTranspose B * sdTraceChargeTranspose A := by
  simp only [sdTraceChargeTranspose, Matrix.transpose_mul, Matrix.mul_assoc]
  have h : chargeConj * (chargeConj * (A.transpose * chargeConj)) =
      A.transpose * chargeConj := by
    rw [← Matrix.mul_assoc, chargeConj_mul_self, Matrix.one_mul]
  rw [h]

/-- Charge transposition preserves the trace. -/
theorem sdTraceChargeTranspose_trace (A : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix.trace (sdTraceChargeTranspose A) = Matrix.trace A := by
  rw [sdTraceChargeTranspose, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    chargeConj_mul_self, Matrix.one_mul, Matrix.trace_transpose]

/-- Charge transposition reverses the sign of a gamma matrix. -/
theorem sdTraceChargeTranspose_gamma (i : Fin 4) :
    sdTraceChargeTranspose (gamma i) = -gamma i :=
  chargeConj_mul_transpose_gamma_mul_chargeConj i

/-- A complex slash reverses sign with the vector. -/
theorem sdTraceSlash_neg (p : Fin 4 → ℂ) : slashV (-p) = -slashV p := by
  simp [slashV, Pi.neg_apply, Finset.sum_neg_distrib]

private theorem charge_transpose_slash (p : Fin 4 → ℂ) :
    sdTraceChargeTranspose (slashV p) = -slashV p := by
  simp only [sdTraceChargeTranspose, slashV, Matrix.transpose_sum, Matrix.transpose_smul,
    Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    chargeConj_mul_transpose_gamma_mul_chargeConj, smul_neg, Finset.sum_neg_distrib]

/-- A unit numerator reverses its momentum under charge transposition. -/
theorem sdTraceChargeTranspose_numerator (p : Fin 4 → ℂ) :
    sdTraceChargeTranspose (sdUnitNumerator p) = sdUnitNumerator (-p) := by
  have h := charge_transpose_slash p
  simp only [sdTraceChargeTranspose, sdUnitNumerator, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, chargeConj_mul_self, sdTraceSlash_neg] at h ⊢
  rw [h]

/-- The selected insertion of ordering 132 is the reversed insertion of 123. -/
theorem sdTraceClosedReverse_132_2 (k₁ k₂ L : Fin 4 → ℂ) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) :
    sdTraceClosed 1 2 k₁ k₂ L a u ρ = -sdTraceClosed 0 2 k₁ k₂ L a ρ u := by
  conv_rhs =>
    arg 1
    unfold sdTraceClosed
    rw [← sdTraceChargeTranspose_trace]
  simp [sdTraceClosed, sdTraceRouteSign, sdTraceLoopOrder, sdTracePhotonOrder, sdCanonicalLoop,
    sdTraceChargeTranspose_mul, sdTraceChargeTranspose_gamma, sdTraceChargeTranspose_numerator,
    Matrix.mul_assoc, add_comm, add_left_comm]
  simpa [Matrix.mul_assoc, add_comm, add_left_comm] using Matrix.trace_mul_comm
    (gamma ρ *
        sdUnitNumerator (-(L + k₁)) *
        gamma (a 1) *
        sdUnitNumerator (-(L + k₁ + k₂)) *
        gamma (a 2) *
        sdUnitNumerator (-L) *
        gamma u)
    (sdUnitNumerator (-L) *
        gamma (a 0) *
        sdUnitNumerator (-(L + k₁)))

/-- The selected insertion of ordering 213 is the reversed insertion of 123. -/
theorem sdTraceClosedReverse_213_1 (k₁ k₂ L : Fin 4 → ℂ) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) :
    sdTraceClosed 2 1 k₁ k₂ L a u ρ = -sdTraceClosed 0 1 k₁ k₂ L a ρ u := by
  conv_rhs =>
    arg 1
    unfold sdTraceClosed
    rw [← sdTraceChargeTranspose_trace]
  simp [sdTraceClosed, sdTraceRouteSign, sdTraceLoopOrder, sdTracePhotonOrder, sdCanonicalLoop,
    sdTraceChargeTranspose_mul, sdTraceChargeTranspose_gamma, sdTraceChargeTranspose_numerator,
    Matrix.mul_assoc, add_comm, add_left_comm]
  simpa [Matrix.mul_assoc, add_comm, add_left_comm] using Matrix.trace_mul_comm
    (gamma ρ *
        sdUnitNumerator (-(L + k₁ + k₂)) *
        gamma (a 2) *
        sdUnitNumerator (-L) *
        gamma u)
    (sdUnitNumerator (-L) *
        gamma (a 0) *
        sdUnitNumerator (-(L + k₁)) *
        gamma (a 1) *
        sdUnitNumerator (-(L + k₁ + k₂)))

/-- The selected insertion of ordering 231 is the reversed insertion of 213. -/
theorem sdTraceClosedReverse_231_2 (k₁ k₂ L : Fin 4 → ℂ) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) :
    sdTraceClosed 3 2 k₁ k₂ L a u ρ = -sdTraceClosed 2 2 k₁ k₂ L a ρ u := by
  conv_rhs =>
    arg 1
    unfold sdTraceClosed
    rw [← sdTraceChargeTranspose_trace]
  simp [sdTraceClosed, sdTraceRouteSign, sdTraceLoopOrder, sdTracePhotonOrder, sdCanonicalLoop,
    sdTraceChargeTranspose_mul, sdTraceChargeTranspose_gamma, sdTraceChargeTranspose_numerator,
    Matrix.mul_assoc, add_comm, add_left_comm]
  simpa [Matrix.mul_assoc, add_comm, add_left_comm] using Matrix.trace_mul_comm
    (gamma ρ *
        sdUnitNumerator (L + k₁) *
        gamma (a 0) *
        sdUnitNumerator L *
        gamma (a 2) *
        sdUnitNumerator (L + k₁ + k₂) *
        gamma u)
    (sdUnitNumerator (L + k₁ + k₂) *
        gamma (a 1) *
        sdUnitNumerator (L + k₁))

/-- The selected insertion of ordering 231 is the reversed insertion of 132. -/
theorem sdTraceClosedReverse_231_3 (k₁ k₂ L : Fin 4 → ℂ) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) :
    sdTraceClosed 3 3 k₁ k₂ L a u ρ = -sdTraceClosed 1 3 k₁ k₂ L a ρ u := by
  conv_rhs =>
    arg 1
    unfold sdTraceClosed
    rw [← sdTraceChargeTranspose_trace]
  simp [sdTraceClosed, sdTraceRouteSign, sdTraceLoopOrder, sdTracePhotonOrder, sdCanonicalLoop,
    sdTraceChargeTranspose_mul, sdTraceChargeTranspose_gamma, sdTraceChargeTranspose_numerator,
    Matrix.mul_assoc, add_comm, add_left_comm]
  simpa [Matrix.mul_assoc, add_comm, add_left_comm] using Matrix.trace_mul_comm
    (gamma ρ *
        sdUnitNumerator (L + k₁) *
        gamma (a 0) *
        sdUnitNumerator L *
        gamma (a 2) *
        sdUnitNumerator (L + k₁ + k₂) *
        gamma (a 1) *
        sdUnitNumerator (L + k₁) *
        gamma u)
    (sdUnitNumerator (L + k₁))

/-- The selected insertion of ordering 312 is the reversed insertion of 213. -/
theorem sdTraceClosedReverse_312_3 (k₁ k₂ L : Fin 4 → ℂ) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) :
    sdTraceClosed 4 3 k₁ k₂ L a u ρ = -sdTraceClosed 2 3 k₁ k₂ L a ρ u := by
  conv_rhs =>
    arg 1
    unfold sdTraceClosed
    rw [← sdTraceChargeTranspose_trace]
  simp [sdTraceClosed, sdTraceRouteSign, sdTraceLoopOrder, sdTracePhotonOrder, sdCanonicalLoop,
    sdTraceChargeTranspose_mul, sdTraceChargeTranspose_gamma, sdTraceChargeTranspose_numerator,
    Matrix.mul_assoc, add_comm, add_left_comm]
  simpa [Matrix.mul_assoc, add_comm, add_left_comm] using Matrix.trace_mul_comm
    (gamma ρ *
        sdUnitNumerator (L + k₁ + k₂) *
        gamma (a 1) *
        sdUnitNumerator (L + k₁) *
        gamma (a 0) *
        sdUnitNumerator L *
        gamma (a 2) *
        sdUnitNumerator (L + k₁ + k₂) *
        gamma u)
    (sdUnitNumerator (L + k₁ + k₂))

/-- The selected insertion of ordering 321 is the reversed insertion of 123. -/
theorem sdTraceClosedReverse_321_3 (k₁ k₂ L : Fin 4 → ℂ) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) :
    sdTraceClosed 5 3 k₁ k₂ L a u ρ = -sdTraceClosed 0 3 k₁ k₂ L a ρ u := by
  conv_rhs =>
    arg 1
    unfold sdTraceClosed
    rw [← sdTraceChargeTranspose_trace]
  simp [sdTraceClosed, sdTraceRouteSign, sdTraceLoopOrder, sdTracePhotonOrder, sdCanonicalLoop,
    sdTraceChargeTranspose_mul, sdTraceChargeTranspose_gamma, sdTraceChargeTranspose_numerator,
    Matrix.mul_assoc, add_comm, add_left_comm]
  simpa [Matrix.mul_assoc, add_comm, add_left_comm] using Matrix.trace_mul_comm
    (gamma ρ *
        sdUnitNumerator (-L) *
        gamma (a 0) *
        sdUnitNumerator (-(L + k₁)) *
        gamma (a 1) *
        sdUnitNumerator (-(L + k₁ + k₂)) *
        gamma (a 2) *
        sdUnitNumerator (-L) *
        gamma u)
    (sdUnitNumerator (-L))

private theorem cov_weight_exchange (u ρ : Fin 4) (hu : u ≠ 0) (hρ : ρ ≠ 0) :
    sdCovRestWeight u ρ = -sdCovRestWeight ρ u := by
  have lower (i : Fin 4) (hi : i ≠ 0) : gammaLower i = gamma i := by
    rw [gammaLower_eq]
    fin_cases i <;> simp_all
  rw [sdCovRestWeight_spatial u ρ hu hρ, sdCovRestWeight_spatial ρ u hρ hu, neg_neg]
  rw [sdRestCommutator, sdRestCommutator, lower ρ hρ, lower u hu]
  have h := congrArg (fun A => sdRestSpinSum * A * sdRestSpinSum)
    (neg_sub (gamma ρ * gamma u) (gamma u * gamma ρ))
  simpa only [Matrix.mul_neg, Matrix.neg_mul] using h

/-- Reversal and exchange of the projector indices leave the insertion unchanged. -/
theorem sdTraceInsertion_eq_of_reversedClosed (σ τ : Fin 6) (j k : Fin 4)
    (k₁ k₂ L : Fin 4 → ℂ)
    (h : ∀ a u ρ, sdTraceClosed σ j k₁ k₂ L a u ρ =
      -sdTraceClosed τ k k₁ k₂ L a ρ u) :
    sdTraceInsertion σ j k₁ k₂ L sdCovRestWeight =
      sdTraceInsertion τ k k₁ k₂ L sdCovRestWeight := by
  unfold sdTraceInsertion
  apply congrArg (fun z : ℂ => (-1 / 48 : ℂ) * z)
  apply Finset.sum_congr rfl
  intro a₁ _
  apply Finset.sum_congr rfl
  intro a₂ _
  apply Finset.sum_congr rfl
  intro a₃ _
  apply congrArg (fun z : ℂ => sdTraceMetricSign a₁ * sdTraceMetricSign a₂ *
    sdTraceMetricSign a₃ * z)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ρ _
  apply Finset.sum_congr rfl
  intro u _
  rw [h, cov_weight_exchange _ _ (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)]
  simp

end QED.ThreeLoopD.SetDTrace

end
