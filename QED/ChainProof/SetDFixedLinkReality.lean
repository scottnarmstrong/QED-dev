/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPauliValue
import QED.ChainProof.SetDFixedLinkReflection

/-! # Reality of the soft set (d) Pauli projection

The transverse projector pairs each conjugation sign of the soft tensor
with the same sign from its spin weight.
-/

public section

open Complex Matrix
open scoped ComplexConjugate
open QED.Dirac QED.TwoLoop.Bridge QED.TwoLoop.PauliZero
open QED.ChainProof.SetDWard

namespace QED.ChainProof.SetDPauli

private def sdSpinConj : Matrix (Fin 4) (Fin 4) ℂ →+* Matrix (Fin 4) (Fin 4) ℂ :=
  (starRingEnd ℂ).mapMatrix

private theorem sdSpinConj_smul (c : ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    sdSpinConj (c • A) = conj c • sdSpinConj A :=
  Matrix.map_smul' _ _ _ (map_mul (starRingEnd ℂ))

private theorem sdSpinConj_gamma (μ : Fin 4) :
    sdSpinConj (gamma μ) = sdConjSign μ • gamma μ := by
  ext i j
  exact conj_gamma_sdConjSign μ i j

private theorem sdSpinConj_gammaLower (ρ : Fin 4) :
    sdSpinConj (gammaLower ρ) = sdConjSign ρ • gammaLower ρ := by
  rw [gammaLower_eq]
  fin_cases ρ <;> simp [sdSpinConj_gamma, sdConjSign]

private theorem sdSpinConj_restNumerator (m : ℝ) :
    sdSpinConj (electronNumerator m (restMomentum m)) = electronNumerator m (restMomentum m) := by
  have hs : slash (restMomentum m) = -((m : ℂ) • gamma 0) := by
    ext a b
    simp [slash, restMomentum, Minkowski.lower_eq, Fin.sum_univ_four]
  simp only [electronNumerator, hs, map_sub, map_neg, sdSpinConj_smul, conj_ofReal,
    map_one, sdSpinConj_gamma, sdConjSign, show (0 : Fin 4) ≠ 2 by decide, ↓reduceIte, one_smul]

private theorem sdConjSign_mul_restLower (m : ℝ) (ρ : Fin 4) :
    sdConjSign ρ * (Minkowski.lower (restMomentum m + restMomentum m) ρ : ℂ) =
      (Minkowski.lower (restMomentum m + restMomentum m) ρ : ℂ) := by
  fin_cases ρ <;> simp [sdConjSign, Minkowski.lower_eq, restMomentum]

private theorem sdConjSign_mul_transverse (m : ℝ) (a b : Fin 4) :
    sdConjSign b * (pauliTransverseMetric m a b : ℂ) =
      sdConjSign a * (pauliTransverseMetric m a b : ℂ) := by
  fin_cases a <;> fin_cases b <;>
    simp [sdConjSign, pauliTransverseMetric, Minkowski.metric, Minkowski.lower_eq, restMomentum]

private noncomputable def sdTransverseWeight (m : ℝ) (a ρ : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let p := restMomentum m
  let N := electronNumerator m p
  let P := pauliTransverseMetric m
  N * (((m : ℂ) * (4 * (m : ℂ) ^ 2)) • gammaLower ρ +
    (-(2 * (m : ℂ) ^ 2) * (Minkowski.lower (p + p) ρ : ℂ)) •
      (1 : Matrix (Fin 4) (Fin 4) ℂ)) * (∑ b, (P a b : ℂ) • gamma b) +
    N * ((2 * (m : ℂ) ^ 2 * (P a ρ : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * N

private theorem sdSpinConj_transverseWeight (m : ℝ) (a ρ : Fin 4) :
    sdSpinConj (sdTransverseWeight m a ρ) =
      (sdConjSign a * sdConjSign ρ) • sdTransverseWeight m a ρ := by
  have hg :
      sdSpinConj (∑ b, (pauliTransverseMetric m a b : ℂ) • gamma b) =
        sdConjSign a • ∑ b, (pauliTransverseMetric m a b : ℂ) • gamma b := by
    simp only [map_sum, sdSpinConj_smul, conj_ofReal, sdSpinConj_gamma, Finset.smul_sum,
      smul_smul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm (pauliTransverseMetric m a b : ℂ), sdConjSign_mul_transverse]
  have hl (ρ : Fin 4) :
      sdConjSign ρ * (-(2 * (m : ℂ) ^ 2) *
        (Minkowski.lower (restMomentum m + restMomentum m) ρ : ℂ)) =
        -(2 * (m : ℂ) ^ 2) * (Minkowski.lower (restMomentum m + restMomentum m) ρ : ℂ) := by
    rw [mul_left_comm, sdConjSign_mul_restLower]
  have hp :
      (sdConjSign a * sdConjSign ρ) * (2 * (m : ℂ) ^ 2 * (pauliTransverseMetric m a ρ : ℂ)) =
        2 * (m : ℂ) ^ 2 * (pauliTransverseMetric m a ρ : ℂ) := by
    rw [mul_comm (2 * (m : ℂ) ^ 2), ← mul_assoc, mul_assoc (sdConjSign a),
      sdConjSign_mul_transverse, ← mul_assoc (sdConjSign a), sdConjSign_sq, one_mul, mul_comm]
  let c : ℂ := (m : ℂ) * (4 * (m : ℂ) ^ 2)
  let d : ℂ := -(2 * (m : ℂ) ^ 2) *
    (Minkowski.lower (restMomentum m + restMomentum m) ρ : ℂ)
  have hd : sdConjSign ρ * d = d := hl ρ
  have hc : conj c = c := by simp only [c, map_mul, map_ofNat, map_pow, conj_ofReal]
  have hd' : conj d = d := by simp only [d, map_mul, map_neg, map_ofNat, map_pow, conj_ofReal]
  have hR : sdSpinConj (c • gammaLower ρ + d • (1 : Matrix (Fin 4) (Fin 4) ℂ)) =
      sdConjSign ρ • (c • gammaLower ρ + d • 1) := by
    simp only [map_add, sdSpinConj_smul, hc, hd', sdSpinConj_gammaLower, map_one,
      smul_add, smul_smul, hd, mul_comm c (sdConjSign ρ)]
  change sdSpinConj (_ * (c • gammaLower ρ + d • 1) * _ + _ * (_ • 1) * _) = _
  unfold sdTransverseWeight
  change _ = (sdConjSign a * sdConjSign ρ) •
    (_ * (c • gammaLower ρ + d • 1) * _ + _ * (_ • 1) * _)
  simp only [map_add, map_mul, sdSpinConj_restNumerator, hg, hR, sdSpinConj_smul, map_one,
    map_ofNat, map_pow, conj_ofReal, smul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [hp, mul_comm (sdConjSign a) (sdConjSign ρ)]
  congr 1
  have hscale : sdConjSign ρ • (c • gammaLower ρ + d • (1 : Matrix (Fin 4) (Fin 4) ℂ)) =
      (sdConjSign ρ * c) • gammaLower ρ + (sdConjSign ρ * d) • 1 := by
    simp only [smul_add, smul_smul]
  rw [← hscale, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    mul_comm (sdConjSign a) (sdConjSign ρ)]

private theorem conj_trace_softTensor_mul_transverseWeight (e m mγ Λ M : ℝ) (a ρ : Fin 4) :
    let W := sdSoftTensor e m mγ Λ M (restMomentum m) (restMomentum m) a ρ
    conj (trace (W * sdTransverseWeight m a ρ)) = trace (W * sdTransverseWeight m a ρ) := by
  intro W
  have hw : sdSpinConj W = (sdConjSign a * sdConjSign ρ) • W := by
    ext i j
    exact conj_sdSoftTensor_rest e m mγ Λ M a ρ i j
  have hs : (sdConjSign a * sdConjSign ρ) * (sdConjSign a * sdConjSign ρ) = 1 := by
    rw [mul_mul_mul_comm, sdConjSign_sq, sdConjSign_sq, mul_one]
  rw [AddMonoidHom.map_trace]
  change trace (sdSpinConj (W * sdTransverseWeight m a ρ)) = _
  rw [map_mul, hw, sdSpinConj_transverseWeight, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hs, one_smul]

/-- The averaged soft Pauli projection of one flavour is real at rest. -/
theorem im_covariantPauliValue_sdSoftTensor_rest (e m mγ Λ M : ℝ) :
    (covariantPauliValue e m
      (sdSoftTensor e m mγ Λ M (restMomentum m) (restMomentum m))).im = 0 := by
  apply conj_eq_iff_im.mp
  rw [covariantPauliValue_eq_transverse]
  change conj ((m : ℂ) * (∑ a, ∑ ρ, trace
    (sdSoftTensor e m mγ Λ M (restMomentum m) (restMomentum m) a ρ *
      sdTransverseWeight m a ρ)) / ((e : ℂ) * (4 * (m : ℂ) ^ 2) ^ 2) / 3) = _
  simp only [map_div₀, map_mul, map_sum, map_pow, map_ofNat, conj_ofReal,
    conj_trace_softTensor_mul_transverseWeight]
  rfl

end QED.ChainProof.SetDPauli
