/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPauliDerivative
public import QED.TwoLoop.LimitCovarianceLorentz

/-!
# Rotation covariance of the soft Pauli projector

The fixed-axis projection in `QED/ChainProof/SetDPauliDerivative.lean` agrees with
the spatial average on tensors invariant under the cyclic spatial rotation.
See decision D-63, item 4, in `docs/campaign/DECISIONS.md`.
-/

public section

open Complex Matrix
open QED.Dirac QED.TwoLoop.Bridge QED.TwoLoop.LimitCovariance QED.TwoLoop.PauliZero

namespace QED.ChainProof.SetDPauli

private noncomputable def covRestWeight (m : ℝ) (ρ : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let p := restMomentum m
  ((m : ℂ) * (4 * (m : ℂ) ^ 2)) • gammaLower ρ +
    (-(2 * (m : ℂ) ^ 2) * (Minkowski.lower (p + p) ρ : ℂ)) •
      (1 : Matrix (Fin 4) (Fin 4) ℂ)

private noncomputable def covDirWeight (m : ℝ) (u : Fin 4 → ℝ) (ρ : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let N := electronNumerator m (restMomentum m)
  let c := -(2 * (m : ℂ) ^ 2) * (Minkowski.lower u ρ : ℂ)
  (-(N * covRestWeight m ρ * slash u)) + N * (c • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * N

private noncomputable def covDirVertex (u : Fin 4 → ℝ)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (ρ : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ μ, (-(Minkowski.lower u μ : ℂ)) • W μ ρ

/-- The soft derivative projection with a freely specified direction. -/
@[expose] noncomputable def derivativePauliValueDir (e m : ℝ) (u : Fin 4 → ℝ)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  let p := restMomentum m
  let N := electronNumerator m p
  (m : ℂ) * (∑ ρ, trace ((∑ μ, (-(Minkowski.lower u μ : ℂ)) • W μ ρ) *
    (-(N * (((m : ℂ) * (4 * (m : ℂ) ^ 2)) • gammaLower ρ +
      (-(2 * (m : ℂ) ^ 2) * (Minkowski.lower (p + p) ρ : ℂ)) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ)) * slash u) +
      N * ((-(2 * (m : ℂ) ^ 2) * (Minkowski.lower u ρ : ℂ)) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ)) * N))) /
    ((e : ℂ) * (4 * (m : ℂ) ^ 2) ^ 2)

theorem derivativePauliValue_eq_dir (e m : ℝ) (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    derivativePauliValue e m W = derivativePauliValueDir e m ![0, 1, 0, 0] W := rfl

/-- The mean of the three spatial-axis projections. -/
@[expose] noncomputable def covariantPauliValue (e m : ℝ)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  (derivativePauliValueDir e m ![0, 1, 0, 0] W + derivativePauliValueDir e m ![0, 0, 1, 0] W
    + derivativePauliValueDir e m ![0, 0, 0, 1] W) / 3

/-- The spatial cycle sending the first axis to the second, the second to the third, and
the third to the first. -/
@[expose] def cycC : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0]

/-- Rotate both upper indices. Conjugating the result by `S` on the left and `T` on
the right gives the two vector actions in the convention of `CovRel`. -/
@[expose] noncomputable def rotTensor (L : Matrix (Fin 4) (Fin 4) ℝ)
    (S T : Matrix (Fin 4) (Fin 4) ℂ)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun μ ρ => ∑ a, ∑ b, ((L μ a : ℂ) * (L ρ b : ℂ)) • (T * W a b * S)

private theorem cycC_mulVec (u : Fin 4 → ℝ) :
    cycC *ᵥ u = ![u 0, u 3, u 1, u 2] := by
  funext i
  fin_cases i <;> simp [cycC, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Spin lift of the spatial cycle in the Weyl basis. -/
@[expose] noncomputable def spinC : Matrix (Fin 4) (Fin 4) ℂ :=
  let a : ℂ := (1 + I) / 2
  let b : ℂ := (1 - I) / 2
  !![a, a, 0, 0; -b, b, 0, 0; 0, 0, a, a; 0, 0, -b, b]

/-- Inverse Weyl-basis spin matrix for the spatial cycle. -/
@[expose] noncomputable def spinCInv : Matrix (Fin 4) (Fin 4) ℂ :=
  let a : ℂ := (1 + I) / 2
  let b : ℂ := (1 - I) / 2
  !![b, -a, 0, 0; b, a, 0, 0; 0, 0, b, -a; 0, 0, b, a]

private theorem spinC_mul_inv : spinC * spinCInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spinC, spinCInv, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply,
      Complex.ext_iff, Complex.div_re, Complex.div_im]

private theorem spinC_gamma (i : Fin 4) :
    spinC * gamma i = (![gamma 0, gamma 3, gamma 1, gamma 2] i) * spinC := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [spinC, gamma, Matrix.mul_apply, Fin.sum_univ_four, Complex.ext_iff,
      Complex.div_re, Complex.div_im]

/-- The explicit Weyl matrices lift the cyclic spatial rotation. -/
theorem isSpinLift_cycC : IsSpinLift cycC spinC spinCInv := by
  refine ⟨spinC_mul_inv, fun i => ?_⟩
  change spinC * gamma i * spinCInv = ∑ j, (cycC i j : ℂ) • gamma j
  rw [spinC_gamma, Matrix.mul_assoc, spinC_mul_inv, Matrix.mul_one]
  fin_cases i <;> simp [cycC, Fin.sum_univ_four]

section Rotation

variable {L : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}

private theorem lower_contract_complex (hS : IsSpinLift L S T) (u : Fin 4 → ℝ) (b : Fin 4) :
    ∑ ρ, (L ρ b : ℂ) * (Minkowski.lower (L *ᵥ u) ρ : ℂ) =
      (Minkowski.lower u b : ℂ) := by
  exact_mod_cast (show ∑ ρ, L ρ b * Minkowski.lower (L *ᵥ u) ρ = Minkowski.lower u b by
    simpa only [mul_comm] using hS.lower_mulVec_contract u b)

private theorem gammaLower_contract (hS : IsSpinLift L S T) (b : Fin 4) :
    ∑ ρ, (L ρ b : ℂ) • (S * gammaLower ρ * T) = gammaLower b := by
  simp only [gammaLower, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    hS.mul_gamma_mul, Finset.smul_sum, smul_smul]
  rw [sum3_rev]
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp_rw [← Finset.sum_smul]
  congr 1
  rw [Finset.sum_comm]
  exact_mod_cast (show ∑ ρ, ∑ a, L ρ b * (Minkowski.metric ρ a * L a ν) =
      Minkowski.metric b ν by
    calc
      _ = ∑ ρ, ∑ a, L ρ b * L a ν * Minkowski.metric ρ a := by
        exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun a _ => by ring
      _ = _ := hS.lorentz_right b ν)

private theorem restWeight_contract (hS : IsSpinLift L S T) {m : ℝ}
    (hp : L *ᵥ restMomentum m = restMomentum m) (b : Fin 4) :
    ∑ ρ, (L ρ b : ℂ) • (S * covRestWeight m ρ * T) = covRestWeight m b := by
  let p := restMomentum m
  have hp₂ : L *ᵥ (p + p) = p + p := by rw [Matrix.mulVec_add, hp]
  have hl := lower_contract_complex hS (p + p) b
  rw [hp₂] at hl
  simp only [covRestWeight, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_one, hS.mul_eq_one, smul_add, Finset.sum_add_distrib]
  congr 1
  · simp_rw [smul_comm _ ((m : ℂ) * (4 * (m : ℂ) ^ 2)), ← Finset.smul_sum]
    rw [gammaLower_contract hS]
  · simp only [smul_smul, mul_left_comm (L _ _ : ℂ), ← Finset.mul_sum,
      ← Finset.sum_smul]
    rw [hl]

private theorem dirWeight_contract (hS : IsSpinLift L S T) {m : ℝ}
    (hp : L *ᵥ restMomentum m = restMomentum m) (u : Fin 4 → ℝ) (b : Fin 4) :
    ∑ ρ, (L ρ b : ℂ) • (S * covDirWeight m (L *ᵥ u) ρ * T) = covDirWeight m u b := by
  have hN := hS.mul_electronNumerator_mul m (restMomentum m)
  rw [hp] at hN
  simp only [covDirWeight, mul_add, add_mul, mul_neg, neg_mul, hS.mul_mul_mul, hN,
    hS.mul_slash_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    smul_add, smul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  congr 1
  · simp only [← Matrix.smul_mul, ← Matrix.sum_mul]
    simp_rw [Matrix.smul_mul, ← Matrix.mul_smul (electronNumerator m (restMomentum m))]
    rw [← Matrix.mul_sum, restWeight_contract hS hp]
  · simp only [smul_smul, ← Finset.sum_smul]
    congr 1
    calc
      _ = ∑ ρ, -(2 * (m : ℂ) ^ 2) *
          ((L ρ b : ℂ) * (Minkowski.lower (L *ᵥ u) ρ : ℂ)) := by
        exact Finset.sum_congr rfl fun ρ _ => by ring
      _ = _ := by rw [← Finset.mul_sum, lower_contract_complex hS, neg_mul]

private theorem dirVertex_rot (hS : IsSpinLift L S T) (u : Fin 4 → ℝ)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (ρ : Fin 4) :
    S * covDirVertex (L *ᵥ u) (rotTensor L S T W) ρ * T =
      ∑ b, (L ρ b : ℂ) • covDirVertex u W b := by
  have cancel (A : Matrix (Fin 4) (Fin 4) ℂ) : S * (T * A * S) * T = A := by
    rw [← Matrix.mul_assoc S, ← Matrix.mul_assoc S, hS.mul_eq_one, one_mul,
      Matrix.mul_assoc, hS.mul_eq_one, mul_one]
  simp only [covDirVertex, rotTensor, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, Finset.smul_sum, smul_smul, cancel]
  rw [sum3_rev]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [← Finset.sum_smul, neg_mul, Finset.sum_neg_distrib]
  have hcoef : ∑ μ, (Minkowski.lower (L *ᵥ u) μ : ℂ) * ((L μ a : ℂ) * (L ρ b : ℂ)) =
      (L ρ b : ℂ) * (Minkowski.lower u a : ℂ) := by
    calc
      _ = ∑ μ, (L ρ b : ℂ) * ((L μ a : ℂ) * (Minkowski.lower (L *ᵥ u) μ : ℂ)) := by
        exact Finset.sum_congr rfl fun μ _ => by ring
      _ = _ := by rw [← Finset.mul_sum, lower_contract_complex hS]
  rw [hcoef, mul_neg]

private theorem trace_spinConj (hS : IsSpinLift L S T) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    trace (S * A * T) = trace A := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hS.mul_eq_one', one_mul]

private theorem trace_pair_contract (L : Matrix (Fin 4) (Fin 4) ℝ)
    (A B : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ ρ, trace ((∑ b, (L ρ b : ℂ) • A b) * B ρ) =
      ∑ b, trace (A b * (∑ ρ, (L ρ b : ℂ) • B ρ)) := by
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum]
  exact Finset.sum_comm

/-- The soft directional projection is invariant under simultaneous rotation of the
direction and tensor by a spin lift fixing the rest momentum. -/
theorem derivativePauliValueDir_rot {e m : ℝ} {L : Matrix (Fin 4) (Fin 4) ℝ}
    {S T : Matrix (Fin 4) (Fin 4) ℂ} (hS : IsSpinLift L S T)
    (hp : L *ᵥ restMomentum m = restMomentum m) (u : Fin 4 → ℝ)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    derivativePauliValueDir e m (L *ᵥ u) (rotTensor L S T W) = derivativePauliValueDir e m u W := by
  let P (v : Fin 4 → ℝ) (V : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :=
    ∑ ρ, trace (covDirVertex v V ρ * covDirWeight m v ρ)
  change (m : ℂ) * P (L *ᵥ u) (rotTensor L S T W) / ((e : ℂ) * (4 * (m : ℂ) ^ 2) ^ 2) =
    (m : ℂ) * P u W / ((e : ℂ) * (4 * (m : ℂ) ^ 2) ^ 2)
  have hP : P (L *ᵥ u) (rotTensor L S T W) = P u W := by
    calc
      _ = ∑ ρ, trace ((∑ b, (L ρ b : ℂ) • covDirVertex u W b) *
          (S * covDirWeight m (L *ᵥ u) ρ * T)) := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [← dirVertex_rot hS, ← hS.mul_mul_mul, trace_spinConj hS]
      _ = _ := by
        rw [trace_pair_contract]
        simp only [dirWeight_contract hS hp, P]
  rw [hP]

end Rotation

/-- Invariance under the cyclic spatial rotation equates the fixed-axis value and
the mean over all three axes. -/
theorem derivativePauliValue_eq_covariant_of_rot {e m : ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
    (hS : IsSpinLift cycC S T) {W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hW : rotTensor cycC S T W = W) :
    derivativePauliValue e m W = covariantPauliValue e m W := by
  have hp : cycC *ᵥ restMomentum m = restMomentum m := by
    rw [cycC_mulVec]
    rfl
  have h₁ := derivativePauliValueDir_rot (e := e) hS hp ![0, 1, 0, 0] W
  have h₂ := derivativePauliValueDir_rot (e := e) hS hp ![0, 0, 1, 0] W
  rw [hW, cycC_mulVec] at h₁ h₂
  change derivativePauliValueDir e m ![0, 0, 1, 0] W = _ at h₁
  change derivativePauliValueDir e m ![0, 0, 0, 1] W = _ at h₂
  rw [derivativePauliValue_eq_dir, covariantPauliValue, h₂, h₁]
  ring

/-- The lower-index transverse metric at rest, `η + p_flat ⊗ p_flat / m²`. -/
@[expose] noncomputable def pauliTransverseMetric (m : ℝ) (a b : Fin 4) : ℝ :=
  Minkowski.metric a b +
    Minkowski.lower (restMomentum m) a * Minkowski.lower (restMomentum m) b / m ^ 2

private theorem pauliTransverseMetric_apply {m : ℝ} (hm : m ≠ 0) (a b : Fin 4) :
    pauliTransverseMetric m a b = if a = 0 then 0 else if b = a then 1 else 0 := by
  have hm₂ : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  fin_cases a <;> fin_cases b <;>
    simp [pauliTransverseMetric, Minkowski.metric, Minkowski.lower_eq, restMomentum, ← pow_two, hm₂]

private noncomputable def traceAxis (m : ℝ)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (a : Fin 4) : ℂ :=
  let N := electronNumerator m (restMomentum m)
  ∑ ρ, trace (W a ρ * (N * covRestWeight m ρ * gamma a +
    N * ((2 * (m : ℂ) ^ 2 * (if ρ = a then 1 else 0)) •
      (1 : Matrix (Fin 4) (Fin 4) ℂ)) * N))

private theorem sum_trace_axis (m : ℝ) (u : Fin 4 → ℝ)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (a : Fin 4)
    (hl : ∀ b, Minkowski.lower u b = if b = a then 1 else 0) :
    ∑ ρ, trace (covDirVertex u W ρ * covDirWeight m u ρ) = traceAxis m W a := by
  have hs : slash u = gamma a := by
    classical
    simp [slash, hl, apply_ite (fun x : ℝ => (x : ℂ)), ite_smul]
  have hv (ρ : Fin 4) : covDirVertex u W ρ = -W a ρ := by
    classical
    simp [covDirVertex, hl, apply_ite (fun x : ℝ => (x : ℂ)), neg_smul, ite_smul,
      Finset.sum_neg_distrib]
  unfold traceAxis
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [hv, neg_mul, ← mul_neg]
  simp only [covDirWeight, hs, hl, apply_ite (fun x : ℝ => (x : ℂ)), ofReal_one,
    ofReal_zero, neg_add, neg_neg, neg_mul, neg_smul, Matrix.mul_neg]

private theorem sum_trace_transverse {m : ℝ} (hm : m ≠ 0)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    let N := electronNumerator m (restMomentum m)
    let P := pauliTransverseMetric m
    (∑ a, ∑ ρ, trace (W a ρ * (N * covRestWeight m ρ * (∑ b, (P a b : ℂ) • gamma b) +
      N * ((2 * (m : ℂ) ^ 2 * (P a ρ : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * N))) =
      traceAxis m W 1 + traceAxis m W 2 + traceAxis m W 3 := by
  intro N P
  let row (a : Fin 4) :=
    ∑ ρ, trace (W a ρ * (N * covRestWeight m ρ * (∑ b, (P a b : ℂ) • gamma b) +
      N * ((2 * (m : ℂ) ^ 2 * (P a ρ : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * N))
  change ∑ a, row a = _
  have hrow (a : Fin 4) : row a = if a = 0 then 0 else traceAxis m W a := by
    classical
    by_cases ha : a = 0
    · simp [row, P, pauliTransverseMetric_apply hm, ha]
    · simp [row, P, N, pauliTransverseMetric_apply hm, ha, traceAxis,
        apply_ite (fun x : ℝ => (x : ℂ)), ite_smul]
  simp [hrow, Fin.sum_univ_four]

/-- The spatial average contracts the two lower direction components with the
transverse metric divided by three. -/
theorem covariantPauliValue_eq_transverse (e m : ℝ)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    covariantPauliValue e m W =
      let p := restMomentum m
      let N := electronNumerator m p
      let P := pauliTransverseMetric m
      (m : ℂ) * (∑ a, ∑ ρ, trace (W a ρ *
        (N * (((m : ℂ) * (4 * (m : ℂ) ^ 2)) • gammaLower ρ +
          (-(2 * (m : ℂ) ^ 2) * (Minkowski.lower (p + p) ρ : ℂ)) •
            (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
          (∑ b, (P a b : ℂ) • gamma b) +
          N * ((2 * (m : ℂ) ^ 2 * (P a ρ : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * N))) /
        ((e : ℂ) * (4 * (m : ℂ) ^ 2) ^ 2) / 3 := by
  by_cases hm : m = 0
  · simp [hm, covariantPauliValue, derivativePauliValueDir]
  have h₁ := sum_trace_axis m ![0, 1, 0, 0] W 1
    (fun b => by fin_cases b <;> simp [Minkowski.lower_eq])
  have h₂ := sum_trace_axis m ![0, 0, 1, 0] W 2
    (fun b => by fin_cases b <;> simp [Minkowski.lower_eq])
  have h₃ := sum_trace_axis m ![0, 0, 0, 1] W 3
    (fun b => by fin_cases b <;> simp [Minkowski.lower_eq])
  have hdir (u : Fin 4 → ℝ) :
      derivativePauliValueDir e m u W =
        (m : ℂ) * (∑ ρ, trace (covDirVertex u W ρ * covDirWeight m u ρ)) /
          ((e : ℂ) * (4 * (m : ℂ) ^ 2) ^ 2) := rfl
  change _ = (m : ℂ) * (∑ a, ∑ ρ, trace (W a ρ *
    (electronNumerator m (restMomentum m) * covRestWeight m ρ *
      (∑ b, (pauliTransverseMetric m a b : ℂ) • gamma b) +
      electronNumerator m (restMomentum m) *
        ((2 * (m : ℂ) ^ 2 * (pauliTransverseMetric m a ρ : ℂ)) •
          (1 : Matrix (Fin 4) (Fin 4) ℂ)) * electronNumerator m (restMomentum m)))) /
    ((e : ℂ) * (4 * (m : ℂ) ^ 2) ^ 2) / 3
  rw [covariantPauliValue, hdir, hdir, hdir, h₁, h₂, h₃, sum_trace_transverse hm]
  simp only [mul_add, add_div]

end QED.ChainProof.SetDPauli
