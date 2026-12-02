/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.HCKinematics
public import QED.TwoLoop.UnitLGraph

import QED.TwoLoop.NestedVPFubiniBound
import QED.WickModel.LszLegs

/-!
# Pauli projection of a derivative-form vertex

At the canonical pair the momentum transfer is `√Q u(Q)`. The Pauli weight vanishes
on the diagonal and contributes a second factor of `√Q`. Factoring both before taking
the limit leaves a continuous linear projection of the soft tensor.
-/

@[expose] public section

open Complex Matrix Filter Topology
open QED.Dirac QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.TwoLoop.Bridge QED.TwoLoop.UnitLGraph

namespace QED.ChainProof.SetDPauli

private noncomputable def direction (m Q : ℝ) : Fin 4 → ℝ :=
  ![Real.sqrt Q / (2 * m), Real.sqrt (1 + Q / (4 * m ^ 2)), 0, 0]

private theorem direction_eq (m : ℝ) {Q : ℝ} (hQ : 0 ≤ Q) :
    boostMomentum m Q = restMomentum m + Real.sqrt Q • direction m Q := by
  have hs : Real.sqrt Q * Real.sqrt (1 + Q / (4 * m ^ 2)) =
      Real.sqrt (Q + Q ^ 2 / (4 * m ^ 2)) := by
    rw [← Real.sqrt_mul hQ]
    congr 1
    ring
  ext i
  fin_cases i <;> simp [boostMomentum, restMomentum, direction, hs]
  rw [← mul_div_assoc, ← pow_two, Real.sq_sqrt hQ]

private noncomputable def restWeight (m : ℝ) (ρ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((m : ℂ) * (4 * (m : ℂ) ^ 2)) • gammaLower ρ +
    (-(2 * (m : ℂ) ^ 2) * (Minkowski.lower (restMomentum m + restMomentum m) ρ : ℂ)) •
      (1 : Matrix (Fin 4) (Fin 4) ℂ)

private noncomputable def weightIncrement (m t : ℝ) (u : Fin 4 → ℝ) (ρ : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ((m : ℂ) * (t : ℂ)) • gammaLower ρ +
    ((((t : ℂ) ^ 2 - 2 * (m : ℂ) ^ 2) * (Minkowski.lower u ρ : ℂ)) +
      (t : ℂ) * (Minkowski.lower (restMomentum m + restMomentum m) ρ : ℂ)) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ)

private theorem restWeight_zero (m : ℝ) (ρ : Fin 4) :
    electronNumerator m (restMomentum m) * restWeight m ρ *
      electronNumerator m (restMomentum m) = 0 := by
  let p := restMomentum m
  have hw (i j : Fin 4) : pauliWt m p p ρ i j = 0 := by
    have h := pauliNum_self m p (dot_restMomentum (m := m))
      (fun r : Fin 4 => Matrix.of fun a b : Fin 4 => if r = ρ ∧ a = i ∧ b = j then 1 else 0)
    simpa [pauliNum_eq_sum, mul_ite, and_assoc, ite_and] using h
  ext i j
  have h := hw j i
  rw [pauliWt_eq_pauliMat] at h
  simpa [pauliMat, p, restWeight, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Minkowski.dot_eq_sum_lower] using h

private theorem lower_add_smul (v u : Fin 4 → ℝ) (t : ℝ) (ρ : Fin 4) :
    Minkowski.lower (v + t • u) ρ = Minkowski.lower v ρ + t * Minkowski.lower u ρ := by
  simp only [Minkowski.lower, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private noncomputable def dividedWeight (m t : ℝ) (u : Fin 4 → ℝ) (ρ : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let N := electronNumerator m (restMomentum m)
  (-(N * restWeight m ρ * slash u)) +
    N * weightIncrement m t u ρ * (N - (t : ℂ) • slash u)

private theorem pauliMat_eq_sqrt_smul {m : ℝ} (hm : 0 < m) {Q : ℝ} (hQ : 0 ≤ Q) (ρ : Fin 4) :
    pauliMat m (boostMomentum m Q) (restMomentum m) ρ =
      (Real.sqrt Q : ℂ) • dividedWeight m (Real.sqrt Q) (direction m Q) ρ := by
  let p := restMomentum m
  let t := Real.sqrt Q
  let u := direction m Q
  have ht : (t : ℂ) ^ 2 = (Q : ℂ) := by exact_mod_cast Real.sq_sqrt hQ
  have hN : electronNumerator m (boostMomentum m Q) =
      electronNumerator m p - (t : ℂ) • slash u := by
    rw [direction_eq m hQ]
    simp only [electronNumerator, slash_add, slash_smul, sub_add_eq_sub_sub, p, t, u]
  have hK : Minkowski.lower (boostMomentum m Q + p) ρ =
      Minkowski.lower (p + p) ρ + t * Minkowski.lower u ρ := by
    rw [direction_eq m hQ, add_right_comm, lower_add_smul]
  have hA : ((m : ℂ) * (4 * (m : ℂ) ^ 2 + (Q : ℂ))) • gammaLower ρ +
      (((Q : ℂ) - 2 * (m : ℂ) ^ 2) * (Minkowski.lower (boostMomentum m Q + p) ρ : ℂ)) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ) =
      restWeight m ρ + (t : ℂ) • weightIncrement m t u ρ := by
    rw [hK, ← ht]
    simp only [restWeight, weightIncrement, ofReal_add, ofReal_mul, smul_add, smul_smul, ←
      add_smul, add_add_add_comm, p]
    congr 1 <;> ring_nf
  change pauliMat m (boostMomentum m Q) p ρ = (t : ℂ) • dividedWeight m t u ρ
  unfold pauliMat
  rw [show Minkowski.dot (boostMomentum m Q - p) (boostMomentum m Q - p) = Q from
    dot_boostMomentum_sub_restMomentum hm hQ]
  have hmA := congrArg (fun A => electronNumerator m p * A *
    electronNumerator m (boostMomentum m Q)) hA
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    at hmA
  rw [hmA, hN]
  simp only [dividedWeight, p, Matrix.mul_smul,
    Matrix.mul_sub, restWeight_zero, zero_sub, smul_add, smul_neg]

private noncomputable def derivativeVertex
    (u : Fin 4 → ℝ) (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (ρ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ μ, (-(Minkowski.lower u μ : ℂ)) • W μ ρ

/-- Linear projection of the soft derivative tensor, with charge factored out as in
`QED/Frozen/OneLoop/IsFormFactorPair.lean`. The direction at zero is the first spatial axis. -/
noncomputable def derivativePauliValue (e m : ℝ)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  let p := restMomentum m
  let N := electronNumerator m p
  let u : Fin 4 → ℝ := ![0, 1, 0, 0]
  (m : ℂ) * (∑ ρ, trace ((∑ μ, (-(Minkowski.lower u μ : ℂ)) • W μ ρ) *
    (-(N * (((m : ℂ) * (4 * (m : ℂ) ^ 2)) • gammaLower ρ +
      (-(2 * (m : ℂ) ^ 2) * (Minkowski.lower (p + p) ρ : ℂ)) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ)) * slash u) +
      N * ((-(2 * (m : ℂ) ^ 2) * (Minkowski.lower u ρ : ℂ)) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ)) * N))) / ((e : ℂ) * (4 * (m : ℂ) ^ 2) ^ 2)

private noncomputable def regularProjection (e m Q : ℝ)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  (m : ℂ) * (∑ ρ, trace (derivativeVertex (direction m Q) W ρ *
      dividedWeight m (Real.sqrt Q) (direction m Q) ρ)) /
      ((e : ℂ) * (4 * (m : ℂ) ^ 2 + (Q : ℂ)) ^ 2)

private theorem pauliNum_eq_trace_pauliMat (m : ℝ) (p' p : Fin 4 → ℝ)
    (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    pauliNum m p' p V = ∑ ρ, trace (V ρ * pauliMat m p' p ρ) := by
  rw [pauliNum_eq_sum]
  exact Finset.sum_congr rfl fun ρ _ => sum_mul_eq_mul_sum_trace ρ
where
  sum_mul_eq_mul_sum_trace (ρ : Fin 4) :
      ∑ i, ∑ j, pauliWt m p' p ρ i j * V ρ i j = trace (V ρ * pauliMat m p' p ρ) := by
    simp only [pauliWt_eq_pauliMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, mul_comm]

private theorem projection_eq_regular {e m Q : ℝ} (hm : 0 < m) (hQ : 0 < Q)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    OneLoop.formFactorProj₂ e m (boostMomentum m Q) (restMomentum m)
      (derivativeVertex (boostMomentum m Q - restMomentum m) W) =
      regularProjection e m Q W := by
  have ht : (Real.sqrt Q : ℂ) ^ 2 = (Q : ℂ) := by exact_mod_cast Real.sq_sqrt hQ.le
  have hv (ρ : Fin 4) : derivativeVertex (boostMomentum m Q - restMomentum m) W ρ =
      (Real.sqrt Q : ℂ) • derivativeVertex (direction m Q) W ρ := by
    rw [direction_eq m hQ.le, add_sub_cancel_left]
    unfold derivativeVertex
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hl : Minkowski.lower (Real.sqrt Q • direction m Q) μ =
        Real.sqrt Q * Minkowski.lower (direction m Q) μ := by
      simpa only [zero_add, Minkowski.lower, Pi.zero_apply, mul_zero, Finset.sum_const_zero] using
        lower_add_smul 0 (direction m Q) (Real.sqrt Q) μ
    rw [hl, ofReal_mul, smul_smul, mul_neg]
  rw [formFactorProj₂_eq_pauliNum, dot_boostMomentum_sub_restMomentum hm hQ.le,
    pauliNum_eq_trace_pauliMat]
  simp only [hv, pauliMat_eq_sqrt_smul hm hQ.le, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, ← pow_two, ht, trace_smul, smul_eq_mul, ← Finset.mul_sum, regularProjection]
  have hQ' : (Q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hQ.ne'
  by_cases he : (e : ℂ) = 0
  · simp [he]
  have hD : 4 * (m : ℂ) ^ 2 + (Q : ℂ) ≠ 0 := by
    exact_mod_cast (show 4 * m ^ 2 + Q ≠ 0 by positivity)
  field_simp

private theorem continuousAt_regularProjection {e m : ℝ} (he : e ≠ 0) (hm : 0 < m)
    {W : ℝ → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hW : ContinuousAt W 0) :
    ContinuousAt (fun Q => regularProjection e m Q (W Q)) 0 := by
  have hu : Continuous (direction m) := by
    apply continuous_pi fun i => ?_
    fin_cases i <;> simp [direction] <;> fun_prop
  have hl (ρ : Fin 4) :
      ContinuousAt (fun Q => (Minkowski.lower (direction m Q) ρ : ℂ)) 0 :=
    (continuous_ofReal.comp ((continuous_apply ρ).comp
      (TwoLoop.NestedVPFubiniBound.continuous_lower.comp hu))).continuousAt
  have hs : ContinuousAt (fun Q => slash (direction m Q)) 0 :=
    (WickModel.LszLegs.continuous_slash.comp hu).continuousAt
  have hw (μ ρ : Fin 4) : ContinuousAt (fun Q => W Q μ ρ) 0 :=
    (continuousAt_pi.mp (continuousAt_pi.mp hW μ)) ρ
  have hden : (e : ℂ) * (4 * (m : ℂ) ^ 2 + ((0 : ℝ) : ℂ)) ^ 2 ≠ 0 := by
    simp only [ofReal_zero, add_zero]
    exact mul_ne_zero (ofReal_ne_zero.mpr he) (pow_ne_zero _ (mul_ne_zero (by norm_num)
      (pow_ne_zero _ (ofReal_ne_zero.mpr hm.ne'))))
  unfold regularProjection dividedWeight weightIncrement derivativeVertex
  refine ContinuousAt.div (g := fun Q : ℝ => (e : ℂ) * (4 * (m : ℂ) ^ 2 + (Q : ℂ)) ^ 2)
    ?_ ?_ hden <;> fun_prop

private theorem regularProjection_zero (e m : ℝ)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    regularProjection e m 0 W = derivativePauliValue e m W := by
  have hu : direction m 0 = ![0, 1, 0, 0] := by simp [direction]
  simp [regularProjection, derivativePauliValue, dividedWeight, derivativeVertex,
    weightIncrement, restWeight, hu, neg_mul]

/-- The order-linear derivative form at the canonical pair gives the soft Pauli value.
Here `Q` is the squared transfer and the coefficient of `W` is the negative lower
component of the actual transfer. -/
theorem tendsto_pauliAtCanonical_of_derivative {m e : ℝ} (he : e ≠ 0)
    {Lim : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) → Prop}
    (H : CovFamily m Lim) {W : ℝ → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hW : ContinuousAt W 0)
    (hV : ∀ᶠ Q in 𝓝[>] (0 : ℝ), ∀ V, Lim (boostMomentum m Q) (restMomentum m) V →
      ∀ ρ, V ρ = ∑ μ,
        (-(Minkowski.lower (boostMomentum m Q - restMomentum m) μ : ℂ)) • W Q μ ρ) :
    Tendsto (CovFamily.pauliAtCanonical Lim e m) (𝓝[>] 0)
      (𝓝 (derivativePauliValue e m (W 0))) := by
  have hc : Tendsto (fun Q => regularProjection e m Q (W Q)) (𝓝[>] 0)
      (𝓝 (derivativePauliValue e m (W 0))) := by
    rw [← regularProjection_zero]
    exact (continuousAt_regularProjection he H.pos hW).tendsto.mono_left nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [hV, self_mem_nhdsWithin] with Q hQ hpos
  have hv : CovFamily.canonicalLimit Lim m Q =
      derivativeVertex (boostMomentum m Q - restMomentum m) (W Q) :=
    funext (hQ _ (H.lim_canonicalLimit hpos))
  rw [CovFamily.pauliAtCanonical, hv, projection_eq_regular H.pos hpos]

/-- The soft projection returns the coefficient of a pure Pauli structure in the model's
conventions. In particular the coefficient from the one-loop limit is `e²/(8π²)`
as in `QED/Frozen/OneLoop/PauliFormFactorLimit.lean`. -/
theorem derivativePauliValue_lorentzGen {e m : ℝ} (he : e ≠ 0) (hm : 0 < m) (b : ℂ) :
    derivativePauliValue e m (fun μ ρ => ((e : ℂ) * (I / (m : ℂ) * b)) • lorentzGen ρ μ) =
      b := by
  let W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
    fun μ ρ => ((e : ℂ) * (I / (m : ℂ) * b)) • lorentzGen ρ μ
  have hc : Tendsto (fun Q => regularProjection e m Q W) (𝓝[>] 0)
      (𝓝 (regularProjection e m 0 W)) :=
    (continuousAt_regularProjection he hm continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  have hconst : Tendsto (fun Q => regularProjection e m Q W) (𝓝[>] 0) (𝓝 b) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Q hQ
    have hpos : 0 < Q := hQ
    let q := boostMomentum m Q - restMomentum m
    have hF : OneLoop.IsFormFactorPair e m (boostMomentum m Q) (restMomentum m)
        (derivativeVertex q W) (0, b) := by
      intro ρ u w _ _
      have hv : derivativeVertex q W ρ = (e : ℂ) •
          ((0 : ℂ) • gamma ρ - (I / (m : ℂ) * b) •
            ∑ μ, (Minkowski.lower q μ : ℂ) • lorentzGen ρ μ) := by
        simp only [derivativeVertex, W, zero_smul, zero_sub, smul_neg, Finset.smul_sum,
          ← Finset.sum_neg_distrib, smul_smul]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← neg_smul]
        congr 1
        ring
      rw [hv, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hproj := congrArg Prod.snd
      (OneLoop.eq_formFactorProj_of_isFormFactorPair he hm.ne'
        (dot_boostMomentum hm hpos.le) (dot_restMomentum (m := m))
        (by rwa [dot_boostMomentum_sub_restMomentum hm hpos.le]) hF)
    exact hproj.trans (projection_eq_regular hm hpos W)
  rw [← regularProjection_zero]
  exact tendsto_nhds_unique hc hconst

end QED.ChainProof.SetDPauli

end
